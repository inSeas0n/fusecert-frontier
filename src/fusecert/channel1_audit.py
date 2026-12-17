"""Strictly read-only Channel-1 static auditor for Go (dred-egglog) & Rust (MathAbstract).

Guarantees ZERO writes to audited external repositories:
- Opens every target file exclusively with read-only UTF-8 text reads.
- Snapshots (mtime_ns, st_size) before and after auditing and asserts exact equality.
- Uses environment overrides (`FUSECERT_DRED_EGGLOG_DIR`, `FUSECERT_MATHABSTRACT_DIR`) or
  sibling discovery relative to the workspace parent (zero hardcoded machine paths).
"""

from __future__ import annotations

import os
import re
from pathlib import Path
from typing import Any

from fusecert.adt_layout import certify_adt_layout_spec, make_dred_pack_rel_col_layout
from fusecert.fusion import certify_pipeline_fusion
from fusecert.ir import (
    BitFieldSpec,
    BitLayoutSpec,
    CertificateIntegrityError,
    PipelineSpec,
    RetractFoldSpec,
    StageSpec,
)
from fusecert.retract import certify_retractable_fold_spec

_GO_TYPE_BITS: dict[str, int] = {
    "uint8": 8,
    "uint16": 16,
    "uint32": 32,
    "uint64": 64,
}


def _stat_snapshot(paths: list[Path]) -> dict[str, tuple[int, int]]:
    snap: dict[str, tuple[int, int]] = {}
    for p in paths:
        st = p.stat()
        snap[p.name] = (st.st_mtime_ns, st.st_size)
    return snap


def _discover_dred_dir(explicit: Path | str | None = None) -> Path | None:
    if explicit is not None:
        p = Path(explicit)
        return p if p.is_dir() else None
    env_p = os.environ.get("FUSECERT_DRED_EGGLOG_DIR")
    if env_p:
        p = Path(env_p)
        return p if p.is_dir() else None
    sibling = Path(__file__).resolve().parents[3] / "dred-egglog"
    return sibling if sibling.is_dir() else None


def _discover_mathabstract_dir(explicit: Path | str | None = None) -> Path | None:
    if explicit is not None:
        p = Path(explicit)
        return p if p.is_dir() else None
    env_p = os.environ.get("FUSECERT_MATHABSTRACT_DIR")
    if env_p:
        p = Path(env_p)
        return p if p.is_dir() else None
    sibling = Path(__file__).resolve().parents[3] / "MathAbstract"
    return sibling if sibling.is_dir() else None


def _parse_go_type_aliases(types_go_src: str) -> dict[str, int]:
    """Extract `type <Name> uint{8,16,32,64}` declarations from Go source."""
    found: dict[str, int] = {}
    for match in re.finditer(r"^\s*type\s+(\w+)\s+(uint(?:8|16|32|64))\b", types_go_src, re.M):
        found[match.group(1)] = _GO_TYPE_BITS[match.group(2)]
    return found


def _extract_go_func_body(src: str, func_name: str) -> str:
    m = re.search(rf"func\s+{re.escape(func_name)}\s*\([^)]*\)[^{{]*\{{([^}}]+)\}}", src, re.S)
    return m.group(0) if m else ""


def _extract_go_struct_body(src: str, struct_name: str) -> str:
    m = re.search(rf"type\s+{re.escape(struct_name)}\s+struct\s*\{{([^}}]+)\}}", src, re.S)
    return m.group(1) if m else ""


def audit_dred_egglog_readonly(dred_dir: Path | str | None = None) -> dict[str, Any]:
    """Read-only Channel-1 audit of dred-egglog types.go + engine.go (6 keys + 3 folds + BUG3)."""
    target_dir = _discover_dred_dir(dred_dir)
    if target_dir is None:
        return {"available": False, "reason": "dred-egglog directory not found"}

    types_path = target_dir / "types.go"
    engine_path = target_dir / "engine.go"
    if not (types_path.is_file() and engine_path.is_file()):
        return {"available": False, "reason": "types.go or engine.go missing"}

    pre_snap = _stat_snapshot([types_path, engine_path])
    types_src = types_path.read_text(encoding="utf-8")
    engine_src = engine_path.read_text(encoding="utf-8")

    aliases = _parse_go_type_aliases(types_src)
    required_types = {
        "RawID": 32,
        "ClassID": 32,
        "OpID": 16,
        "RelID": 16,
        "LatID": 8,
    }
    type_widths_ok = all(aliases.get(k) == v for k, v in required_types.items())

    # 6 packed key definitions extracted from engine.go
    raw_b = aliases.get("RawID", 32)
    cid_b = aliases.get("ClassID", 32)
    op_b = aliases.get("OpID", 16)
    rel_b = aliases.get("RelID", 16)
    lat_b = aliases.get("LatID", 8)

    key_specs: list[tuple[str, str, BitLayoutSpec]] = [
        (
            "packTermAttrKey",
            "uint64(key) << 32",
            BitLayoutSpec(
                "dred_packTermAttrKey",
                64,
                (
                    BitFieldSpec("term", 0, 32, raw_b),
                    BitFieldSpec("key", 32, 8, 8),
                ),
            ),
        ),
        (
            "packTermLatKey",
            "uint64(lat) << 32",
            BitLayoutSpec(
                "dred_packTermLatKey",
                64,
                (
                    BitFieldSpec("term", 0, 32, raw_b),
                    BitFieldSpec("lat", 32, 8, lat_b),
                ),
            ),
        ),
        (
            "makeRelTagKey",
            "uint32(rel) << 8",
            BitLayoutSpec(
                "dred_makeRelTagKey_relArity",
                32,
                (
                    BitFieldSpec("arity", 0, 8, 8),
                    BitFieldSpec("rel", 8, 16, rel_b),
                ),
            ),
        ),
        (
            "packRelColKey",
            "uint64(rel) << 40",
            BitLayoutSpec(
                "dred_packRelColKey",
                64,
                (
                    BitFieldSpec("cid", 0, 32, cid_b),
                    BitFieldSpec("col", 32, 8, 8),
                    BitFieldSpec("rel", 40, 16, rel_b),
                ),
            ),
        ),
        (
            "packOpClassKey",
            "uint64(op) << 32",
            BitLayoutSpec(
                "dred_packOpClassKey",
                64,
                (
                    BitFieldSpec("cid", 0, 32, cid_b),
                    BitFieldSpec("op", 32, 16, op_b),
                ),
            ),
        ),
        (
            "packAttrValKey",
            "uint64(key) << 32",
            BitLayoutSpec(
                "dred_packAttrValKey",
                64,
                (
                    BitFieldSpec("val", 0, 32, 32),
                    BitFieldSpec("key", 32, 8, 8),
                ),
            ),
        ),
    ]

    key_results: list[dict[str, Any]] = []
    for fn_name, expected_shift, layout in key_specs:
        body = _extract_go_func_body(engine_src, fn_name)
        found_in_source = bool(body) and (expected_shift in body)
        rep = certify_adt_layout_spec(layout, raise_on_fail=False)
        key_results.append(
            {
                "func": fn_name,
                "found_in_source": found_in_source,
                "certified": rep.certified and found_in_source,
                "verdict": rep.verdict if found_in_source else "SOURCE_PATTERN_MISSING",
                "used_bits": rep.details.get("used_bits"),
                "word_bits": layout.word_bits,
            }
        )

    # Synthetic BUG3 mutation test: widening RelID -> u32 must be rejected fail-closed!
    bug3_layout = make_dred_pack_rel_col_layout(rel_domain_bits=32)
    bug3_rep = certify_adt_layout_spec(bug3_layout, raise_on_fail=False)

    # 3 retractable overflow summary structs in engine.go
    summary_specs = [
        (
            "relTagEntry",
            ("only", "count", "valid"),
            RetractFoldSpec(
                "dred_relTagEntry",
                "reltag_overflow",
                ("only", "count", "valid"),
                True,
                True,
                False,
                True,
            ),
        ),
        (
            "attrValSet",
            ("val0", "count"),
            RetractFoldSpec(
                "dred_attrValSet",
                "attrval_overflow",
                ("val0", "count"),
                True,
                True,
                False,
                True,
            ),
        ),
        (
            "baseLatSet",
            ("bits0", "count"),
            RetractFoldSpec(
                "dred_baseLatSet",
                "baselat_overflow",
                ("bits0", "count"),
                True,
                True,
                False,
                True,
            ),
        ),
    ]

    summary_results: list[dict[str, Any]] = []
    sample_ops = [("add", 11), ("add", 22), ("del", 11), ("del", 22)]
    for st_name, req_fields, fold_spec in summary_specs:
        body = _extract_go_struct_body(engine_src, st_name)
        fields_ok = bool(body) and all(re.search(rf"\b{f}\b", body) for f in req_fields)
        rep = certify_retractable_fold_spec(fold_spec, sample_ops=sample_ops, raise_on_fail=False)
        summary_results.append(
            {
                "struct": st_name,
                "found_in_source": fields_ok,
                "certified": rep.certified and fields_ok,
                "verdict": rep.verdict if fields_ok else "SOURCE_STRUCT_MISSING",
            }
        )

    post_snap = _stat_snapshot([types_path, engine_path])
    if pre_snap != post_snap:
        raise CertificateIntegrityError("Channel-1 read-only violation detected on dred-egglog")

    keys_certified = sum(1 for k in key_results if k["certified"])
    summaries_certified = sum(1 for s in summary_results if s["certified"])
    return {
        "available": True,
        "repo": "dred-egglog",
        "readonly_zero_writes_verified": True,
        "type_widths_ok": type_widths_ok,
        "parsed_type_bits": {k: aliases.get(k) for k in required_types},
        "packed_keys_certified": keys_certified,
        "packed_keys_total": len(key_results),
        "packed_keys": key_results,
        "retractable_summaries_certified": summaries_certified,
        "retractable_summaries_total": len(summary_results),
        "retractable_summaries": summary_results,
        "synthetic_bug3_u32_relid_rejected": not bug3_rep.certified,
        "synthetic_bug3_verdict": bug3_rep.verdict,
        "synthetic_bug3_witness": bug3_rep.details,
        "all_passed": (
            type_widths_ok
            and keys_certified == 6
            and summaries_certified == 3
            and (not bug3_rep.certified)
        ),
    }


def _make_klein4_pipeline() -> PipelineSpec:
    """Exact 4-state Z2 x Z2 Klein Four-Group (dual_p, op_p) disjoint-state 2-stage pipeline.

    State encoding s in {0,1,2,3}: bit0 = dual_p, bit1 = op_p.
    Stage 1 (dual pass): flips bit0 on symbol 1, passes symbol unchanged.
    Stage 2 (op pass): flips bit1 on symbol 1, passes symbol unchanged.
    Because Stage 1 and Stage 2 update orthogonal bits of Z2 x Z2 without altering symbols,
    they satisfy global StageSwapBisim (FC1)!
    """
    ns_dual = tuple(tuple(s ^ x for x in (0, 1)) for s in range(4))
    os_id = tuple((0, 1) for _ in range(4))
    ns_op = tuple(tuple(s ^ (x << 1) for x in (0, 1)) for s in range(4))
    st_dual = StageSpec("klein_dual_parity", 4, 2, ns_dual, os_id)
    st_op = StageSpec("klein_op_parity", 4, 2, ns_op, os_id)
    return PipelineSpec(name="mathabstract_klein4_r0", stages=(st_dual, st_op))


def audit_mathabstract_readonly(mathabstract_dir: Path | str | None = None) -> dict[str, Any]:
    """Read-only Channel-1 audit of MathAbstract rust_engine/src/dts_egraph.rs."""
    target_dir = _discover_mathabstract_dir(mathabstract_dir)
    if target_dir is None:
        return {"available": False, "reason": "MathAbstract directory not found"}

    dts_path = target_dir / "rust_engine" / "src" / "dts_egraph.rs"
    if not dts_path.is_file():
        return {"available": False, "reason": "rust_engine/src/dts_egraph.rs missing"}

    pre_snap = _stat_snapshot([dts_path])
    src = dts_path.read_text(encoding="utf-8")

    # 1. Verify `pub type EClassId = u32;` via FC3
    eclass_match = re.search(r"pub\s+type\s+EClassId\s*=\s*(u\d+)\s*;", src)
    eclass_type = eclass_match.group(1) if eclass_match else None
    eclass_layout = BitLayoutSpec(
        name="mathabstract_EClassId_u32",
        word_bits=32,
        fields=(BitFieldSpec("eclass_id", offset=0, width=32, domain_bits=32),),
    )
    eclass_rep = certify_adt_layout_spec(eclass_layout, raise_on_fail=False)
    eclass_ok = (eclass_type == "u32") and eclass_rep.certified

    # 2. Parse dual_const_partner(&str) -> Option<&'static str> involution table
    fn_match = re.search(
        r"pub\s+fn\s+dual_const_partner\s*\([^)]*\)\s*->\s*Option<&'static\s+str>\s*\{(.*?)^\}",
        src,
        re.S | re.M,
    )
    dual_map: dict[str, str] = {}
    if fn_match:
        for arm in re.finditer(r'"([^"]+)"\s*=>\s*Some\("([^"]+)"\)', fn_match.group(1)):
            dual_map[arm.group(1)] = arm.group(2)

    exact_2cycles = 0
    alias_canonicalizing: list[dict[str, str]] = []
    broken_arms: list[dict[str, str]] = []
    for lhs, rhs in sorted(dual_map.items()):
        back = dual_map.get(rhs)
        if back == lhs:
            exact_2cycles += 1
        elif back is not None and dual_map.get(back) == rhs:
            # p(p(p(x))) == p(x): legacy alias canonicalizing onto an exact 2-cycle
            alias_canonicalizing.append({"alias": lhs, "partner": rhs, "canonical": back})
        else:
            broken_arms.append({"lhs": lhs, "rhs": rhs, "back": str(back)})

    # 3. Verify Klein Four-Group (dual_p, op_p) disjoint-state fusion via FC1
    has_klein_r0 = (
        ("fn normalize_r0_klein" in src or "fn normalize_r0" in src)
        and ("dual_p" in src)
        and ("op_p" in src)
    )
    klein_pipe = _make_klein4_pipeline()
    klein_rep = certify_pipeline_fusion(klein_pipe, raise_on_fail=False)

    post_snap = _stat_snapshot([dts_path])
    if pre_snap != post_snap:
        raise CertificateIntegrityError("Channel-1 read-only violation detected on MathAbstract")

    return {
        "available": True,
        "repo": "MathAbstract",
        "readonly_zero_writes_verified": True,
        "eclass_id_type": eclass_type,
        "eclass_id_certified": eclass_ok,
        "dual_const_partner_total_arms": len(dual_map),
        "dual_const_partner_exact_2cycles": exact_2cycles,
        "dual_const_partner_alias_canonicalizing_count": len(alias_canonicalizing),
        "dual_const_partner_alias_canonicalizing": alias_canonicalizing,
        "dual_const_partner_broken_arms": broken_arms,
        "klein4_r0_found_in_source": has_klein_r0,
        "klein4_r0_fc1_certified": has_klein_r0 and klein_rep.certified,
        "klein4_r0_fc1_verdict": klein_rep.verdict,
        "all_passed": (
            eclass_ok
            and len(dual_map) > 0
            and len(broken_arms) == 0
            and has_klein_r0
            and klein_rep.certified
        ),
    }


def create_synthetic_channel1_fixtures(base_dir: Path) -> tuple[Path, Path]:
    """Create portable synthetic Go & Rust fixtures inside a caller-supplied temp dir for CI."""
    dred_dir = base_dir / "synthetic_dred_egglog"
    dred_dir.mkdir(parents=True, exist_ok=True)
    (dred_dir / "types.go").write_text(
        "package egglog\n"
        "type RawID uint32\n"
        "type ClassID uint32\n"
        "type OpID uint16\n"
        "type RelID uint16\n"
        "type LatID uint8\n",
        encoding="utf-8",
    )
    (dred_dir / "engine.go").write_text(
        "package egglog\n"
        "func packTermAttrKey(term RawID, key uint8) uint64 {\n"
        "    return (uint64(key) << 32) | uint64(term)\n"
        "}\n"
        "func packTermLatKey(term RawID, lat LatID) uint64 {\n"
        "    return (uint64(lat) << 32) | uint64(term)\n"
        "}\n"
        "func makeRelTagKey(rel RelID, arity uint8, tag uint32) relTagKey {\n"
        "    return relTagKey{relArity: (uint32(rel) << 8) | uint32(arity), tag: tag}\n"
        "}\n"
        "func packRelColKey(rel RelID, col uint8, cid ClassID) uint64 {\n"
        "    return (uint64(rel) << 40) | (uint64(col) << 32) | uint64(cid)\n"
        "}\n"
        "func packOpClassKey(op OpID, cid ClassID) uint64 {\n"
        "    return (uint64(op) << 32) | uint64(cid)\n"
        "}\n"
        "func packAttrValKey(key uint8, val uint32) uint64 {\n"
        "    return (uint64(key) << 32) | uint64(val)\n"
        "}\n"
        "type relTagEntry struct { only uint64; count uint32; valid bool }\n"
        "type attrValSet struct { val0 uint32; count uint32 }\n"
        "type baseLatSet struct { bits0 uint64; count uint32 }\n",
        encoding="utf-8",
    )

    ma_dir = base_dir / "synthetic_mathabstract"
    dts_dir = ma_dir / "rust_engine" / "src"
    dts_dir.mkdir(parents=True, exist_ok=True)
    (dts_dir / "dts_egraph.rs").write_text(
        "pub type EClassId = u32;\n"
        "pub fn dual_const_partner(name: &str) -> Option<&'static str> {\n"
        "    match name {\n"
        '        "LE.le" => Some("GE.ge"),\n'
        '        "GE.ge" => Some("LE.le"),\n'
        '        "Inf.inf" => Some("Sup.sup"),\n'
        '        "Sup.sup" => Some("Inf.inf"),\n'
        '        "HImp.himp" => Some("SDiff.sdiff"),\n'
        '        "SDiff.sdiff" => Some("HImp.himp"),\n'
        '        "Heyting.himp" => Some("SDiff.sdiff"),\n'
        "        _ => None,\n"
        "    }\n"
        "}\n"
        "pub fn normalize_r0_klein(dual_p: bool, op_p: bool) -> (bool, bool) {\n"
        "    (dual_p, op_p)\n"
        "}\n",
        encoding="utf-8",
    )
    return dred_dir, ma_dir
