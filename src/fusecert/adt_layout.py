"""FC3 Composable ADT Bit-Layout Bijection Certifier (arXiv:2611.19113).

Uses Z3 QF_BV bitvector verification to prove:
- Pairwise bit-mask disjointness (M_i & M_j == 0)
- Word-width containment (offset_i + width_i <= word_bits)
- Domain-width containment (domain_bits_i <= width_i, catching BUG3 truncation collisions)
- Exact round-trip bijection decode(encode(v)) == v (SAT anti-vacuity + UNSAT negation)
- Strict injectivity (value separation)
- Transitive compositional rewrite chains L_0 -> L_1 -> ... -> L_t (catching ATK-09)
"""

from __future__ import annotations

from typing import Any

import z3

from fusecert.ir import (
    BitFieldSpec,
    BitLayoutSpec,
    CertificateIntegrityError,
    FuseCertReport,
    LayoutCollisionError,
    LayoutRewriteChain,
)


def encode_layout_py(layout: BitLayoutSpec, values: list[int] | tuple[int, ...]) -> int:
    if len(values) != len(layout.fields):
        raise LayoutCollisionError(
            f"{layout.name}: expected {len(layout.fields)} field values, got {len(values)}"
        )
    word = 0
    word_mask = (1 << layout.word_bits) - 1
    for fld, val in zip(layout.fields, values, strict=True):
        field_mask = (1 << fld.width) - 1
        word |= ((val & field_mask) << fld.offset) & word_mask
    return word & word_mask


def decode_layout_py(layout: BitLayoutSpec, word: int) -> list[int]:
    out: list[int] = []
    for fld in layout.fields:
        field_mask = (1 << fld.width) - 1
        out.append((word >> fld.offset) & field_mask)
    return out


def certify_adt_layout_spec(
    layout: BitLayoutSpec,
    raise_on_fail: bool = True,
) -> FuseCertReport:
    """Certify FC3 disjoint bit-layout round-trip bijection and injectivity in Z3 QF_BV."""
    W = layout.word_bits
    if W not in (8, 16, 32, 64, 128):
        msg = f"FC3 rejected '{layout.name}': unsupported word width {W}"
        if raise_on_fail:
            raise LayoutCollisionError(msg)
        return FuseCertReport("FC3", layout.name, False, "REJECTED_WORD_WIDTH", {"reason": msg})

    if not layout.fields:
        msg = f"FC3 rejected '{layout.name}': empty bit-layout"
        if raise_on_fail:
            raise LayoutCollisionError(msg)
        return FuseCertReport("FC3", layout.name, False, "REJECTED_EMPTY", {"reason": msg})

    # Structural precondition checks + explicit collision witness synthesis on violation
    for fld in layout.fields:
        if fld.width <= 0 or fld.offset < 0 or fld.offset + fld.width > W:
            msg = (
                f"FC3 rejected '{layout.name}': field '{fld.name}' "
                f"[{fld.offset}, {fld.offset + fld.width}) exceeds {W}-bit word"
            )
            if raise_on_fail:
                raise LayoutCollisionError(msg)
            return FuseCertReport(
                "FC3", layout.name, False, "REJECTED_OUT_OF_WORD_BOUNDS", {"field": fld.name}
            )
        if fld.effective_domain_bits > fld.width:
            # Synthesize concrete BUG3 collision witness via Z3 QF_BV!
            dom = fld.effective_domain_bits
            v1 = z3.BitVec(f"{fld.name}_1", dom)
            v2 = z3.BitVec(f"{fld.name}_2", dom)
            # Extend/truncate to W bits then shift left by fld.offset
            ext1 = z3.ZeroExt(W - dom, v1) if dom < W else z3.Extract(W - 1, 0, v1)
            ext2 = z3.ZeroExt(W - dom, v2) if dom < W else z3.Extract(W - 1, 0, v2)
            # Note: mask to field slot width OR shift off MSB (both lose upper domain bits)
            slot_mask = z3.BitVecVal(((1 << fld.width) - 1), W)
            p1 = (ext1 & slot_mask) << fld.offset
            p2 = (ext2 & slot_mask) << fld.offset
            s_col = z3.Solver()
            s_col.add(v1 != v2, p1 == p2)
            res = s_col.check()
            if res == z3.unknown:
                raise CertificateIntegrityError(f"FC3 Z3 unknown on {layout.name} domain collision")
            witness: dict[str, Any] = {
                "field": fld.name,
                "domain_bits": dom,
                "slot_width": fld.width,
            }
            if res == z3.sat:
                m = s_col.model()
                witness["val1"] = int(str(m.eval(v1, model_completion=True)))
                witness["val2"] = int(str(m.eval(v2, model_completion=True)))
            if raise_on_fail:
                raise LayoutCollisionError(
                    f"FC3 rejected '{layout.name}': field '{fld.name}' domain ({dom}b) exceeds "
                    f"slot width ({fld.width}b); collision witness={witness}"
                )
            return FuseCertReport(
                "FC3", layout.name, False, "REJECTED_DOMAIN_OVERFLOW_COLLISION", witness
            )

    # Z3 QF_BV verification: mask disjointness + SAT anti-vacuity + UNSAT round-trip negation
    masks: list[int] = []
    for fld in layout.fields:
        masks.append(((1 << fld.width) - 1) << fld.offset)

    # Check pairwise bitmask overlap
    for i in range(len(layout.fields)):
        for j in range(i + 1, len(layout.fields)):
            overlap = masks[i] & masks[j]
            if overlap != 0:
                detail = {
                    "field_a": layout.fields[i].name,
                    "field_b": layout.fields[j].name,
                    "overlap_mask": hex(overlap),
                }
                if raise_on_fail:
                    raise LayoutCollisionError(
                        f"FC3 rejected '{layout.name}': overlapping fields "
                        f"'{layout.fields[i].name}' & '{layout.fields[j].name}' "
                        f"(overlap={hex(overlap)})"
                    )
                return FuseCertReport("FC3", layout.name, False, "REJECTED_OVERLAP_MASK", detail)

    # Full Z3 QF_BV round-trip bijection proof
    vars_bv = [z3.BitVec(f"f_{idx}_{fld.name}", fld.width) for idx, fld in enumerate(layout.fields)]
    word_expr: z3.BitVecRef = z3.BitVecVal(0, W)
    for fld, vb in zip(layout.fields, vars_bv, strict=True):
        widened = z3.ZeroExt(W - fld.width, vb) if fld.width < W else vb
        word_expr = word_expr | (widened << fld.offset)

    dec_eqs = []
    for fld, vb in zip(layout.fields, vars_bv, strict=True):
        extracted = z3.Extract(fld.offset + fld.width - 1, fld.offset, word_expr)
        dec_eqs.append(extracted == vb)

    # 1. SAT anti-vacuity (non-zero assignment satisfies round-trip)
    s_sat = z3.Solver()
    for fld, vb in zip(layout.fields, vars_bv, strict=True):
        s_sat.add(vb == z3.BitVecVal(min(1, (1 << fld.width) - 1), fld.width))
    s_sat.add(*dec_eqs)
    r_sat = s_sat.check()
    if r_sat == z3.unknown:
        raise CertificateIntegrityError(f"FC3 Z3 unknown on anti-vacuity for {layout.name}")
    if r_sat != z3.sat:
        raise LayoutCollisionError(f"FC3 anti-vacuity failed for {layout.name}")

    # 2. UNSAT negation of round-trip bijection
    s_unsat = z3.Solver()
    s_unsat.add(z3.Not(z3.And(*dec_eqs)))
    r_unsat = s_unsat.check()
    if r_unsat == z3.unknown:
        raise CertificateIntegrityError(f"FC3 Z3 unknown on round-trip for {layout.name}")
    if r_unsat != z3.unsat:
        if raise_on_fail:
            raise LayoutCollisionError(f"FC3 round-trip bijection failed for {layout.name}")
        return FuseCertReport("FC3", layout.name, False, "REJECTED_ROUNDTRIP_FAILED", {})

    # 3. UNSAT negation of strict injectivity
    vars_bv2 = [
        z3.BitVec(f"g_{idx}_{fld.name}", fld.width) for idx, fld in enumerate(layout.fields)
    ]
    word_expr2: z3.BitVecRef = z3.BitVecVal(0, W)
    for fld, vb in zip(layout.fields, vars_bv2, strict=True):
        widened = z3.ZeroExt(W - fld.width, vb) if fld.width < W else vb
        word_expr2 = word_expr2 | (widened << fld.offset)

    s_inj = z3.Solver()
    s_inj.add(word_expr == word_expr2)
    s_inj.add(z3.Or(*[a != b for a, b in zip(vars_bv, vars_bv2, strict=True)]))
    r_inj = s_inj.check()
    if r_inj == z3.unknown:
        raise CertificateIntegrityError(f"FC3 Z3 unknown on injectivity for {layout.name}")
    if r_inj != z3.unsat:
        if raise_on_fail:
            raise LayoutCollisionError(f"FC3 injectivity failed for {layout.name}")
        return FuseCertReport("FC3", layout.name, False, "REJECTED_NOT_INJECTIVE", {})

    used_bits = sum(f.width for f in layout.fields)
    return FuseCertReport(
        law="FC3",
        target=layout.name,
        certified=True,
        verdict="CERTIFIED_DISJOINT_BIJECTION",
        details={
            "word_bits": W,
            "used_bits": used_bits,
            "num_fields": len(layout.fields),
            "z3_anti_vacuity": "sat",
            "z3_roundtrip_negation": "unsat",
            "z3_injectivity_negation": "unsat",
        },
    )


def certify_layout_rewrite_chain(
    chain: LayoutRewriteChain,
    raise_on_fail: bool = True,
) -> FuseCertReport:
    """Certify transitive composition of layout rewrites L_0 -> L_1 -> ... -> L_t (ATK-09 guard)."""
    if len(chain.layouts) < 2:
        raise LayoutCollisionError(f"FC3 chain '{chain.name}' requires >= 2 layouts")

    step_reports: list[dict[str, Any]] = []
    # First certify every individual layout
    for lay in chain.layouts:
        rep = certify_adt_layout_spec(lay, raise_on_fail=raise_on_fail)
        if not rep.certified:
            return FuseCertReport(
                law="FC3",
                target=chain.name,
                certified=False,
                verdict="REJECTED_CHAIN_LAYOUT_INVALID",
                details={"failed_layout": lay.name, "inner_verdict": rep.verdict},
            )
        step_reports.append({"layout": lay.name, "verdict": rep.verdict})

    # Verify field-count and domain-width preservation across every adjacent step L_i -> L_{i+1}
    base = chain.layouts[0]
    for idx in range(len(chain.layouts) - 1):
        src = chain.layouts[idx]
        dst = chain.layouts[idx + 1]
        if len(src.fields) != len(dst.fields):
            msg = (
                f"FC3 chain '{chain.name}' step {idx}: field count mismatch "
                f"({len(src.fields)} vs {len(dst.fields)})"
            )
            if raise_on_fail:
                raise LayoutCollisionError(msg)
            return FuseCertReport(
                "FC3", chain.name, False, "REJECTED_CHAIN_ARITY_MISMATCH", {"step": idx}
            )
        for sf, df in zip(src.fields, dst.fields, strict=True):
            # Domain from step 0 must fit in every downstream step's physical slot width!
            if sf.effective_domain_bits > df.width or sf.width > df.width:
                detail = {
                    "step": idx,
                    "src_layout": src.name,
                    "dst_layout": dst.name,
                    "field": df.name,
                    "required_bits": max(sf.width, sf.effective_domain_bits),
                    "dst_width": df.width,
                }
                if raise_on_fail:
                    raise LayoutCollisionError(
                        f"FC3 chain '{chain.name}' step {idx} breaks domain bound on "
                        f"'{df.name}': needs {detail['required_bits']}b, dst has {df.width}b"
                    )
                return FuseCertReport(
                    "FC3", chain.name, False, "REJECTED_CHAIN_DOMAIN_TRUNCATION", detail
                )

    return FuseCertReport(
        law="FC3",
        target=chain.name,
        certified=True,
        verdict="CERTIFIED_REWRITE_CHAIN",
        details={
            "num_steps": len(chain.layouts) - 1,
            "base_layout": base.name,
            "final_layout": chain.layouts[-1].name,
            "steps": step_reports,
        },
    )


def make_dred_pack_rel_col_layout(rel_domain_bits: int = 16) -> BitLayoutSpec:
    """dred-egglog packRelColKey(rel, col, cid) layout (set rel_domain_bits=32 for BUG3)."""
    return BitLayoutSpec(
        name=f"dred_packRelColKey_rel{rel_domain_bits}b",
        word_bits=64,
        fields=(
            BitFieldSpec("cid", offset=0, width=32, domain_bits=32),
            BitFieldSpec("col", offset=32, width=8, domain_bits=8),
            BitFieldSpec("rel", offset=40, width=16, domain_bits=rel_domain_bits),
        ),
    )
