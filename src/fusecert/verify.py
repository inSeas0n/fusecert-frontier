"""3-way semantic-fidelity verifier (Lean 4.37.0 golden_vectors <-> Python/Z3 <-> C++20/AVX-512).

Enforces fail-closed checks:
- Strict FIPS 180-4 SHA-256 verification of artifacts/golden_vectors.json against .sha256
  using both Python hashlib and native fc_sha256_canonical (blocks ATK-12 tampered digest).
- Strict schema validation rejecting unknown keys (blocks ATK-12 unknown-key smuggling).
- Exact 0-drift parity across Lean 4.37.0, Python/Z3, C++20 AVX-512F, and C++20 Scalar.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

from fusecert.adt_layout import (
    certify_adt_layout_spec,
    decode_layout_py,
    encode_layout_py,
    make_dred_pack_rel_col_layout,
)
from fusecert.fusion import (
    eval_pipeline_fused,
    eval_pipeline_seq,
    make_gibbons_oliveira_stage,
    make_triple4_pipeline,
)
from fusecert.ir import (
    BitFieldSpec,
    BitLayoutSpec,
    CertificateIntegrityError,
    PipelineSpec,
    validate_strict_schema,
)
from fusecert.native_bridge import (
    native_eval_disjoint_golden,
    native_eval_rw_batch,
    native_eval_traversal_fused_vs_seq,
    native_pack_unpack_adt64,
    native_pack_unpack_adt64_generic,
    native_retractable_group_fold,
    native_sha256_hex,
)
from fusecert.retract import eval_group_fold_trace, eval_reltag_trace
from fusecert.rw_cert import certify_rw_quotient, make_bug4_interface

_TOP_LEVEL_KEYS = {
    "schema_version",
    "lean_version",
    "fc1_disjoint_cases",
    "fc1_bug1a_gibbons",
    "fc1_bug1b_triple4",
    "fc2_group_fold_cases",
    "fc2_reltag_cases",
    "fc2_bug2_max_info_loss",
    "fc3_dred_pack_cases",
    "fc3_dred_relarity_cases",
    "fc3_bug3_u32_collision",
    "fc4_rw_ideal_trace",
    "fc4_bug4_depth_bomb",
    "sha256_self_test",
}


def default_golden_path() -> Path:
    return Path(__file__).resolve().parents[2] / "artifacts" / "golden_vectors.json"


def _eval_disjoint_py(sa0: int, sb0: int, inputs: list[int]) -> dict[str, Any]:
    # Sequential: pass A then pass B
    sa = sa0 & 0xF
    mid: list[int] = []
    for x in inputs:
        mid.append((x + sa) & 0xF)
        sa = (sa + x) & 0xF
    sb = sb0 & 0xF
    seq_out: list[int] = []
    for y in mid:
        seq_out.append((y + sb) & 0xF)
        sb = (sb ^ y) & 0xF

    # Fused single-pass
    fsa = sa0 & 0xF
    fsb = sb0 & 0xF
    fus_out: list[int] = []
    for x in inputs:
        y = (x + fsa) & 0xF
        fsa = (fsa + x) & 0xF
        z = (y + fsb) & 0xF
        fsb = (fsb ^ y) & 0xF
        fus_out.append(z)

    return {
        "seq_sa": sa,
        "seq_sb": sb,
        "seq_out": seq_out,
        "fused_sa": fsa,
        "fused_sb": fsb,
        "fused_out": fus_out,
        "parity": (sa == fsa and sb == fsb and seq_out == fus_out),
    }


def load_and_verify_golden_json(
    golden_path: Path | str | None = None,
    sha256_path: Path | str | None = None,
    dll_path: Path | str | None = None,
    verify_native_sha: bool = True,
) -> tuple[dict[str, Any], str]:
    """Load golden_vectors.json with strict SHA-256 & strict schema verification."""
    gpath = Path(golden_path) if golden_path is not None else default_golden_path()
    spath = Path(sha256_path) if sha256_path is not None else Path(f"{gpath}.sha256")
    if not gpath.is_file():
        raise CertificateIntegrityError(f"Golden vector file missing: {gpath}")
    if not spath.is_file():
        raise CertificateIntegrityError(f"Golden SHA-256 sidecar missing: {spath}")

    raw_bytes = gpath.read_bytes()
    expected_line = spath.read_text(encoding="utf-8").strip().split()[0].lower()
    py_digest = hashlib.sha256(raw_bytes).hexdigest().lower()
    if py_digest != expected_line:
        raise CertificateIntegrityError(
            f"SHA-256 mismatch on {gpath.name}: expected {expected_line}, got {py_digest}"
        )

    if verify_native_sha:
        native_digest = native_sha256_hex(raw_bytes, dll_path=dll_path)
        if native_digest != expected_line:
            raise CertificateIntegrityError(
                f"Native SHA-256 mismatch on {gpath.name}: expected {expected_line}, "
                f"got {native_digest}"
            )

    try:
        payload = json.loads(raw_bytes.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise CertificateIntegrityError(f"Invalid JSON in {gpath.name}: {exc}") from exc

    validate_strict_schema(
        payload,
        allowed_keys=_TOP_LEVEL_KEYS,
        required_keys=_TOP_LEVEL_KEYS,
        context="golden_vectors.json",
    )
    if payload["schema_version"] != "fusecert-golden-v1":
        raise CertificateIntegrityError(
            f"Unsupported schema_version: {payload['schema_version']!r}"
        )
    return payload, py_digest


def verify_three_way_golden(
    golden_path: Path | str | None = None,
    sha256_path: Path | str | None = None,
    dll_path: Path | str | None = None,
) -> dict[str, Any]:
    """Verify 100% 3-way bit-exact parity: Lean 4.37.0 <-> Python/Z3 <-> C++20/AVX-512 + Scalar."""
    data, file_sha = load_and_verify_golden_json(
        golden_path=golden_path,
        sha256_path=sha256_path,
        dll_path=dll_path,
        verify_native_sha=True,
    )

    checks_run = 0
    mismatches: list[str] = []

    def _expect(label: str, cond: bool, detail: str = "") -> None:
        nonlocal checks_run
        checks_run += 1
        if not cond:
            mismatches.append(f"{label}: {detail}")

    # 0. SHA-256 self-test (Lean == Python == Native C++20)
    st = data["sha256_self_test"]
    st_bytes = st["input"].encode("utf-8")
    py_st = hashlib.sha256(st_bytes).hexdigest()
    nat_st = native_sha256_hex(st_bytes, dll_path=dll_path)
    _expect("sha256_self_test", st["digest"] == py_st == nat_st, f"{st['digest']} vs {py_st}")

    # 1. FC1 disjoint 2-stage cases (Lean == Python == Native Seq/Fused)
    for case in data["fc1_disjoint_cases"]:
        py_res = _eval_disjoint_py(case["sa0"], case["sb0"], case["inputs"])
        nat_res = native_eval_disjoint_golden(
            case["sa0"], case["sb0"], case["inputs"], mode=0, dll_path=dll_path
        )
        ok = (
            py_res["parity"]
            and nat_res["parity"]
            and case["seq_sa"] == py_res["seq_sa"] == nat_res["seq_sa"] == nat_res["fused_sa"]
            and case["seq_sb"] == py_res["seq_sb"] == nat_res["seq_sb"] == nat_res["fused_sb"]
            and case["seq_out"] == py_res["seq_out"] == nat_res["seq_out"] == nat_res["fused_out"]
        )
        _expect(f"fc1_{case['name']}", ok, f"py={py_res}, nat={nat_res}")

    # 2. FC1 BUG1a Gibbons-Oliveira (Lean == Python == Native)
    b1a = data["fc1_bug1a_gibbons"]
    go_st = make_gibbons_oliveira_stage()
    go_pipe = PipelineSpec("go_self", (go_st, go_st))
    py_seq_s, py_seq_o = eval_pipeline_seq(go_pipe, b1a["s0"], b1a["inputs"])
    py_fus_s, py_fus_o = eval_pipeline_fused(go_pipe, b1a["s0"], b1a["inputs"])
    nat_go = native_eval_traversal_fused_vs_seq(
        go_pipe, b1a["s0"], b1a["inputs"], mode=0, dll_path=dll_path
    )
    _expect(
        "fc1_bug1a_gibbons",
        (
            not b1a["fuses"]
            and not nat_go["parity"]
            and b1a["seq_state"] == py_seq_s == nat_go["seq_state"]
            and b1a["fused_state"] == py_fus_s == nat_go["fused_state"]
            and b1a["seq_out"] == py_seq_o == nat_go["seq_out"]
            and b1a["fused_out"] == py_fus_o == nat_go["fused_out"]
        ),
        f"nat={nat_go}",
    )

    # 3. FC1 BUG1b 4-state triple (Lean == Python == Native)
    b1b = data["fc1_bug1b_triple4"]
    t4_pipe = make_triple4_pipeline()
    t4_in = [0] * b1b["length"]
    t4_seq_s, _ = eval_pipeline_seq(t4_pipe, b1b["s0"], t4_in)
    t4_fus_s, _ = eval_pipeline_fused(t4_pipe, b1b["s0"], t4_in)
    nat_t4 = native_eval_traversal_fused_vs_seq(
        t4_pipe, b1b["s0"], t4_in, mode=0, dll_path=dll_path
    )
    _expect(
        "fc1_bug1b_triple4",
        (
            not b1b["fuses"]
            and not nat_t4["parity"]
            and b1b["seq_state"] == t4_seq_s == nat_t4["seq_state"]
            and b1b["fused_state"] == t4_fus_s == nat_t4["fused_state"]
        ),
        f"nat={nat_t4}",
    )

    # 4. FC2 retractable group folds (Lean == Python == Native AVX-512 == Native Scalar)
    for case in data["fc2_group_fold_cases"]:
        ops_py = [(op["op"], int(op["val"])) for op in case["ops"]]
        vals = [int(op["val"]) for op in case["ops"]]
        signs = [1 if op["op"] == "add" else -1 for op in case["ops"]]
        py_t = eval_group_fold_trace(ops_py)
        avx_t = native_retractable_group_fold(vals, signs, force_scalar=False, dll_path=dll_path)
        sca_t = native_retractable_group_fold(vals, signs, force_scalar=True, dll_path=dll_path)
        lean_t = (case["sum"], case["count"], case["sum_sq"])
        _expect(f"fc2_{case['name']}", lean_t == py_t == avx_t == sca_t, f"{lean_t} vs {avx_t}")

    # 5. FC2 relTagEntry counted overflow cases (Lean == Python)
    for case in data["fc2_reltag_cases"]:
        ops_py = [(op["op"], int(op["val"])) for op in case["ops"]]
        cnt, valid = eval_reltag_trace(ops_py)
        _expect(
            f"fc2_{case['name']}",
            cnt == case["count"] and valid == case["valid"],
            f"py=({cnt}, {valid})",
        )

    # 6. FC2 BUG2 max info loss
    b2 = data["fc2_bug2_max_info_loss"]
    _expect(
        "fc2_bug2_max_info_loss",
        (
            max(b2["bag_a"]) == b2["max_before_a"] == b2["max_before_b"] == max(b2["bag_b"])
            and max(x for x in b2["bag_a"] if x != 2) == b2["max_after_del2_a"]
            and max(x for x in b2["bag_b"] if x != 2) == b2["max_after_del2_b"]
            and b2["max_after_del2_a"] != b2["max_after_del2_b"]
        ),
        "BUG2 witness check failed",
    )

    # 7. FC3 dred-egglog packRelColKey (Lean == Python == Native AVX-512 == Native Scalar)
    relcol_layout = make_dred_pack_rel_col_layout(16)
    rel_list = [int(c["rel"]) for c in data["fc3_dred_pack_cases"]]
    col_list = [int(c["col"]) for c in data["fc3_dred_pack_cases"]]
    cid_list = [int(c["cid"]) for c in data["fc3_dred_pack_cases"]]
    avx_pack = native_pack_unpack_adt64(
        rel_list, col_list, cid_list, force_scalar=False, return_buffers=True, dll_path=dll_path
    )
    sca_pack = native_pack_unpack_adt64(
        rel_list, col_list, cid_list, force_scalar=True, return_buffers=True, dll_path=dll_path
    )
    for idx, case in enumerate(data["fc3_dred_pack_cases"]):
        py_w = encode_layout_py(relcol_layout, [case["cid"], case["col"], case["rel"]])
        py_dec = decode_layout_py(relcol_layout, py_w)
        ok = (
            avx_pack["bijection_ok"]
            and sca_pack["bijection_ok"]
            and case["packed"] == py_w == avx_pack["packed"][idx] == sca_pack["packed"][idx]
            and [case["unpacked_cid"], case["unpacked_col"], case["unpacked_rel"]] == py_dec
            and avx_pack["unpacked_rel"][idx] == sca_pack["unpacked_rel"][idx] == case["rel"]
            and avx_pack["unpacked_col"][idx] == sca_pack["unpacked_col"][idx] == case["col"]
            and avx_pack["unpacked_cid"][idx] == sca_pack["unpacked_cid"][idx] == case["cid"]
        )
        _expect(f"fc3_{case['name']}", ok, f"py_w={py_w}, avx={avx_pack['packed'][idx]}")

    # 8. FC3 dred-egglog makeRelTagKey relArity (Lean == Python == Native Generic)
    relarity_layout = BitLayoutSpec(
        "dred_relArity",
        32,
        (BitFieldSpec("arity", 0, 8, 8), BitFieldSpec("rel", 8, 16, 16)),
    )
    ar_vals = [int(c["arity"]) for c in data["fc3_dred_relarity_cases"]]
    rl_vals = [int(c["rel"]) for c in data["fc3_dred_relarity_cases"]]
    gen_avx = native_pack_unpack_adt64_generic(
        [0, 8], [8, 16], [ar_vals, rl_vals], force_scalar=False, dll_path=dll_path
    )
    gen_sca = native_pack_unpack_adt64_generic(
        [0, 8], [8, 16], [ar_vals, rl_vals], force_scalar=True, dll_path=dll_path
    )
    for idx, case in enumerate(data["fc3_dred_relarity_cases"]):
        py_w = encode_layout_py(relarity_layout, [case["arity"], case["rel"]])
        py_dec = decode_layout_py(relarity_layout, py_w)
        ok = (
            gen_avx["bijection_ok"]
            and gen_sca["bijection_ok"]
            and case["packed"] == py_w == gen_avx["packed"][idx] == gen_sca["packed"][idx]
            and py_dec == [case["unpacked_arity"], case["unpacked_rel"]]
        )
        _expect(f"fc3_{case['name']}", ok, f"py_w={py_w}")

    # 9. FC3 BUG3 u32 RelID collision (Lean == Python == Z3)
    b3 = data["fc3_bug3_u32_collision"]
    p1 = (((b3["rel1"] << 40) | (b3["col"] << 32) | b3["cid"]) & 0xFFFFFFFFFFFFFFFF)
    p2 = (((b3["rel2"] << 40) | (b3["col"] << 32) | b3["cid"]) & 0xFFFFFFFFFFFFFFFF)
    bug3_rep = certify_adt_layout_spec(make_dred_pack_rel_col_layout(32), raise_on_fail=False)
    _expect(
        "fc3_bug3_u32_collision",
        (
            b3["rel1"] != b3["rel2"]
            and p1 == b3["packed1"] == p2 == b3["packed2"]
            and not bug3_rep.certified
        ),
        f"p1={p1}, p2={p2}",
    )

    # 10. FC4 RW ideal trace & BUG4 depth-2 parity bomb (Lean == Python == Native AVX-512 & Scalar)
    rw_tr = data["fc4_rw_ideal_trace"]
    regs = [0] * rw_tr["m"]
    for idx_v, bit_b in rw_tr["writes"]:
        regs[idx_v] = bit_b
    _expect("fc4_rw_ideal_trace", regs == rw_tr["final_reads"], f"regs={regs}")

    b4 = data["fc4_bug4_depth_bomb"]
    b4_iface = make_bug4_interface()
    b4_rep = certify_rw_quotient(b4_iface, raise_on_fail=False)
    # Also confirm exact depth-2 RAW witness: state (0,1) -> write(0,1) -> (1,1) -> read0=0 != 1
    b4_after_w1 = b4_iface.write_fn(0, 1, 1)
    b4_after_w0 = b4_iface.write_fn(b4_after_w1, 0, 1)
    b4_raw0 = b4_iface.read_fn(b4_after_w0, 0)
    b4_raw1 = b4_iface.read_fn(b4_after_w0, 1)
    st_arr = [0, 1, 2, 3, 0x1000000000000003]
    rw_sound_avx = native_eval_rw_batch(st_arr, 4, False, False, dll_path=dll_path)
    rw_sound_sca = native_eval_rw_batch(st_arr, 4, False, True, dll_path=dll_path)
    rw_bug4_avx = native_eval_rw_batch(st_arr, 4, True, False, dll_path=dll_path)
    rw_bug4_sca = native_eval_rw_batch(st_arr, 4, True, True, dll_path=dll_path)
    _expect(
        "fc4_bug4_depth_bomb",
        (
            b4["depth1_all_pass"]
            and not b4_rep.certified
            and b4_rep.verdict in ("REJECTED_RAW_VIOLATION", "REJECTED_NI_VIOLATION")
            and b4_rep.details.get("depth") == 2
            and b4_raw0 == b4["depth2_read0"]
            and b4_raw1 == b4["depth2_read1"]
            and b4_raw0 != b4["expected_raw0"]
            and rw_sound_avx["passed"]
            and rw_sound_sca["passed"]
            and rw_sound_avx["violations"] == 0 == rw_sound_sca["violations"]
            and not rw_bug4_avx["passed"]
            and not rw_bug4_sca["passed"]
            and rw_bug4_avx["violations"] == rw_bug4_sca["violations"] > 0
        ),
        f"b4_rep={b4_rep.verdict}, avx_v={rw_bug4_avx['violations']}",
    )

    if mismatches:
        raise CertificateIntegrityError(
            f"3-way golden verification failed ({len(mismatches)} mismatch(es)): {mismatches}"
        )

    return {
        "three_way_parity": True,
        "checks_passed": checks_run,
        "mismatches": 0,
        "golden_sha256": file_sha,
        "lean_version": data["lean_version"],
        "schema_version": data["schema_version"],
    }
