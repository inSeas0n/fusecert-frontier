"""FuseCert v1.0.0 — Full Cohort A / B / C Verification & Benchmark Runner.

Produces `artifacts/phase1_report.json`:
- Cohort A: 100% 3-way golden parity (Lean 4.37.0 <-> Python/Z3 <-> C++20/AVX-512),
            156/256 Gibbons-Oliveira sweep, 3-state vs 4-state triple check,
            (2t+1)-stage 2^t counterexample scaling (t=1..8), 14 Flink retractable folds,
            and RW exploration sweep (m in {2, 4, 8, 12, 16}).
- Cohort B: Strictly read-only Channel-1 audits of dred-egglog & MathAbstract (0 writes)
            plus quiescent Ryzen 7 9800X3D AVX-512 vs. Scalar vs. Python microbenchmarks
            (N >= 100,000 elements, n_boot = 5,000 paired bootstrap 95% CIs, 0 drift).
- Cohort C: 12/12 adversarial red-team attacks (ATK-01..ATK-12) blocked fail-closed.
"""

from __future__ import annotations

import array
import ctypes
import gc
import json
import os
import platform
import random
import statistics
import tempfile
import time
from pathlib import Path
from typing import Any

import z3

from fusecert.adt_layout import make_dred_pack_rel_col_layout
from fusecert.channel1_audit import audit_dred_egglog_readonly, audit_mathabstract_readonly
from fusecert.fusion import (
    make_exponential_counterexample_pipeline,
    make_gibbons_oliveira_stage,
    make_triple4_pipeline,
    sweep_gibbons_oliveira_256,
    verify_3state_sharp_z3,
    verify_exponential_family_witness,
)
from fusecert.ir import (
    BitFieldSpec,
    BitLayoutSpec,
    CertificateIntegrityError,
    ExplorationConfig,
    FusionUnsafeError,
    LayoutCollisionError,
    LayoutRewriteChain,
    PipelineSpec,
    RetractFoldSpec,
    RetractionUnsoundError,
    RWViolationError,
    validate_strict_schema,
)
from fusecert.native_bridge import load_native_lib, native_info
from fusecert.retract import _z3_require, run_flink_retraction_suite
from fusecert.rw_cert import make_bug4_interface, run_rw_exploration_sweep
from fusecert.shim import (
    certify_adt_layout,
    certify_exploration_budget,
    certify_layout_chain,
    certify_retractable_fold,
    certify_rw_interface,
    certify_traversal_fusion,
)
from fusecert.verify import (
    default_golden_path,
    load_and_verify_golden_json,
    verify_three_way_golden,
)

_U8_P = ctypes.POINTER(ctypes.c_uint8)
_I8_P = ctypes.POINTER(ctypes.c_int8)
_U16_P = ctypes.POINTER(ctypes.c_uint16)
_I32_P = ctypes.POINTER(ctypes.c_int32)
_U32_P = ctypes.POINTER(ctypes.c_uint32)
_I64_P = ctypes.POINTER(ctypes.c_int64)
_U64_P = ctypes.POINTER(ctypes.c_uint64)


def _paired_bootstrap_ratio_ci(
    baseline_ns: list[float],
    fast_ns: list[float],
    n_boot: int = 5000,
    seed: int = 20261217,
) -> dict[str, float]:
    """Paired median speedup ratio with 95% percentile bootstrap CI (n_boot >= 5000)."""
    assert len(baseline_ns) == len(fast_ns) and len(baseline_ns) > 0
    k = len(baseline_ns)
    point = statistics.median(baseline_ns) / max(1e-9, statistics.median(fast_ns))
    rng = random.Random(seed)
    ratios: list[float] = []
    for _ in range(n_boot):
        idxs = [rng.randrange(k) for _ in range(k)]
        b_med = statistics.median(baseline_ns[i] for i in idxs)
        f_med = statistics.median(fast_ns[i] for i in idxs)
        ratios.append(b_med / max(1e-9, f_med))
    ratios.sort()
    lo = ratios[int(0.025 * n_boot)]
    hi = ratios[int(0.975 * n_boot)]
    return {
        "speedup_median": round(point, 3),
        "ci95_low": round(lo, 3),
        "ci95_high": round(hi, 3),
        "n_boot": n_boot,
    }


def run_cohort_a() -> dict[str, Any]:
    """Cohort A: 3-way parity, Gibbons-Oliveira 156/256, 2^t scaling, Flink folds, RW sweep."""
    t0 = time.perf_counter()
    three_way = verify_three_way_golden()
    go_sweep = sweep_gibbons_oliveira_256()
    sharp_3state = verify_3state_sharp_z3()
    t4_rep = certify_traversal_fusion(make_triple4_pipeline(), raise_on_fail=False)
    exp_scaling = [verify_exponential_family_witness(t) for t in range(1, 9)]
    flink_suite = run_flink_retraction_suite()
    rw_sweep = run_rw_exploration_sweep(seed=20261217)
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)

    all_passed = (
        three_way["three_way_parity"]
        and three_way["mismatches"] == 0
        and go_sweep["failing"] == 156
        and go_sweep["passing"] == 100
        and go_sweep["gibbons_stage_code_in_failing"]
        and sharp_3state
        and (not t4_rep.certified)
        and all(
            e["verified_shorter_matches"] and e["verified_witness_diverges"]
            for e in exp_scaling
        )
        and flink_suite["all_expected_matched"]
        and all(
            r["fixed_walk_false_pass_rate"] == 1.0
            and r["geometric_detection_rate"] > 0.25
            and r["worst_case_budget_certified"]
            and r["sub_half_depth_zero_run_rejected"]
            for r in rw_sweep["sweep_m"]
        )
    )
    return {
        "all_passed": all_passed,
        "elapsed_ms": elapsed_ms,
        "three_way_golden_parity": three_way,
        "gibbons_oliveira_256": go_sweep,
        "sharp_3state_unsat": sharp_3state,
        "bug1b_triple4_rejected": not t4_rep.certified,
        "exponential_2powt_scaling": exp_scaling,
        "flink_retraction_suite": flink_suite,
        "rw_exploration_sweep": rw_sweep,
    }


def _bench_fc1_traversal(
    lib: ctypes.CDLL, n: int, n_reps: int, n_boot: int
) -> dict[str, Any]:
    rng = random.Random(101)
    inputs = array.array("B", (rng.randrange(16) for _ in range(n)))
    seq_buf = array.array("B", [0]) * n
    fus_buf = array.array("B", [0]) * n
    in_p = ctypes.cast(inputs.buffer_info()[0], _U8_P)
    seq_p = ctypes.cast(seq_buf.buffer_info()[0], _U8_P)
    fus_p = ctypes.cast(fus_buf.buffer_info()[0], _U8_P)
    null_u8 = ctypes.cast(0, _U8_P)
    ssa, ssb, fsa, fsb = ctypes.c_uint8(0), ctypes.c_uint8(0), ctypes.c_uint8(0), ctypes.c_uint8(0)
    fmis = ctypes.c_int64(-1)

    # Parity pre-check (both modes + Python reference)
    rc = lib.fc_eval_disjoint_golden(
        1, 2, in_p, n, 0, seq_p, fus_p,
        ctypes.byref(ssa), ctypes.byref(ssb), ctypes.byref(fsa), ctypes.byref(fsb),
        ctypes.byref(fmis),
    )
    assert rc == 1 and fmis.value == -1 and ssa.value == fsa.value and ssb.value == fsb.value

    # Python reference parity & timing (5 reps since Python over 200k takes ~20ms/rep)
    py_times: list[float] = []
    py_sa_ref, py_sb_ref = 0, 0
    py_out_ref: list[int] = []
    for _ in range(5):
        t0 = time.perf_counter_ns()
        sa, sb = 1, 2
        out_py = [0] * n
        for i, x in enumerate(inputs):
            y = (x + sa) & 15
            sa = (sa + x) & 15
            out_py[i] = (y + sb) & 15
            sb = (sb ^ y) & 15
        py_times.append(float(time.perf_counter_ns() - t0))
        py_sa_ref, py_sb_ref, py_out_ref = sa, sb, out_py

    drift = int(
        (py_sa_ref != fsa.value)
        or (py_sb_ref != fsb.value)
        or any(a != b for a, b in zip(py_out_ref[:1024], fus_buf[:1024], strict=True))
        or (py_out_ref[-1] != fus_buf[-1])
    )
    assert drift == 0

    # Warmup
    for _ in range(5):
        lib.fc_eval_disjoint_golden(
            1, 2, in_p, n, 1, seq_p, null_u8,
            ctypes.byref(ssa), ctypes.byref(ssb), ctypes.byref(fsa), ctypes.byref(fsb),
            ctypes.byref(fmis),
        )
        lib.fc_eval_disjoint_golden(
            1, 2, in_p, n, 2, null_u8, fus_p,
            ctypes.byref(ssa), ctypes.byref(ssb), ctypes.byref(fsa), ctypes.byref(fsb),
            ctypes.byref(fmis),
        )

    seq_times: list[float] = []
    fus_times: list[float] = []
    gc.disable()
    try:
        for rep in range(n_reps):
            if rep % 2 == 0:
                t0 = time.perf_counter_ns()
                lib.fc_eval_disjoint_golden(
                    1, 2, in_p, n, 1, seq_p, null_u8,
                    ctypes.byref(ssa), ctypes.byref(ssb), ctypes.byref(fsa), ctypes.byref(fsb),
                    ctypes.byref(fmis),
                )
                seq_times.append(float(time.perf_counter_ns() - t0))

                t0 = time.perf_counter_ns()
                lib.fc_eval_disjoint_golden(
                    1, 2, in_p, n, 2, null_u8, fus_p,
                    ctypes.byref(ssa), ctypes.byref(ssb), ctypes.byref(fsa), ctypes.byref(fsb),
                    ctypes.byref(fmis),
                )
                fus_times.append(float(time.perf_counter_ns() - t0))
            else:
                t0 = time.perf_counter_ns()
                lib.fc_eval_disjoint_golden(
                    1, 2, in_p, n, 2, null_u8, fus_p,
                    ctypes.byref(ssa), ctypes.byref(ssb), ctypes.byref(fsa), ctypes.byref(fsb),
                    ctypes.byref(fmis),
                )
                fus_times.append(float(time.perf_counter_ns() - t0))

                t0 = time.perf_counter_ns()
                lib.fc_eval_disjoint_golden(
                    1, 2, in_p, n, 1, seq_p, null_u8,
                    ctypes.byref(ssa), ctypes.byref(ssb), ctypes.byref(fsa), ctypes.byref(fsb),
                    ctypes.byref(fmis),
                )
                seq_times.append(float(time.perf_counter_ns() - t0))
    finally:
        gc.enable()

    fus_med = statistics.median(fus_times)
    seq_med = statistics.median(seq_times)
    py_med = statistics.median(py_times)
    return {
        "workload": "FC1_disjoint_traversal_fusion",
        "n_elements": n,
        "n_reps": n_reps,
        "drift_count": drift,
        "fused_median_us": round(fus_med / 1e3, 2),
        "seq_median_us": round(seq_med / 1e3, 2),
        "python_median_us": round(py_med / 1e3, 2),
        "fused_melems_per_s": round((n / (fus_med * 1e-9)) / 1e6, 2),
        "fused_vs_seq_ci": _paired_bootstrap_ratio_ci(seq_times, fus_times, n_boot, 20261),
        "fused_vs_python_speedup": round(py_med / max(1e-9, fus_med), 2),
    }


def _bench_fc2_group_fold(
    lib: ctypes.CDLL, n: int, n_reps: int, n_boot: int
) -> dict[str, Any]:
    rng = random.Random(202)
    # Legal add/retract sequence of length n (first adds, then interleaved adds/dels)
    vals = array.array("i", [0]) * n
    ops = array.array("b", [1]) * n
    active: list[int] = []
    for i in range(n):
        if active and rng.random() < 0.35:
            idx = rng.randrange(len(active))
            v = active[idx]
            active[idx] = active[-1]
            active.pop()
            vals[i] = v
            ops[i] = -1
        else:
            v = rng.randint(-10000, 10000)
            active.append(v)
            vals[i] = v
            ops[i] = 1

    v_p = ctypes.cast(vals.buffer_info()[0], _I32_P)
    o_p = ctypes.cast(ops.buffer_info()[0], _I8_P)
    s_avx, c_avx, q_avx = ctypes.c_int64(0), ctypes.c_int64(0), ctypes.c_int64(0)
    s_sca, c_sca, q_sca = ctypes.c_int64(0), ctypes.c_int64(0), ctypes.c_int64(0)

    rc_avx = lib.fc_retractable_group_fold_avx512(
        v_p, o_p, n, 0, ctypes.byref(s_avx), ctypes.byref(c_avx), ctypes.byref(q_avx)
    )
    rc_sca = lib.fc_retractable_group_fold_avx512(
        v_p, o_p, n, 1, ctypes.byref(s_sca), ctypes.byref(c_sca), ctypes.byref(q_sca)
    )
    assert rc_avx == 0 and rc_sca == 0

    py_times: list[float] = []
    ps, pc, pq = 0, 0, 0
    for _ in range(5):
        t0 = time.perf_counter_ns()
        s_acc = 0
        c_acc = 0
        q_acc = 0
        for v, sg in zip(vals, ops, strict=True):
            s_acc += sg * v
            c_acc += sg
            q_acc += sg * (v * v)
        py_times.append(float(time.perf_counter_ns() - t0))
        ps, pc, pq = s_acc, c_acc, q_acc

    avx_t = (s_avx.value, c_avx.value, q_avx.value)
    sca_t = (s_sca.value, c_sca.value, q_sca.value)
    py_t = (ps, pc, pq)
    drift = int(not (avx_t == sca_t == py_t))
    assert drift == 0

    for _ in range(5):
        lib.fc_retractable_group_fold_avx512(
            v_p, o_p, n, 0, ctypes.byref(s_avx), ctypes.byref(c_avx), ctypes.byref(q_avx)
        )
        lib.fc_retractable_group_fold_avx512(
            v_p, o_p, n, 1, ctypes.byref(s_sca), ctypes.byref(c_sca), ctypes.byref(q_sca)
        )

    avx_times: list[float] = []
    sca_times: list[float] = []
    gc.disable()
    try:
        for rep in range(n_reps):
            if rep % 2 == 0:
                t0 = time.perf_counter_ns()
                lib.fc_retractable_group_fold_avx512(
                    v_p, o_p, n, 1, ctypes.byref(s_sca), ctypes.byref(c_sca), ctypes.byref(q_sca)
                )
                sca_times.append(float(time.perf_counter_ns() - t0))

                t0 = time.perf_counter_ns()
                lib.fc_retractable_group_fold_avx512(
                    v_p, o_p, n, 0, ctypes.byref(s_avx), ctypes.byref(c_avx), ctypes.byref(q_avx)
                )
                avx_times.append(float(time.perf_counter_ns() - t0))
            else:
                t0 = time.perf_counter_ns()
                lib.fc_retractable_group_fold_avx512(
                    v_p, o_p, n, 0, ctypes.byref(s_avx), ctypes.byref(c_avx), ctypes.byref(q_avx)
                )
                avx_times.append(float(time.perf_counter_ns() - t0))

                t0 = time.perf_counter_ns()
                lib.fc_retractable_group_fold_avx512(
                    v_p, o_p, n, 1, ctypes.byref(s_sca), ctypes.byref(c_sca), ctypes.byref(q_sca)
                )
                sca_times.append(float(time.perf_counter_ns() - t0))
    finally:
        gc.enable()

    avx_med = statistics.median(avx_times)
    sca_med = statistics.median(sca_times)
    py_med = statistics.median(py_times)
    return {
        "workload": "FC2_retractable_group_fold",
        "n_elements": n,
        "n_reps": n_reps,
        "drift_count": drift,
        "avx512_median_us": round(avx_med / 1e3, 2),
        "scalar_median_us": round(sca_med / 1e3, 2),
        "python_median_us": round(py_med / 1e3, 2),
        "avx512_melems_per_s": round((n / (avx_med * 1e-9)) / 1e6, 2),
        "avx512_vs_scalar_ci": _paired_bootstrap_ratio_ci(sca_times, avx_times, n_boot, 20262),
        "avx512_vs_python_speedup": round(py_med / max(1e-9, avx_med), 2),
    }


def _bench_fc3_adt64_pack(
    lib: ctypes.CDLL, n: int, n_reps: int, n_boot: int
) -> dict[str, Any]:
    rng = random.Random(303)
    rel = array.array("H", (rng.randrange(65536) for _ in range(n)))
    col = array.array("B", (rng.randrange(256) for _ in range(n)))
    cid = array.array("I", (rng.randrange(1 << 32) for _ in range(n)))
    p_avx = array.array("Q", [0]) * n
    p_sca = array.array("Q", [0]) * n
    u_rel = array.array("H", [0]) * n
    u_col = array.array("B", [0]) * n
    u_cid = array.array("I", [0]) * n

    rel_p = ctypes.cast(rel.buffer_info()[0], _U16_P)
    col_p = ctypes.cast(col.buffer_info()[0], _U8_P)
    cid_p = ctypes.cast(cid.buffer_info()[0], _U32_P)
    pa_p = ctypes.cast(p_avx.buffer_info()[0], _U64_P)
    ps_p = ctypes.cast(p_sca.buffer_info()[0], _U64_P)
    ur_p = ctypes.cast(u_rel.buffer_info()[0], _U16_P)
    uc_p = ctypes.cast(u_col.buffer_info()[0], _U8_P)
    ui_p = ctypes.cast(u_cid.buffer_info()[0], _U32_P)
    mis_a, mis_s = ctypes.c_uint64(0), ctypes.c_uint64(0)

    rc_a = lib.fc_pack_unpack_adt64_avx512(
        rel_p, col_p, cid_p, n, 0, pa_p, ur_p, uc_p, ui_p, ctypes.byref(mis_a)
    )
    rc_s = lib.fc_pack_unpack_adt64_avx512(
        rel_p, col_p, cid_p, n, 1, ps_p, ur_p, uc_p, ui_p, ctypes.byref(mis_s)
    )
    assert rc_a == 1 and rc_s == 1 and mis_a.value == 0 and mis_s.value == 0

    py_times: list[float] = []
    py_mis = 0
    for _ in range(5):
        t0 = time.perf_counter_ns()
        mis = 0
        for r_v, c_v, i_v in zip(rel, col, cid, strict=True):
            w = (r_v << 40) | (c_v << 32) | i_v
            if ((w >> 40) & 0xFFFF) != r_v or ((w >> 32) & 0xFF) != c_v or (w & 0xFFFFFFFF) != i_v:
                mis += 1
        py_times.append(float(time.perf_counter_ns() - t0))
        py_mis = mis

    drift = int(
        (mis_a.value != 0)
        or (mis_s.value != 0)
        or (py_mis != 0)
        or (p_avx != p_sca)
    )
    assert drift == 0

    for _ in range(5):
        lib.fc_pack_unpack_adt64_avx512(
            rel_p, col_p, cid_p, n, 0, pa_p, ur_p, uc_p, ui_p, ctypes.byref(mis_a)
        )
        lib.fc_pack_unpack_adt64_avx512(
            rel_p, col_p, cid_p, n, 1, ps_p, ur_p, uc_p, ui_p, ctypes.byref(mis_s)
        )

    avx_times: list[float] = []
    sca_times: list[float] = []
    gc.disable()
    try:
        for rep in range(n_reps):
            if rep % 2 == 0:
                t0 = time.perf_counter_ns()
                lib.fc_pack_unpack_adt64_avx512(
                    rel_p, col_p, cid_p, n, 1, ps_p, ur_p, uc_p, ui_p, ctypes.byref(mis_s)
                )
                sca_times.append(float(time.perf_counter_ns() - t0))

                t0 = time.perf_counter_ns()
                lib.fc_pack_unpack_adt64_avx512(
                    rel_p, col_p, cid_p, n, 0, pa_p, ur_p, uc_p, ui_p, ctypes.byref(mis_a)
                )
                avx_times.append(float(time.perf_counter_ns() - t0))
            else:
                t0 = time.perf_counter_ns()
                lib.fc_pack_unpack_adt64_avx512(
                    rel_p, col_p, cid_p, n, 0, pa_p, ur_p, uc_p, ui_p, ctypes.byref(mis_a)
                )
                avx_times.append(float(time.perf_counter_ns() - t0))

                t0 = time.perf_counter_ns()
                lib.fc_pack_unpack_adt64_avx512(
                    rel_p, col_p, cid_p, n, 1, ps_p, ur_p, uc_p, ui_p, ctypes.byref(mis_s)
                )
                sca_times.append(float(time.perf_counter_ns() - t0))
    finally:
        gc.enable()

    avx_med = statistics.median(avx_times)
    sca_med = statistics.median(sca_times)
    py_med = statistics.median(py_times)
    return {
        "workload": "FC3_adt64_packRelColKey_pack_unpack",
        "n_elements": n,
        "n_reps": n_reps,
        "drift_count": drift,
        "avx512_median_us": round(avx_med / 1e3, 2),
        "scalar_median_us": round(sca_med / 1e3, 2),
        "python_median_us": round(py_med / 1e3, 2),
        "avx512_melems_per_s": round((n / (avx_med * 1e-9)) / 1e6, 2),
        "avx512_vs_scalar_ci": _paired_bootstrap_ratio_ci(sca_times, avx_times, n_boot, 20263),
        "avx512_vs_python_speedup": round(py_med / max(1e-9, avx_med), 2),
    }


def _bench_fc4_rw_batch(
    lib: ctypes.CDLL, n: int, n_reps: int, n_boot: int
) -> dict[str, Any]:
    rng = random.Random(404)
    states = array.array("Q", (rng.getrandbits(64) for _ in range(n)))
    st_p = ctypes.cast(states.buffer_info()[0], _U64_P)
    chk_a, vio_a = ctypes.c_uint64(0), ctypes.c_uint64(0)
    chk_s, vio_s = ctypes.c_uint64(0), ctypes.c_uint64(0)
    m_vars = 4

    rc_a = lib.fc_eval_rw_batch_avx512(
        st_p, n, m_vars, 0, 0, ctypes.byref(chk_a), ctypes.byref(vio_a)
    )
    rc_s = lib.fc_eval_rw_batch_avx512(
        st_p, n, m_vars, 0, 1, ctypes.byref(chk_s), ctypes.byref(vio_s)
    )
    assert rc_a == 1 and rc_s == 1 and vio_a.value == 0 and vio_s.value == 0
    assert chk_a.value == chk_s.value

    # Python reference over full N states (3 reps)
    vis_mask = (1 << m_vars) - 1
    py_times: list[float] = []
    py_vio = 0
    for _ in range(3):
        t0 = time.perf_counter_ns()
        v = 0
        for st in states:
            base = st & vis_mask
            for i in range(m_vars):
                bit_i = 1 << i
                for b in (0, 1):
                    after = (base & ~bit_i) | (b << i)
                    if ((after >> i) & 1) != b:
                        v += 1
                    if (after & ~bit_i) != (base & ~bit_i):
                        v += 1
        py_times.append(float(time.perf_counter_ns() - t0))
        py_vio = v

    drift = int(vio_a.value != 0 or vio_s.value != 0 or py_vio != 0)
    assert drift == 0

    for _ in range(5):
        lib.fc_eval_rw_batch_avx512(st_p, n, m_vars, 0, 0, ctypes.byref(chk_a), ctypes.byref(vio_a))
        lib.fc_eval_rw_batch_avx512(st_p, n, m_vars, 0, 1, ctypes.byref(chk_s), ctypes.byref(vio_s))

    avx_times: list[float] = []
    sca_times: list[float] = []
    gc.disable()
    try:
        for rep in range(n_reps):
            if rep % 2 == 0:
                t0 = time.perf_counter_ns()
                lib.fc_eval_rw_batch_avx512(
                    st_p, n, m_vars, 0, 1, ctypes.byref(chk_s), ctypes.byref(vio_s)
                )
                sca_times.append(float(time.perf_counter_ns() - t0))

                t0 = time.perf_counter_ns()
                lib.fc_eval_rw_batch_avx512(
                    st_p, n, m_vars, 0, 0, ctypes.byref(chk_a), ctypes.byref(vio_a)
                )
                avx_times.append(float(time.perf_counter_ns() - t0))
            else:
                t0 = time.perf_counter_ns()
                lib.fc_eval_rw_batch_avx512(
                    st_p, n, m_vars, 0, 0, ctypes.byref(chk_a), ctypes.byref(vio_a)
                )
                avx_times.append(float(time.perf_counter_ns() - t0))

                t0 = time.perf_counter_ns()
                lib.fc_eval_rw_batch_avx512(
                    st_p, n, m_vars, 0, 1, ctypes.byref(chk_s), ctypes.byref(vio_s)
                )
                sca_times.append(float(time.perf_counter_ns() - t0))
    finally:
        gc.enable()

    avx_med = statistics.median(avx_times)
    sca_med = statistics.median(sca_times)
    py_med = statistics.median(py_times)
    return {
        "workload": "FC4_rw_batch_law_checker",
        "n_elements": n,
        "m_vars": m_vars,
        "n_reps": n_reps,
        "total_law_checks_per_call": int(chk_a.value),
        "drift_count": drift,
        "avx512_median_us": round(avx_med / 1e3, 2),
        "scalar_median_us": round(sca_med / 1e3, 2),
        "python_median_us": round(py_med / 1e3, 2),
        "avx512_melems_per_s": round((n / (avx_med * 1e-9)) / 1e6, 2),
        "avx512_vs_scalar_ci": _paired_bootstrap_ratio_ci(sca_times, avx_times, n_boot, 20264),
        "avx512_vs_python_speedup": round(py_med / max(1e-9, avx_med), 2),
    }


def run_cohort_b() -> dict[str, Any]:
    """Cohort B: Read-only Channel-1 audits + AVX-512 vs. Scalar vs. Python benchmarks."""
    t0 = time.perf_counter()
    dred = audit_dred_egglog_readonly()
    mathabs = audit_mathabstract_readonly()
    lib = load_native_lib()
    n_reps = 25
    n_boot = 5000

    b1 = _bench_fc1_traversal(lib, 200_000, n_reps, n_boot)
    b2 = _bench_fc2_group_fold(lib, 200_000, n_reps, n_boot)
    b3 = _bench_fc3_adt64_pack(lib, 200_000, n_reps, n_boot)
    b4 = _bench_fc4_rw_batch(lib, 100_000, n_reps, n_boot)
    benches = [b1, b2, b3, b4]
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 2)

    all_passed = (
        bool(dred.get("all_passed", False))
        and bool(mathabs.get("all_passed", False))
        and all(b["drift_count"] == 0 for b in benches)
    )
    return {
        "all_passed": all_passed,
        "elapsed_ms": elapsed_ms,
        "native_info": native_info(),
        "channel1_dred_egglog": dred,
        "channel1_mathabstract": mathabs,
        "benchmarks": benches,
    }


def run_cohort_c() -> dict[str, Any]:
    """Cohort C: 12/12 adversarial red-team attacks (ATK-01..ATK-12) blocked fail-closed."""
    results: list[dict[str, Any]] = []

    def _check_blocked(
        atk_id: str,
        desc: str,
        expected_exc: type[BaseException],
        fn: Any,
    ) -> None:
        try:
            fn()
        except expected_exc as exc:
            results.append(
                {
                    "attack_id": atk_id,
                    "description": desc,
                    "blocked": True,
                    "exception": type(exc).__name__,
                    "message": str(exc)[:180],
                }
            )
            return
        results.append(
            {
                "attack_id": atk_id,
                "description": desc,
                "blocked": False,
                "exception": "NONE",
                "message": "ATTACK NOT BLOCKED",
            }
        )

    # ATK-01: Gibbons-Oliveira self-commuting stage fused naively (BUG1a)
    go = make_gibbons_oliveira_stage()
    _check_blocked(
        "ATK-01",
        "Gibbons-Oliveira self-commuting stage naive fusion (BUG1a)",
        FusionUnsafeError,
        lambda: certify_traversal_fusion(PipelineSpec("atk01_go", (go, go))),
    )

    # ATK-02: Pairwise-fusing 4-state idempotent triple fused jointly (BUG1b)
    _check_blocked(
        "ATK-02",
        "Pairwise-fusing 4-state idempotent triple joint fusion (BUG1b)",
        FusionUnsafeError,
        lambda: certify_traversal_fusion(make_triple4_pipeline()),
    )

    # ATK-03: (2t+1)-stage exponential 2^t counterexample evading bounded depth-7 tester
    _check_blocked(
        "ATK-03",
        "(2t+1)-stage length-2^t=8 counterexample evading depth-7 tester",
        FusionUnsafeError,
        lambda: certify_traversal_fusion(make_exponential_counterexample_pipeline(3)),
    )

    # ATK-04: Naive max-only streaming summary retracting maximum (BUG2)
    _check_blocked(
        "ATK-04",
        "Naive max-only summary retraction info loss (BUG2)",
        RetractionUnsoundError,
        lambda: certify_retractable_fold(
            RetractFoldSpec("atk04_naive_max", "naive_max", ("max",), True, False, False)
        ),
    )

    # ATK-05: Retracting absent element / count==0 underflow in relTagEntry
    _check_blocked(
        "ATK-05",
        "Absent element / relTagEntry count==0 underflow",
        RetractionUnsoundError,
        lambda: certify_retractable_fold(
            RetractFoldSpec(
                "atk05_reltag_underflow", "reltag_overflow", ("only", "count", "valid"), True, True
            ),
            sample_ops=[("add", 7), ("del", 7), ("del", 7)],
        ),
    )

    # ATK-06: Non-invertible float64 catastrophic cancellation in group fold
    _check_blocked(
        "ATK-06",
        "Float64 catastrophic cancellation in group fold",
        RetractionUnsoundError,
        lambda: certify_retractable_fold(
            RetractFoldSpec("atk06_float_sum", "float_sum", ("f64_sum",), False, False, True)
        ),
    )

    # ATK-07: Overlapping ADT bitfield masks [0..15] vs [8..23]
    _check_blocked(
        "ATK-07",
        "Overlapping ADT bitfield masks [0..15] vs [8..23]",
        LayoutCollisionError,
        lambda: certify_adt_layout(
            BitLayoutSpec(
                "atk07_overlap",
                32,
                (BitFieldSpec("a", 0, 16), BitFieldSpec("b", 8, 16)),
            )
        ),
    )

    # ATK-08: Widening dred-egglog RelID to unconstrained u32 in packRelColKey (BUG3)
    _check_blocked(
        "ATK-08",
        "Widening dred-egglog RelID to unconstrained u32 (BUG3)",
        LayoutCollisionError,
        lambda: certify_adt_layout(make_dred_pack_rel_col_layout(rel_domain_bits=32)),
    )

    # ATK-09: Chained layout rewrite breaking step-1 domain bound
    l0 = make_dred_pack_rel_col_layout(16)
    l1_trunc = BitLayoutSpec(
        "atk09_step2_trunc",
        64,
        (
            BitFieldSpec("cid", 0, 32, 32),
            BitFieldSpec("col", 32, 8, 8),
            BitFieldSpec("rel", 40, 12, 12),
        ),
    )
    _check_blocked(
        "ATK-09",
        "Chained layout rewrite truncating step-1 domain bound",
        LayoutCollisionError,
        lambda: certify_layout_chain(LayoutRewriteChain("atk09_chain", (l0, l1_trunc))),
    )

    # ATK-10: Depth-1 local-pass / depth-2 hidden-parity RW bomb (BUG4)
    _check_blocked(
        "ATK-10",
        "Depth-1 local-pass / depth-2 hidden-parity RW bomb (BUG4)",
        RWViolationError,
        lambda: certify_rw_interface(make_bug4_interface()),
    )

    # ATK-11: Fixed-length walk / sublinear worst-case RW exploration budget
    _check_blocked(
        "ATK-11",
        "Fixed-length / sublinear worst-case RW exploration budget",
        RWViolationError,
        lambda: certify_exploration_budget(
            ExplorationConfig(
                m_vars=16,
                tester_depth=2,
                mean_run_len=4.0,
                epsilon=0.1,
                num_samples=20000,
                start_regime="worst_case",
                run_distribution="fixed",
            )
        ),
    )

    # ATK-12: Z3 unknown/timeout + unknown schema key + 1-bit SHA-256 tamper
    def _run_atk12_triple() -> None:
        # 12a: Z3 rlimit=1 forced z3.unknown must fail closed with CertificateIntegrityError
        s = z3.Solver()
        s.set("rlimit", 1)
        x, y, z = z3.Ints("x y z")
        s.add(x * x * x + y * y * y == z * z * z, x > 0, y > 0, z > 0)
        try:
            _z3_require(s, z3.unsat, "atk12_rlimit_unknown")
            raise AssertionError("Expected Z3 unknown fail-closed error")
        except CertificateIntegrityError:
            pass

        # 12b: Unknown schema key smuggling must fail closed
        try:
            validate_strict_schema({"a": 1, "smuggled": 2}, {"a"}, context="atk12_schema")
            raise AssertionError("Expected unknown-key rejection")
        except CertificateIntegrityError:
            pass

        # 12c: 1-bit tampered golden_vectors.json must fail closed on SHA-256 verification
        src_golden = default_golden_path()
        raw = bytearray(src_golden.read_bytes())
        raw[10] ^= 0x01  # flip 1 bit
        with tempfile.TemporaryDirectory() as td:
            tampered = Path(td) / "golden_vectors.json"
            sidecar = Path(td) / "golden_vectors.json.sha256"
            tampered.write_bytes(bytes(raw))
            sidecar.write_text(
                Path(f"{src_golden}.sha256").read_text(encoding="utf-8"), encoding="utf-8"
            )
            load_and_verify_golden_json(tampered, sidecar)

    _check_blocked(
        "ATK-12",
        "Z3 unknown/rlimit + unknown schema key + 1-bit SHA-256 tamper",
        CertificateIntegrityError,
        _run_atk12_triple,
    )

    blocked_count = sum(1 for r in results if r["blocked"])
    return {
        "all_passed": blocked_count == 12,
        "attacks_blocked": blocked_count,
        "attacks_total": len(results),
        "attacks": results,
    }


def main() -> int:
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    os.environ["HIPPO_TELEMETRY"] = "0"
    os.environ["CONNECTOME_DISABLE_LEDGER"] = "1"
    os.environ["PYTHONUTF8"] = "1"

    cohort_a = run_cohort_a()
    cohort_b = run_cohort_b()
    cohort_c = run_cohort_c()

    report: dict[str, Any] = {
        "schema_version": "fusecert-phase1-report-v1",
        "version": "1.0.0",
        "platform": {
            "system": platform.system(),
            "machine": platform.machine(),
            "python": platform.python_version(),
            "z3": z3.get_version_string(),
            "gpu_bytes_allocated": 0,
        },
        "all_cohorts_passed": (
            cohort_a["all_passed"] and cohort_b["all_passed"] and cohort_c["all_passed"]
        ),
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
    }

    out_path = Path(__file__).resolve().parents[1] / "artifacts" / "phase1_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")

    print(
        json.dumps(
            {
                "all_cohorts_passed": report["all_cohorts_passed"],
                "cohort_a_passed": cohort_a["all_passed"],
                "cohort_b_passed": cohort_b["all_passed"],
                "cohort_c_passed": cohort_c["all_passed"],
                "attacks_blocked": f"{cohort_c['attacks_blocked']}/{cohort_c['attacks_total']}",
                "benchmarks": [
                    {
                        "workload": b["workload"],
                        "n": b["n_elements"],
                        "drift": b["drift_count"],
                        "fast_us": b.get("avx512_median_us", b.get("fused_median_us")),
                        "base_us": b.get("scalar_median_us", b.get("seq_median_us")),
                        "py_us": b["python_median_us"],
                        "ci": b.get("avx512_vs_scalar_ci", b.get("fused_vs_seq_ci")),
                        "vs_python_x": b.get(
                            "avx512_vs_python_speedup", b.get("fused_vs_python_speedup")
                        ),
                    }
                    for b in cohort_b["benchmarks"]
                ],
                "report_path": out_path.name,
            },
            indent=2,
        )
    )
    return 0 if report["all_cohorts_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
