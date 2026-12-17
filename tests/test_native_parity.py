"""3-way golden parity and randomized differential fuzzing (AVX-512 vs Scalar vs Python)."""

from __future__ import annotations

import hashlib
import random

from fusecert import verify_golden_three_way
from fusecert.fusion import (
    eval_pipeline_fused,
    eval_pipeline_seq,
    make_gibbons_oliveira_stage,
)
from fusecert.ir import PipelineSpec
from fusecert.native_bridge import (
    native_eval_disjoint_golden,
    native_eval_rw_batch,
    native_eval_traversal_fused_vs_seq,
    native_info,
    native_pack_unpack_adt64,
    native_pack_unpack_adt64_generic,
    native_retractable_group_fold,
    native_sha256_hex,
)


def test_three_way_golden_parity() -> None:
    res = verify_golden_three_way()
    assert res["three_way_parity"] is True
    assert res["mismatches"] == 0
    assert res["checks_passed"] >= 20
    info = native_info()
    assert info["available"] is True
    assert info["abi_version"] == "1.0.0"


def test_differential_disjoint_traversal_fuzz() -> None:
    rng = random.Random(1001)
    for _ in range(50):
        sa0 = rng.randrange(16)
        sb0 = rng.randrange(16)
        n = rng.randint(0, 257)
        xs = [rng.randrange(16) for _ in range(n)]
        nat = native_eval_disjoint_golden(sa0, sb0, xs, mode=0)
        assert nat["parity"] is True

        # Python reference
        sa, sb = sa0, sb0
        out_py: list[int] = []
        for x in xs:
            y = (x + sa) & 15
            sa = (sa + x) & 15
            out_py.append((y + sb) & 15)
            sb = (sb ^ y) & 15
        assert nat["seq_sa"] == nat["fused_sa"] == sa
        assert nat["seq_sb"] == nat["fused_sb"] == sb
        assert nat["seq_out"] == nat["fused_out"] == out_py


def test_differential_general_traversal_fuzz() -> None:
    rng = random.Random(1002)
    go = make_gibbons_oliveira_stage()
    pipe = PipelineSpec("go_fuzz", (go, go))
    for _ in range(50):
        s0 = rng.randrange(2)
        n = rng.randint(0, 64)
        xs = [rng.randrange(2) for _ in range(n)]
        py_ss, py_so = eval_pipeline_seq(pipe, s0, xs)
        py_fs, py_fo = eval_pipeline_fused(pipe, s0, xs)
        nat = native_eval_traversal_fused_vs_seq(pipe, s0, xs, mode=0)
        assert nat["seq_state"] == py_ss
        assert nat["fused_state"] == py_fs
        assert nat["seq_out"] == py_so
        assert nat["fused_out"] == py_fo
        assert nat["parity"] == ((py_ss, py_so) == (py_fs, py_fo))


def test_differential_group_fold_avx512_vs_scalar_vs_python() -> None:
    rng = random.Random(1003)
    for _ in range(50):
        # Cover non-multiples of 8 (tail handling) and large batches
        n = rng.choice([0, 1, 7, 8, 9, 15, 16, 17, 63, 64, 65, 259, 1025])
        vals = [rng.randint(-50_000, 50_000) for _ in range(n)]
        ops = [rng.choice((-1, 1)) for _ in range(n)]
        py_s = sum(v * o for v, o in zip(vals, ops, strict=True))
        py_c = sum(ops)
        py_q = sum(o * v * v for v, o in zip(vals, ops, strict=True))

        avx = native_retractable_group_fold(vals, ops, force_scalar=False)
        sca = native_retractable_group_fold(vals, ops, force_scalar=True)
        assert avx == sca == (py_s, py_c, py_q)


def test_differential_adt64_pack_unpack_avx512_vs_scalar_vs_python() -> None:
    rng = random.Random(1004)
    for _ in range(50):
        n = rng.choice([0, 1, 7, 8, 9, 15, 16, 33, 129, 513])
        rel = [rng.randrange(65536) for _ in range(n)]
        col = [rng.randrange(256) for _ in range(n)]
        cid = [rng.randrange(1 << 32) for _ in range(n)]
        expected = [(r << 40) | (c << 32) | i for r, c, i in zip(rel, col, cid, strict=True)]

        avx = native_pack_unpack_adt64(rel, col, cid, force_scalar=False, return_buffers=True)
        sca = native_pack_unpack_adt64(rel, col, cid, force_scalar=True, return_buffers=True)
        assert avx["bijection_ok"] and sca["bijection_ok"]
        assert avx["mismatches"] == 0 and sca["mismatches"] == 0
        assert avx["packed"] == sca["packed"] == expected
        assert avx["unpacked_rel"] == sca["unpacked_rel"] == rel
        assert avx["unpacked_col"] == sca["unpacked_col"] == col
        assert avx["unpacked_cid"] == sca["unpacked_cid"] == cid


def test_differential_adt64_generic_avx512_vs_scalar() -> None:
    rng = random.Random(1005)
    offsets = [0, 12, 20, 44]
    widths = [12, 8, 24, 16]
    for n in (0, 1, 7, 8, 17, 131):
        cols = [[rng.randrange(1 << w) for _ in range(n)] for w in widths]
        expected = []
        for idx in range(n):
            w_val = 0
            for off, col in zip(offsets, cols, strict=True):
                w_val |= col[idx] << off
            expected.append(w_val)
        avx = native_pack_unpack_adt64_generic(offsets, widths, cols, force_scalar=False)
        sca = native_pack_unpack_adt64_generic(offsets, widths, cols, force_scalar=True)
        assert avx["bijection_ok"] and sca["bijection_ok"]
        assert avx["packed"] == sca["packed"] == expected


def test_differential_rw_batch_avx512_vs_scalar() -> None:
    rng = random.Random(1006)
    for m_vars in (2, 4, 8):
        for n in (0, 1, 7, 8, 19, 129):
            states = [rng.getrandbits(64) for _ in range(n)]
            s_avx = native_eval_rw_batch(states, m_vars, False, False)
            s_sca = native_eval_rw_batch(states, m_vars, False, True)
            assert s_avx == s_sca
            assert s_avx["passed"] is True
            assert s_avx["violations"] == 0

            b_avx = native_eval_rw_batch(states, m_vars, True, False)
            b_sca = native_eval_rw_batch(states, m_vars, True, True)
            assert b_avx == b_sca
            if n > 0:
                assert b_avx["violations"] > 0


def test_differential_sha256_canonical() -> None:
    rng = random.Random(1007)
    samples = [
        b"",
        b"abc",
        b"fusecert-v1.0.0",
        b"a" * 55,
        b"a" * 56,
        b"a" * 63,
        b"a" * 64,
        b"a" * 128,
        bytes(rng.randrange(256) for _ in range(1000)),
    ]
    for data in samples:
        assert native_sha256_hex(data) == hashlib.sha256(data).hexdigest()
