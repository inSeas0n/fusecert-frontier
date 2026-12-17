"""Channel-1 read-only audits (synthetic + live optional) and 12/12 adversarial red-team suite."""

from __future__ import annotations

import tempfile
from pathlib import Path

import pytest
import z3

from fusecert import (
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
    certify_adt_layout,
    certify_exploration_budget,
    certify_layout_chain,
    certify_retractable_fold,
    certify_rw_interface,
    certify_traversal_fusion,
    validate_strict_schema,
)
from fusecert.adt_layout import make_dred_pack_rel_col_layout
from fusecert.channel1_audit import (
    audit_dred_egglog_readonly,
    audit_mathabstract_readonly,
    create_synthetic_channel1_fixtures,
)
from fusecert.fusion import (
    make_exponential_counterexample_pipeline,
    make_gibbons_oliveira_stage,
    make_triple4_pipeline,
)
from fusecert.retract import _z3_require
from fusecert.rw_cert import make_bug4_interface
from fusecert.verify import default_golden_path, load_and_verify_golden_json


def test_channel1_synthetic_fixtures_readonly(tmp_path: Path) -> None:
    dred_dir, ma_dir = create_synthetic_channel1_fixtures(tmp_path)
    dred_res = audit_dred_egglog_readonly(dred_dir)
    assert dred_res["available"] is True
    assert dred_res["readonly_zero_writes_verified"] is True
    assert dred_res["packed_keys_certified"] == 6
    assert dred_res["retractable_summaries_certified"] == 3
    assert dred_res["synthetic_bug3_u32_relid_rejected"] is True
    assert dred_res["all_passed"] is True

    ma_res = audit_mathabstract_readonly(ma_dir)
    assert ma_res["available"] is True
    assert ma_res["readonly_zero_writes_verified"] is True
    assert ma_res["eclass_id_certified"] is True
    assert ma_res["dual_const_partner_exact_2cycles"] == 6
    assert ma_res["dual_const_partner_alias_canonicalizing_count"] == 1
    assert ma_res["dual_const_partner_broken_arms"] == []
    assert ma_res["klein4_r0_fc1_certified"] is True
    assert ma_res["klein4_r0_fc1_verdict"] == "CERTIFIED_STAGE_SWAP_BISIM"
    assert ma_res["all_passed"] is True


def test_channel1_live_sibling_repos_if_present() -> None:
    dred_res = audit_dred_egglog_readonly()
    if dred_res.get("available"):
        assert dred_res["readonly_zero_writes_verified"] is True
        assert dred_res["packed_keys_certified"] == 6
        assert dred_res["retractable_summaries_certified"] == 3
        assert dred_res["synthetic_bug3_u32_relid_rejected"] is True
        assert dred_res["all_passed"] is True

    ma_res = audit_mathabstract_readonly()
    if ma_res.get("available"):
        assert ma_res["readonly_zero_writes_verified"] is True
        assert ma_res["eclass_id_type"] == "u32"
        assert ma_res["dual_const_partner_broken_arms"] == []
        assert ma_res["klein4_r0_fc1_verdict"] == "CERTIFIED_STAGE_SWAP_BISIM"
        assert ma_res["all_passed"] is True


def test_atk01_gibbons_oliveira_blocked() -> None:
    go = make_gibbons_oliveira_stage()
    with pytest.raises(FusionUnsafeError):
        certify_traversal_fusion(PipelineSpec("atk01", (go, go)))


def test_atk02_triple4_blocked() -> None:
    with pytest.raises(FusionUnsafeError):
        certify_traversal_fusion(make_triple4_pipeline())


def test_atk03_exponential_2powt_blocked() -> None:
    with pytest.raises(FusionUnsafeError, match="length 8"):
        certify_traversal_fusion(make_exponential_counterexample_pipeline(3))


def test_atk04_naive_max_retraction_blocked() -> None:
    with pytest.raises(RetractionUnsoundError):
        certify_retractable_fold(
            RetractFoldSpec("atk04", "naive_max", ("max",), True, False, False)
        )


def test_atk05_reltag_count_zero_underflow_blocked() -> None:
    with pytest.raises(RetractionUnsoundError):
        certify_retractable_fold(
            RetractFoldSpec("atk05", "reltag_overflow", ("only", "count", "valid"), True, True),
            sample_ops=[("add", 1), ("del", 1), ("del", 1)],
        )


def test_atk06_float64_cancellation_blocked() -> None:
    with pytest.raises(RetractionUnsoundError):
        certify_retractable_fold(
            RetractFoldSpec("atk06", "float_sum", ("f64_sum",), False, False, True)
        )


def test_atk07_overlapping_bitfields_blocked() -> None:
    with pytest.raises(LayoutCollisionError):
        certify_adt_layout(
            BitLayoutSpec("atk07", 32, (BitFieldSpec("a", 0, 16), BitFieldSpec("b", 8, 16)))
        )


def test_atk08_u32_relid_collision_blocked() -> None:
    with pytest.raises(LayoutCollisionError):
        certify_adt_layout(make_dred_pack_rel_col_layout(32))


def test_atk09_chained_rewrite_truncation_blocked() -> None:
    l0 = make_dred_pack_rel_col_layout(16)
    l1 = BitLayoutSpec(
        "atk09_trunc",
        64,
        (
            BitFieldSpec("cid", 0, 32, 32),
            BitFieldSpec("col", 32, 8, 8),
            BitFieldSpec("rel", 40, 12, 12),
        ),
    )
    with pytest.raises(LayoutCollisionError):
        certify_layout_chain(LayoutRewriteChain("atk09", (l0, l1)))


def test_atk10_depth2_rw_bomb_blocked() -> None:
    with pytest.raises(RWViolationError):
        certify_rw_interface(make_bug4_interface())


def test_atk11_fixed_and_sublinear_exploration_blocked() -> None:
    with pytest.raises(RWViolationError):
        certify_exploration_budget(
            ExplorationConfig(16, 2, 16.0, 0.1, 20000, "worst_case", "fixed")
        )
    with pytest.raises(RWViolationError):
        certify_exploration_budget(
            ExplorationConfig(16, 2, 4.0, 0.1, 20000, "worst_case", "geometric")
        )


def test_atk12_z3_unknown_schema_key_and_sha256_tamper_blocked() -> None:
    # 12a: Z3 unknown fail-closed
    s = z3.Solver()
    s.set("rlimit", 1)
    x, y, z = z3.Ints("x y z")
    s.add(x * x * x + y * y * y == z * z * z, x > 0, y > 0, z > 0)
    with pytest.raises(CertificateIntegrityError):
        _z3_require(s, z3.unsat, "atk12_rlimit")

    # 12b: Unknown schema key smuggling fail-closed
    with pytest.raises(CertificateIntegrityError):
        validate_strict_schema({"ok": 1, "evil": 2}, {"ok"}, context="atk12")

    # 12c: 1-bit SHA-256 tamper fail-closed
    src_golden = default_golden_path()
    raw = bytearray(src_golden.read_bytes())
    raw[12] ^= 0x01
    with tempfile.TemporaryDirectory() as td:
        tampered = Path(td) / "golden_vectors.json"
        sidecar = Path(td) / "golden_vectors.json.sha256"
        tampered.write_bytes(bytes(raw))
        sidecar.write_text(
            Path(f"{src_golden}.sha256").read_text(encoding="utf-8"), encoding="utf-8"
        )
        with pytest.raises(CertificateIntegrityError):
            load_and_verify_golden_json(tampered, sidecar)
