"""Unit tests for FC1-FC4 core laws, BUG1a-BUG4 witnesses, Lean emitter, and CLI."""

from __future__ import annotations

import pytest

from fusecert import (
    BitFieldSpec,
    BitLayoutSpec,
    ExplorationConfig,
    FusionUnsafeError,
    LayoutCollisionError,
    LayoutRewriteChain,
    PipelineSpec,
    RetractFoldSpec,
    RetractionUnsoundError,
    RWViolationError,
    StageSpec,
    certify_adt_layout,
    certify_exploration_budget,
    certify_layout_chain,
    certify_retractable_fold,
    certify_rw_interface,
    certify_traversal_fusion,
)
from fusecert.adt_layout import (
    decode_layout_py,
    encode_layout_py,
    make_dred_pack_rel_col_layout,
)
from fusecert.cli import main as cli_main
from fusecert.fusion import (
    make_exponential_counterexample_pipeline,
    make_gibbons_oliveira_stage,
    make_triple4_pipeline,
    sweep_gibbons_oliveira_256,
    verify_3state_sharp_z3,
    verify_exponential_family_witness,
)
from fusecert.lean_emitter import (
    emit_adt_layout_lean,
    emit_disjoint_fusion_lean,
    emit_group_fold_lean,
)
from fusecert.retract import (
    eval_group_fold_trace,
    eval_multiset_max_trace,
    eval_reltag_trace,
    run_flink_retraction_suite,
)
from fusecert.rw_cert import (
    make_bug4_interface,
    make_sound_hidden_record_interface,
    required_geometric_samples,
)


def _make_klein4_disjoint_pipeline() -> PipelineSpec:
    ns1 = tuple(tuple(s ^ x for x in (0, 1)) for s in range(4))
    ns2 = tuple(tuple(s ^ (x << 1) for x in (0, 1)) for s in range(4))
    os_id = tuple((0, 1) for _ in range(4))
    return PipelineSpec(
        "klein4_disjoint",
        (StageSpec("dual", 4, 2, ns1, os_id), StageSpec("op", 4, 2, ns2, os_id)),
    )


def test_fc1_disjoint_bisim_certified() -> None:
    rep = certify_traversal_fusion(_make_klein4_disjoint_pipeline())
    assert rep.certified is True
    assert rep.verdict == "CERTIFIED_STAGE_SWAP_BISIM"


def test_fc1_bug1a_gibbons_oliveira_rejected() -> None:
    st = make_gibbons_oliveira_stage()
    pipe = PipelineSpec("go_self", (st, st))
    with pytest.raises(FusionUnsafeError):
        certify_traversal_fusion(pipe)
    rep = certify_traversal_fusion(pipe, raise_on_fail=False)
    assert not rep.certified
    assert rep.details["counterexample"]["length"] == 2


def test_fc1_bug1b_triple4_pairwise_passes_joint_rejected() -> None:
    t4 = make_triple4_pipeline()
    f1, f2, f3 = t4.stages
    # Every pair fuses cleanly
    assert certify_traversal_fusion(PipelineSpec("p12", (f1, f2))).certified
    assert certify_traversal_fusion(PipelineSpec("p13", (f1, f3))).certified
    assert certify_traversal_fusion(PipelineSpec("p23", (f2, f3))).certified
    # Joint triple fails at length 2
    with pytest.raises(FusionUnsafeError):
        certify_traversal_fusion(t4)


def test_fc1_3state_sharp_threshold_z3() -> None:
    assert verify_3state_sharp_z3() is True


@pytest.mark.parametrize("t", [1, 2, 3, 4, 5, 6])
def test_fc1_exponential_2powt_family(t: int) -> None:
    res = verify_exponential_family_witness(t)
    assert res["expected_shortest_len"] == (1 << t)
    assert res["verified_shorter_matches"] is True
    assert res["verified_witness_diverges"] is True
    if t <= 3:
        assert res["bfs_confirmed_shortest_len"] == (1 << t)


def test_fc1_gibbons_oliveira_256_exact_count() -> None:
    sw = sweep_gibbons_oliveira_256()
    assert sw["total"] == 256
    assert sw["failing"] == 156
    assert sw["passing"] == 100
    assert sw["max_shortest_counterexample_len"] <= 7
    assert sw["gibbons_stage_code_in_failing"] is True


def test_fc2_group_reltag_multiset_and_flink_suite() -> None:
    trace = [("add", 10), ("add", -3), ("add", 7), ("del", -3), ("add", 4), ("del", 10)]
    assert eval_group_fold_trace(trace) == (11, 2, 65)
    assert eval_reltag_trace([("add", 5), ("add", 9), ("del", 5), ("del", 9)]) == (0, False)
    assert eval_multiset_max_trace([("add", 0), ("add", 2), ("del", 2)]) == 0
    assert eval_multiset_max_trace([("add", 1), ("add", 2), ("del", 2)]) == 1

    suite = run_flink_retraction_suite()
    assert suite["sound_certified"] == 12
    assert suite["broken_rejected"] == 2
    assert suite["all_expected_matched"] is True


def test_fc2_negative_controls_fail_closed() -> None:
    with pytest.raises(RetractionUnsoundError):
        certify_retractable_fold(
            RetractFoldSpec("naive_max", "naive_max", ("max",), True, False, False)
        )
    with pytest.raises(RetractionUnsoundError):
        certify_retractable_fold(
            RetractFoldSpec("f64_sum", "float_sum", ("sum",), False, False, True)
        )
    with pytest.raises(RetractionUnsoundError):
        certify_retractable_fold(
            RetractFoldSpec("unguarded", "group_sum", ("sum",), True, False, True, False)
        )
    with pytest.raises(RetractionUnsoundError):
        eval_group_fold_trace([("add", 5), ("del", 9)])


def test_fc3_adt_layout_and_rewrite_chains() -> None:
    l0 = make_dred_pack_rel_col_layout(16)
    rep = certify_adt_layout(l0)
    assert rep.certified is True
    word = encode_layout_py(l0, [0xDEADBEEF, 0xAB, 0x1234])
    assert word == 0x001234ABDEADBEEF
    assert decode_layout_py(l0, word) == [0xDEADBEEF, 0xAB, 0x1234]

    # Valid permutation chain
    l1 = BitLayoutSpec(
        "permuted",
        64,
        (
            BitFieldSpec("cid", 24, 32, 32),
            BitFieldSpec("col", 16, 8, 8),
            BitFieldSpec("rel", 0, 16, 16),
        ),
    )
    assert certify_layout_chain(LayoutRewriteChain("perm_chain", (l0, l1))).certified is True

    # BUG3 u32 RelID overflow rejected
    with pytest.raises(LayoutCollisionError):
        certify_adt_layout(make_dred_pack_rel_col_layout(32))

    # Truncating chain rejected
    l_bad = BitLayoutSpec(
        "trunc",
        64,
        (
            BitFieldSpec("cid", 0, 32, 32),
            BitFieldSpec("col", 32, 8, 8),
            BitFieldSpec("rel", 40, 12, 12),
        ),
    )
    with pytest.raises(LayoutCollisionError):
        certify_layout_chain(LayoutRewriteChain("trunc_chain", (l0, l_bad)))


def test_fc4_rw_quotient_and_exploration_budget() -> None:
    sound_rep = certify_rw_interface(make_sound_hidden_record_interface(3, 2))
    assert sound_rep.certified is True
    assert sound_rep.details["reachable_states"] == 32

    with pytest.raises(RWViolationError):
        certify_rw_interface(make_bug4_interface())

    min_s = required_geometric_samples(8, 0.1)
    assert certify_exploration_budget(
        ExplorationConfig(8, 1, 8.0, 0.1, min_s, "worst_case", "geometric")
    ).certified

    with pytest.raises(RWViolationError):
        certify_exploration_budget(
            ExplorationConfig(8, 1, 8.0, 0.1, min_s, "worst_case", "fixed")
        )
    with pytest.raises(RWViolationError):
        certify_exploration_budget(
            ExplorationConfig(8, 1, 2.0, 0.1, min_s, "worst_case", "geometric")
        )
    with pytest.raises(RWViolationError):
        certify_exploration_budget(
            ExplorationConfig(8, 1, 8.0, 0.1, min_s - 1, "worst_case", "geometric")
        )


def test_lean_emitter_pure_init_hygiene() -> None:
    banned = ("sorry", "admit", "native_decide", "bv_decide", "grind", "Mathlib")
    src_adt = emit_adt_layout_lean(make_dred_pack_rel_col_layout(16))
    src_fus = emit_disjoint_fusion_lean(_make_klein4_disjoint_pipeline())
    src_grp = emit_group_fold_lean("demo_grp", [("add", 10), ("add", -3), ("del", -3)])
    for src in (src_adt, src_fus, src_grp):
        assert "import FuseCert" in src
        for tok in banned:
            assert tok not in src


def test_cli_subcommands_pass_and_fail_closed() -> None:
    assert cli_main(["info"]) == 0
    assert cli_main(["verify-golden"]) == 0
    assert cli_main(["certify-fusion", "--demo", "disjoint"]) == 0
    assert cli_main(["certify-fusion", "--demo", "gibbons"]) == 2
    assert cli_main(["certify-fusion", "--demo", "triple4"]) == 2
    assert cli_main(["certify-retract", "--demo", "group"]) == 0
    assert cli_main(["certify-retract", "--demo", "naive_max"]) == 2
    assert cli_main(["certify-retract", "--demo", "float_sum"]) == 2
    assert cli_main(["certify-layout", "--demo", "relcol16"]) == 0
    assert cli_main(["certify-layout", "--demo", "relcol32_bug3"]) == 2
    assert cli_main(["certify-layout", "--demo", "chain_ok"]) == 0
    assert cli_main(["certify-layout", "--demo", "chain_trunc"]) == 2
    assert cli_main(["certify-rw", "--demo", "sound"]) == 0
    assert cli_main(["certify-rw", "--demo", "bug4"]) == 2
    assert cli_main(["certify-rw", "--demo", "budget_ok"]) == 0
    assert cli_main(["certify-rw", "--demo", "budget_fixed"]) == 2
    assert make_exponential_counterexample_pipeline(2).stages[0].num_states == 2
