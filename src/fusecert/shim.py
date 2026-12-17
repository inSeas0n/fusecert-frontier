"""Law 5A1 drop-in certification shim for FuseCert v1.0.0."""

from __future__ import annotations

from pathlib import Path
from typing import Any

from fusecert.adt_layout import certify_adt_layout_spec, certify_layout_rewrite_chain
from fusecert.fusion import certify_pipeline_fusion
from fusecert.ir import (
    BitLayoutSpec,
    ExplorationConfig,
    FuseCertReport,
    LayoutRewriteChain,
    PipelineSpec,
    RetractFoldSpec,
    RWInterfaceSpec,
)
from fusecert.retract import certify_retractable_fold_spec
from fusecert.rw_cert import certify_exploration_budget as _certify_exploration_budget
from fusecert.rw_cert import certify_rw_quotient
from fusecert.verify import verify_three_way_golden


def certify_traversal_fusion(
    pipeline: PipelineSpec, *, raise_on_fail: bool = True
) -> FuseCertReport:
    """Drop-in FC1 stateful traversal fusion certifier."""
    return certify_pipeline_fusion(pipeline, raise_on_fail=raise_on_fail)


def certify_retractable_fold(
    spec: RetractFoldSpec,
    *,
    sample_ops: list[tuple[str, int]] | None = None,
    raise_on_fail: bool = True,
) -> FuseCertReport:
    """Drop-in FC2 retractable incremental fold certifier."""
    return certify_retractable_fold_spec(spec, sample_ops=sample_ops, raise_on_fail=raise_on_fail)


def certify_adt_layout(
    layout: BitLayoutSpec, *, raise_on_fail: bool = True
) -> FuseCertReport:
    """Drop-in FC3 composable ADT bit-layout bijection certifier."""
    return certify_adt_layout_spec(layout, raise_on_fail=raise_on_fail)


def certify_layout_chain(
    chain: LayoutRewriteChain, *, raise_on_fail: bool = True
) -> FuseCertReport:
    """Drop-in FC3 transitive layout-rewrite chain certifier."""
    return certify_layout_rewrite_chain(chain, raise_on_fail=raise_on_fail)


def certify_rw_interface(
    iface: RWInterfaceSpec, *, raise_on_fail: bool = True
) -> FuseCertReport:
    """Drop-in FC4 global Read-Write record-quotient certifier."""
    return certify_rw_quotient(iface, raise_on_fail=raise_on_fail)


def certify_exploration_budget(
    cfg: ExplorationConfig, *, raise_on_fail: bool = True
) -> FuseCertReport:
    """Drop-in FC4 random-edit exploration budget certifier."""
    return _certify_exploration_budget(cfg, raise_on_fail=raise_on_fail)


def verify_golden_three_way(
    golden_path: Path | str | None = None,
    dll_path: Path | str | None = None,
) -> dict[str, Any]:
    """Drop-in 3-way Lean 4.37.0 <-> Python/Z3 <-> C++20/AVX-512 golden verifier."""
    return verify_three_way_golden(golden_path=golden_path, dll_path=dll_path)
