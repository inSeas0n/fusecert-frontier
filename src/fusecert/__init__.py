"""FuseCert v1.0.0: Proof-carrying stateful fusion, retraction, ADT layout & RW certifier."""

from fusecert.ir import (
    BitFieldSpec,
    BitLayoutSpec,
    CertificateIntegrityError,
    ExplorationConfig,
    FuseCertError,
    FuseCertReport,
    FusionUnsafeError,
    LayoutCollisionError,
    LayoutRewriteChain,
    PipelineSpec,
    RetractFoldSpec,
    RetractionUnsoundError,
    RWInterfaceSpec,
    RWViolationError,
    StageSpec,
    validate_strict_schema,
)
from fusecert.shim import (
    certify_adt_layout,
    certify_exploration_budget,
    certify_layout_chain,
    certify_retractable_fold,
    certify_rw_interface,
    certify_traversal_fusion,
    verify_golden_three_way,
)

__version__ = "1.0.0"

__all__ = [
    "__version__",
    "BitFieldSpec",
    "BitLayoutSpec",
    "CertificateIntegrityError",
    "ExplorationConfig",
    "FuseCertError",
    "FuseCertReport",
    "FusionUnsafeError",
    "LayoutCollisionError",
    "LayoutRewriteChain",
    "PipelineSpec",
    "RWInterfaceSpec",
    "RWViolationError",
    "RetractFoldSpec",
    "RetractionUnsoundError",
    "StageSpec",
    "certify_adt_layout",
    "certify_exploration_budget",
    "certify_layout_chain",
    "certify_retractable_fold",
    "certify_rw_interface",
    "certify_traversal_fusion",
    "validate_strict_schema",
    "verify_golden_three_way",
]
