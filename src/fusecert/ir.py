"""FuseIR data structures, fail-closed exceptions, and strict schema validation."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any


class FuseCertError(Exception):
    """Base fail-closed exception for FuseCert v1.0.0."""


class FusionUnsafeError(FuseCertError):
    """Raised when a stateful traversal pipeline fails FC1 fusion certification."""


class RetractionUnsoundError(FuseCertError):
    """Raised when a streaming fold violates FC2 local relational retraction invariants."""


class LayoutCollisionError(FuseCertError):
    """Raised when an ADT bit-layout or rewrite chain violates FC3 disjoint bijection."""


class RWViolationError(FuseCertError):
    """Raised when an RW interface or exploration budget violates FC4 soundness."""


class CertificateIntegrityError(FuseCertError):
    """Raised on Z3 unknown/timeout, unknown schema keys, or tampered SHA-256 digests."""


def validate_strict_schema(
    obj: dict[str, Any],
    allowed_keys: set[str],
    required_keys: set[str] | None = None,
    context: str = "payload",
) -> None:
    """Reject unknown schema keys (allowing `_meta` and `toolSummary`) and missing required keys."""
    if not isinstance(obj, dict):
        raise CertificateIntegrityError(f"{context}: expected dict, got {type(obj).__name__}")
    permitted = allowed_keys | {"_meta", "toolSummary"}
    unknown = set(obj.keys()) - permitted
    if unknown:
        raise CertificateIntegrityError(
            f"{context}: unknown schema key(s) rejected fail-closed: {sorted(unknown)}"
        )
    if required_keys:
        missing = required_keys - set(obj.keys())
        if missing:
            raise CertificateIntegrityError(
                f"{context}: missing required key(s): {sorted(missing)}"
            )


@dataclass(frozen=True)
class StageSpec:
    """Finite-state traversal stage f: S x A -> S x B."""

    name: str
    num_states: int
    alpha_size: int
    next_state: tuple[tuple[int, ...], ...]  # [s][x] -> s'
    out_sym: tuple[tuple[int, ...], ...]  # [s][x] -> b

    def validate(self) -> None:
        if self.num_states <= 0 or self.alpha_size <= 0:
            raise FusionUnsafeError(f"{self.name}: invalid dimensions")
        if len(self.next_state) != self.num_states or len(self.out_sym) != self.num_states:
            raise FusionUnsafeError(f"{self.name}: state table row count mismatch")
        for s in range(self.num_states):
            if (
                len(self.next_state[s]) != self.alpha_size
                or len(self.out_sym[s]) != self.alpha_size
            ):
                raise FusionUnsafeError(f"{self.name}: alphabet column count mismatch at s={s}")
            for x in range(self.alpha_size):
                ns = self.next_state[s][x]
                osym = self.out_sym[s][x]
                if not (0 <= ns < self.num_states):
                    raise FusionUnsafeError(f"{self.name}: next_state {ns} out of bounds")
                if not (0 <= osym < self.alpha_size):
                    raise FusionUnsafeError(f"{self.name}: out_sym {osym} out of bounds")

    def step(self, s: int, x: int) -> tuple[int, int]:
        return self.next_state[s][x], self.out_sym[s][x]


@dataclass(frozen=True)
class PipelineSpec:
    """Multi-stage stateful traversal pipeline (f_1, ..., f_r)."""

    name: str
    stages: tuple[StageSpec, ...]
    init_states: tuple[int, ...] | None = None

    def validate(self) -> None:
        if len(self.stages) < 2:
            raise FusionUnsafeError(f"{self.name}: pipeline requires >= 2 stages")
        m = self.stages[0].num_states
        a = self.stages[0].alpha_size
        for st in self.stages:
            st.validate()
            if st.num_states != m or st.alpha_size != a:
                raise FusionUnsafeError(
                    f"{self.name}: stage {st.name} mismatched state/alphabet dimensions"
                )
        if self.init_states is not None:
            for s0 in self.init_states:
                if not (0 <= s0 < m):
                    raise FusionUnsafeError(f"{self.name}: invalid init state {s0}")


@dataclass(frozen=True)
class BitFieldSpec:
    """Single bitfield inside an unsigned machine word."""

    name: str
    offset: int
    width: int
    domain_bits: int | None = None  # logical value width (defaults to width)

    @property
    def effective_domain_bits(self) -> int:
        return self.width if self.domain_bits is None else self.domain_bits


@dataclass(frozen=True)
class BitLayoutSpec:
    """Composable ADT bit-layout descriptor."""

    name: str
    word_bits: int
    fields: tuple[BitFieldSpec, ...]


@dataclass(frozen=True)
class LayoutRewriteChain:
    """Sequence of ADT layouts L_0 -> L_1 -> ... -> L_t to verify compositionally."""

    name: str
    layouts: tuple[BitLayoutSpec, ...]


@dataclass(frozen=True)
class RetractFoldSpec:
    """Specification for an incremental streaming fold under deletions."""

    name: str
    kind: str  # group_sum_count_sq, reltag_overflow, multiset_max, naive_max, float_sum, ...
    summary_fields: tuple[str, ...]
    exact_arithmetic: bool = True
    tracks_multiplicity: bool = False
    is_abelian_group: bool = False
    guards_underflow: bool = True
    window_policy: str = "arbitrary"  # arbitrary | fifo | lifo


@dataclass(frozen=True)
class RWInterfaceSpec:
    """Finite-state Read-Write interface over m binary variables."""

    name: str
    m_vars: int
    num_states: int
    init_state: int
    read_fn: Any  # Callable[[int, int], int]
    write_fn: Any  # Callable[[int, int, int], int]


@dataclass(frozen=True)
class ExplorationConfig:
    """Black-box random-edit exploration parameters (arXiv:2611.11899)."""

    m_vars: int
    tester_depth: int
    mean_run_len: float
    epsilon: float
    num_samples: int
    start_regime: str = "worst_case"  # single_start | worst_case
    run_distribution: str = "geometric"  # geometric | fixed


@dataclass(frozen=True)
class FuseCertReport:
    """Certified decision receipt returned by every FuseCert checker."""

    law: str
    target: str
    certified: bool
    verdict: str
    details: dict[str, Any] = field(default_factory=dict)
