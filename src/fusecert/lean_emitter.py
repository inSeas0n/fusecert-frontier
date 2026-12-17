"""Per-pipeline Pure-Init Lean 4.37.0 certificate emitter (0 Mathlib, 0 sorry, 0 native_decide)."""

from __future__ import annotations

import re

from fusecert.adt_layout import certify_adt_layout_spec
from fusecert.fusion import check_stage_swap_bisim
from fusecert.ir import (
    BitLayoutSpec,
    FusionUnsafeError,
    PipelineSpec,
)
from fusecert.retract import eval_group_fold_trace


def _sanitize_ident(name: str) -> str:
    clean = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not clean or clean[0].isdigit():
        clean = "cert_" + clean
    return clean


def emit_adt_layout_lean(layout: BitLayoutSpec) -> str:
    """Emit a self-contained Pure-Init Lean 4.37.0 certificate for a certified BitLayoutSpec."""
    certify_adt_layout_spec(layout, raise_on_fail=True)
    ident = _sanitize_ident(layout.name)
    field_terms = [
        f'{{ name := "{f.name}", offset := {f.offset}, width := {f.width} }}'
        for f in layout.fields
    ]
    fields_list = "[" + ", ".join(field_terms) + "]"
    lines = [
        "import FuseCert",
        "",
        f"namespace FuseCert.Emitted.{ident}",
        "",
        "def layout : FuseCert.BitLayout :=",
        f"  {{ wordBits := {layout.word_bits}, fields := {fields_list} }}",
        "",
        "theorem layout_valid : layout.valid = true := by",
        "  decide",
        "",
        "theorem layout_roundtrip (vals : List Nat)",
        "    (hLen : vals.length = layout.fields.length)",
        "    (hBounds : ∀ i (hi : i < layout.fields.length),",
        "      vals[i]'(by omega) < 2 ^ layout.fields[i].width) :",
        "    layout.decode (layout.encode vals) = vals :=",
        "  FuseCert.adt_layout_roundtrip layout layout_valid vals hLen hBounds",
        "",
        f"end FuseCert.Emitted.{ident}",
        "",
    ]
    return "\n".join(lines)


def emit_disjoint_fusion_lean(pipeline: PipelineSpec) -> str:
    """Emit a Pure-Init Lean 4.37.0 certificate for a 2-stage StageSwapBisim pipeline."""
    pipeline.validate()
    if len(pipeline.stages) != 2 or not check_stage_swap_bisim(
        pipeline.stages[0], pipeline.stages[1]
    ):
        raise FusionUnsafeError(
            f"Cannot emit StageSwapBisim Lean certificate for '{pipeline.name}': "
            "requires 2-stage global StageSwapBisim pipeline"
        )
    ident = _sanitize_ident(pipeline.name)
    m = pipeline.stages[0].num_states
    a = pipeline.stages[0].alpha_size

    def _emit_stage(label: str, idx: int) -> list[str]:
        st = pipeline.stages[idx]
        arms: list[str] = []
        for s in range(m):
            for x in range(a):
                ns, osym = st.step(s, x)
                arms.append(f"    | ⟨{s}, _⟩, ⟨{x}, _⟩ => (⟨{ns}, by decide⟩, ⟨{osym}, by decide⟩)")
        return [
            f"def {label} : FuseCert.Stage (Fin {m}) (Fin {a}) (Fin {a}) where",
            "  step s x := match s, x with",
            *arms,
            "",
        ]

    lines = [
        "import FuseCert",
        "",
        f"namespace FuseCert.Emitted.{ident}",
        "",
        *_emit_stage("stage1", 0),
        *_emit_stage("stage2", 1),
        "private def swapCheck : Bool :=",
        f"  (List.finRange {m}).all fun s =>",
        f"    (List.finRange {a}).all fun x =>",
        f"      (List.finRange {a}).all fun y =>",
        "        let (s1, b) := stage1.step s x",
        "        let (s2, c) := stage2.step s1 y",
        "        let (q1, c2) := stage2.step s y",
        "        let (q2, b2) := stage1.step q1 x",
        "        decide (s2 = q2 ∧ b = b2 ∧ c = c2)",
        "",
        "private theorem swapCheck_true : swapCheck = true := by decide",
        "",
        "theorem stage_swap_bisim : FuseCert.StageSwapBisim stage1 stage2 := by",
        "  intro s x y",
        "  have hAll := swapCheck_true",
        "  unfold swapCheck at hAll",
        "  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hAll",
        "  exact of_decide_eq_true (hAll s x y)",
        "",
        f"theorem fusion_sound (s : Fin {m}) (xs : List (Fin {a})) :",
        "    FuseCert.evalSeq stage1 stage2 s xs =",
        "    FuseCert.mapM (FuseCert.kcomp stage1 stage2) s xs :=",
        "  FuseCert.bisim_traversal_fusion stage1 stage2 stage_swap_bisim s xs",
        "",
        f"end FuseCert.Emitted.{ident}",
        "",
    ]
    return "\n".join(lines)


def emit_group_fold_lean(spec_name: str, sample_ops: list[tuple[str, int]]) -> str:
    """Emit a Pure-Init Lean 4.37.0 certificate for a legal integer group-fold trace."""
    total_sum, total_count, total_sum_sq = eval_group_fold_trace(sample_ops)
    ident = _sanitize_ident(spec_name)
    op_terms = [
        f"FuseCert.StreamOp.add ({v} : Int)" if k == "add" else f"FuseCert.StreamOp.del ({v} : Int)"
        for k, v in sample_ops
    ]
    ops_lit = "[" + ", ".join(op_terms) + "]"
    lines = [
        "import FuseCert",
        "",
        f"namespace FuseCert.Emitted.{ident}",
        "",
        f"def trace : List (FuseCert.StreamOp Int) := {ops_lit}",
        "",
        "theorem trace_eval_exact :",
        "    FuseCert.evalInc FuseCert.groupFoldSpec trace =",
        f"      {{ sum := {total_sum}, count := {total_count}, sumSq := {total_sum_sq} }} := by",
        "  decide",
        "",
        "theorem trace_retract_equiv (hLegal : FuseCert.LegalTrace [] trace) :",
        "    FuseCert.groupFoldSpec.out (FuseCert.evalInc FuseCert.groupFoldSpec trace) =",
        "      FuseCert.groupFoldSpec.batch (FuseCert.applyTrace [] trace) :=",
        "  FuseCert.groupFold_global_equivalence trace hLegal",
        "",
        f"end FuseCert.Emitted.{ident}",
        "",
    ]
    return "\n".join(lines)
