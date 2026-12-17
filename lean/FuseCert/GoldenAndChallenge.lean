/-
  FuseCert/GoldenAndChallenge.lean
  Unified FuseCertCertificate fail-closed soundness + executable golden-vector functions
  for 3-way semantic-fidelity parity (Lean 4.37.0 ↔ Python/Z3 ↔ C++20/AVX-512, arXiv:2610.08144).
  Zero Mathlib, zero Classical.choice.
-/
import FuseCert.Core
import FuseCert.TraversalFusion
import FuseCert.RetractableFold
import FuseCert.ADTLayout
import FuseCert.ReadWriteCert

namespace FuseCert

/-! ### 1. Unified Executable Certificate Checker & Fail-Closed Soundness -/

/-- Decidable bit-layout disjointness + width-bound checker. -/
def checkFieldDisjointB (f1 f2 : BitField) : Bool :=
  decide (f1.offset + f1.width ≤ f2.offset ∨ f2.offset + f2.width ≤ f1.offset)

def checkPairwiseDisjointB : List BitField → Bool
  | [] => true
  | f :: fs => fs.all (fun g => checkFieldDisjointB f g) && checkPairwiseDisjointB fs

def checkLayoutValidB (L : BitLayout) : Bool :=
  L.fields.all (fun f => decide (f.offset + f.width ≤ L.wordBits)) &&
  checkPairwiseDisjointB L.fields

theorem checkPairwiseDisjointB_sound (fs : List BitField)
    (h : checkPairwiseDisjointB fs = true) : fs.Pairwise FieldDisjoint := by
  induction fs with
  | nil => exact List.Pairwise.nil
  | cons f rest ih =>
      simp only [checkPairwiseDisjointB, Bool.and_eq_true] at h
      refine List.Pairwise.cons ?_ (ih h.2)
      intro g hg
      have hall := List.all_eq_true.mp h.1 g hg
      simp only [checkFieldDisjointB, decide_eq_true_eq] at hall
      exact hall

theorem checkLayoutValidB_sound (L : BitLayout) (h : checkLayoutValidB L = true) :
    LayoutValid L := by
  simp only [checkLayoutValidB, Bool.and_eq_true] at h
  refine ⟨?_, checkPairwiseDisjointB_sound L.fields h.2⟩
  intro f hf
  have hall := List.all_eq_true.mp h.1 f hf
  simp only [decide_eq_true_eq] at hall
  exact hall

/-- Unified 4-law certificate predicate checked fail-closed before approving a pipeline. -/
structure FuseCertBundle where
  layout : BitLayout
  layoutChecked : Bool
  rwDepth : Nat
  rwVars : Nat
  rwRunLen : Nat
  deriving DecidableEq, Repr

/-- Fail-closed exploration gate: either `2 * depth ≥ m` or positive linear run `runLen + 2 * depth ≥ m`. -/
def checkExplorationGateB (d m l : Nat) : Bool :=
  decide (m ≤ 2 * d + l)

/-- Unified bundle approval check: fails closed if any sub-check fails. -/
def checkBundleB (b : FuseCertBundle) : Bool :=
  b.layoutChecked &&
  checkLayoutValidB b.layout &&
  checkExplorationGateB b.rwDepth b.rwVars b.rwRunLen

theorem fusecert_bundle_sound (b : FuseCertBundle) (hOk : checkBundleB b = true) :
    LayoutValid b.layout ∧ b.rwVars ≤ 2 * b.rwDepth + b.rwRunLen := by
  simp only [checkBundleB, checkExplorationGateB, Bool.and_eq_true, decide_eq_true_eq] at hOk
  exact ⟨checkLayoutValidB_sound b.layout hOk.1.2, hOk.2⟩

theorem fusecert_bundle_fail_closed_layout (b : FuseCertBundle)
    (hBad : checkLayoutValidB b.layout = false) :
    checkBundleB b = false := by
  simp [checkBundleB, hBad]

theorem fusecert_bundle_fail_closed_exploration (b : FuseCertBundle)
    (hBad : 2 * b.rwDepth + b.rwRunLen < b.rwVars) :
    checkBundleB b = false := by
  have hF : checkExplorationGateB b.rwDepth b.rwVars b.rwRunLen = false := by
    simp only [checkExplorationGateB, decide_eq_false_iff_not]
    omega
  simp [checkBundleB, hF]

/-! ### 2. Executable Golden-Vector Reference Evaluators (3-Way Parity Anchor) -/

/-- Exact executable disjoint-state 2-stage traversal for 3-way golden parity:
    Stage 1 updates `sa := (sa + x) % 16`, emits `(x + sa) % 16`;
    Stage 2 updates `sb := (sb ^^^ y) % 16`, emits `(y + sb) % 16`. -/
def goldenDisjointStageA : Stage Nat Nat Nat where
  step sa x := ((sa + x) % 16, (x + sa) % 16)

def goldenDisjointStageB : Stage Nat Nat Nat where
  step sb y := ((sb ^^^ y) % 16, (y + sb) % 16)

theorem golden_disjoint_fusion_exact (sa sb : Nat) (xs : List Nat) :
    seqRun (liftLeft goldenDisjointStageA) (liftRight goldenDisjointStageB) (sa, sb) xs =
    fusedRun (liftLeft goldenDisjointStageA) (liftRight goldenDisjointStageB) (sa, sb) xs :=
  disjoint_state_fusion goldenDisjointStageA goldenDisjointStageB (sa, sb) xs

/-- Exact golden Gibbons-Oliveira sequential and fused results on `[true, false]` from `true`. -/
theorem golden_gibbons_exact_outputs :
    seqRun gibbonsStage gibbonsStage true [true, false] = (true, [false, true]) ∧
    fusedRun gibbonsStage gibbonsStage true [true, false] = (false, [false, true]) := by
  decide

/-- Exact golden 4-state triple sequential and fused results on `[(), ()]` from `0`. -/
theorem golden_triple4_exact_outputs :
    (seqRun3 (singletonStage t4f1) (singletonStage t4f2) (singletonStage t4f3)
      ⟨0, by decide⟩ [(), ()]).1 = ⟨2, by decide⟩ ∧
    (fusedRun3 (singletonStage t4f1) (singletonStage t4f2) (singletonStage t4f3)
      ⟨0, by decide⟩ [(), ()]).1 = ⟨3, by decide⟩ := by
  decide

/-- Exact golden retractable group fold on a concrete add/retract trace. -/
def goldenGroupTrace : List (StreamOp Int) :=
  [.add 10, .add (-3), .add 7, .del (-3), .add 4, .del 10]

theorem golden_group_trace_legal : LegalTrace [] goldenGroupTrace := by
  simp [goldenGroupTrace, LegalTrace, listRemoveOne]

theorem golden_group_trace_exact :
    groupFold.out (evalFold groupFold groupFold.init goldenGroupTrace) =
    { sum := 11, count := 2, sumSq := 65 } := by
  decide

/-- Exact golden `dred-egglog` `packRelColKey` round-trip vector (`0x001234ABDEADBEEF`). -/
theorem golden_dred_packRelColKey_exact :
    dredPackRelColKey 4660 171 3735928559 = 5124462360772335 ∧
    dredUnpackRelColKey 5124462360772335 = (4660, 171, 3735928559) := by
  decide

end FuseCert
