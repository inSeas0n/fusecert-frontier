/-
  FuseCert/RetractableFold.lean
  Law FC2 (Retractable Incremental Folds, arXiv:2611.35493):
  - Constructive bag/multiset semantics with exact single-element deletion
  - Local-to-global relational invariant soundness theorem (init', add', del', out')
  - Exact Abelian group-extended (sum, count, sum_sq) retraction soundness & cancellation
  - Counted relTagEntry (0 / 1 / >1 overflow) retraction soundness mirroring dred-egglog
  - Constructive refutation of naive max-only retraction ({0, 2} vs {1, 2}, BUG2)
  - Zero Mathlib, zero Classical.choice
-/
import FuseCert.Core

namespace FuseCert

/-! ### 1. Constructive Multiset Operations & Legal Stream Traces -/

/-- Remove one occurrence of `x` from list `xs` (exact multiset retraction). -/
def listRemoveOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: listRemoveOne x ys

/-- Streaming edit event: insertion or retraction. -/
inductive StreamOp (α : Type) where
  | add (x : α)
  | del (x : α)
  deriving DecidableEq, Repr

/-- Exact bag semantics of a stream trace. -/
def evalBag {α : Type} [DecidableEq α] : List α → List (StreamOp α) → List α
  | bag, [] => bag
  | bag, .add x :: ops => evalBag (x :: bag) ops
  | bag, .del x :: ops => evalBag (listRemoveOne x bag) ops

/-- Incremental fold execution over a stream trace. -/
def evalFold {α St β : Type} (F : RetractableFold α St β) : St → List (StreamOp α) → St
  | σ, [] => σ
  | σ, .add x :: ops => evalFold F (F.add σ x) ops
  | σ, .del x :: ops => evalFold F (F.del σ x) ops

/-- Trace legality: every retraction targets an element currently present in the bag. -/
def LegalTrace {α : Type} [DecidableEq α] : List α → List (StreamOp α) → Prop
  | _, [] => True
  | bag, .add x :: ops => LegalTrace (x :: bag) ops
  | bag, .del x :: ops => x ∈ bag ∧ LegalTrace (listRemoveOne x bag) ops

/-- Local relational invariant proof obligations (`Rewind` / Law FC2). -/
structure RetractSoundness {α St β : Type} [DecidableEq α]
    (spec : List α → β) (F : RetractableFold α St β) (R : List α → St → Prop) : Prop where
  inv_init : R [] F.init
  inv_add : ∀ B σ x, R B σ → R (x :: B) (F.add σ x)
  inv_del : ∀ B σ x, x ∈ B → R B σ → R (listRemoveOne x B) (F.del σ x)
  inv_out : ∀ B σ, R B σ → F.out σ = spec B

/-- Main FC2 Preservation Theorem: local relational invariants hold across arbitrary
    legal add/retract stream histories. -/
theorem retract_local_preserves_inv {α St β : Type} [DecidableEq α]
    {spec : List α → β} {F : RetractableFold α St β} {R : List α → St → Prop}
    (hS : RetractSoundness spec F R) :
    ∀ (ops : List (StreamOp α)) (B : List α) (σ : St),
      R B σ → LegalTrace B ops → R (evalBag B ops) (evalFold F σ ops) := by
  intro ops
  induction ops with
  | nil =>
      intro B σ hR _
      exact hR
  | cons op rest ih =>
      intro B σ hR hLeg
      cases op with
      | add x =>
          exact ih (x :: B) (F.add σ x) (hS.inv_add B σ x hR) hLeg
      | del x =>
          exact ih (listRemoveOne x B) (F.del σ x) (hS.inv_del B σ x hLeg.1 hR) hLeg.2

/-- Main FC2 Global Equivalence Theorem: incremental output equals full recomputation
    after any legal stream of insertions and retractions. -/
theorem retract_local_implies_global {α St β : Type} [DecidableEq α]
    {spec : List α → β} {F : RetractableFold α St β} {R : List α → St → Prop}
    (hS : RetractSoundness spec F R) (ops : List (StreamOp α)) (hLeg : LegalTrace [] ops) :
    F.out (evalFold F F.init ops) = spec (evalBag [] ops) := by
  have hR := retract_local_preserves_inv hS ops [] F.init hS.inv_init hLeg
  exact hS.inv_out (evalBag [] ops) (evalFold F F.init ops) hR

/-! ### 2. Exact Group-Extended `(sum, count, sum_sq)` Retractable Fold -/

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

structure GroupState where
  sum : Int
  count : Nat
  sumSq : Int
  deriving DecidableEq, Repr

def groupSpec (B : List Int) : GroupState :=
  { sum := listSum B, count := B.length, sumSq := listSumSq B }

def groupFold : RetractableFold Int GroupState GroupState where
  init := { sum := 0, count := 0, sumSq := 0 }
  add σ x := { sum := σ.sum + x, count := σ.count + 1, sumSq := σ.sumSq + x * x }
  del σ x := { sum := σ.sum - x, count := σ.count - 1, sumSq := σ.sumSq - x * x }
  out σ := σ

theorem listRemoveOne_length {α : Type} [DecidableEq α] (x : α) (B : List α) (hMem : x ∈ B) :
    (listRemoveOne x B).length + 1 = B.length := by
  induction B with
  | nil => cases hMem
  | cons y ys ih =>
      simp only [listRemoveOne]
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ↓reduceIte, List.length_cons]
        have hMem' : x ∈ ys := by
          cases hMem with
          | head => exact False.elim (hyx rfl)
          | tail _ hm => exact hm
        have h := ih hMem'
        omega

theorem listRemoveOne_sum (x : Int) (B : List Int) (hMem : x ∈ B) :
    listSum (listRemoveOne x B) = listSum B - x := by
  induction B with
  | nil => cases hMem
  | cons y ys ih =>
      simp only [listRemoveOne]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, listSum]
        omega
      · simp only [hyx, ↓reduceIte, listSum]
        have hMem' : x ∈ ys := by
          cases hMem with
          | head => exact False.elim (hyx rfl)
          | tail _ hm => exact hm
        rw [ih hMem']
        omega

theorem listRemoveOne_sumSq (x : Int) (B : List Int) (hMem : x ∈ B) :
    listSumSq (listRemoveOne x B) = listSumSq B - x * x := by
  induction B with
  | nil => cases hMem
  | cons y ys ih =>
      simp only [listRemoveOne]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, listSumSq]
        omega
      · simp only [hyx, ↓reduceIte, listSumSq]
        have hMem' : x ∈ ys := by
          cases hMem with
          | head => exact False.elim (hyx rfl)
          | tail _ hm => exact hm
        rw [ih hMem']
        omega

/-- Exact element-level group cancellation: `del (add σ x) x = σ`. -/
theorem groupFold_add_del_cancel (σ : GroupState) (x : Int) :
    groupFold.del (groupFold.add σ x) x = σ := by
  cases σ with
  | mk s c sq =>
      simp only [groupFold]
      congr 1 <;> omega

/-- Exact local soundness proof for `(sum, count, sum_sq)`. -/
theorem groupFold_retract_sound :
    RetractSoundness groupSpec groupFold (fun B σ => σ = groupSpec B) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro B σ x hEq
    subst hEq
    simp only [groupFold, groupSpec, listSum, listSumSq, List.length_cons]
    congr 1 <;> omega
  · intro B σ x hMem hEq
    subst hEq
    have hLen := listRemoveOne_length x B hMem
    have hSum := listRemoveOne_sum x B hMem
    have hSq := listRemoveOne_sumSq x B hMem
    simp only [groupFold, groupSpec]
    congr 1
    · exact hSum.symm
    · omega
    · exact hSq.symm
  · intro B σ hEq
    exact hEq

theorem groupFold_global_equivalence (ops : List (StreamOp Int)) (hLeg : LegalTrace [] ops) :
    groupFold.out (evalFold groupFold groupFold.init ops) = groupSpec (evalBag [] ops) :=
  retract_local_implies_global groupFold_retract_sound ops hLeg

/-! ### 3. Counted-Multiset `relTagEntry` (`0 / 1 / >1` Overflow, `dred-egglog`) -/

/-- Exact abstract model of `dred-egglog`'s inline-single + overflow summary
    (`relTagEntry`, `attrValSet`, `baseLatSet`). -/
structure RelTagSummary where
  only : Nat
  count : Nat
  valid : Bool
  overflow : List Nat
  deriving DecidableEq, Repr

def relTagFromBag (B : List Nat) : RelTagSummary :=
  match B with
  | [] => { only := 0, count := 0, valid := false, overflow := [] }
  | [x] => { only := x, count := 1, valid := true, overflow := [] }
  | xs => { only := 0, count := xs.length, valid := true, overflow := xs }

def relTagAdd (σ : RelTagSummary) (x : Nat) : RelTagSummary :=
  if σ.count = 0 then
    { only := x, count := 1, valid := true, overflow := [] }
  else if σ.count = 1 then
    { only := 0, count := 2, valid := true, overflow := [x, σ.only] }
  else
    { only := 0, count := σ.count + 1, valid := true, overflow := x :: σ.overflow }

def relTagDel (σ : RelTagSummary) (x : Nat) : RelTagSummary :=
  if σ.count ≤ 1 then
    { only := 0, count := 0, valid := false, overflow := [] }
  else
    let rem := listRemoveOne x σ.overflow
    match rem with
    | [] => { only := 0, count := 0, valid := false, overflow := [] }
    | [y] => { only := y, count := 1, valid := true, overflow := [] }
    | ys => { only := 0, count := ys.length, valid := true, overflow := ys }

def relTagFold : RetractableFold Nat RelTagSummary (Nat × Bool) where
  init := { only := 0, count := 0, valid := false, overflow := [] }
  add := relTagAdd
  del := relTagDel
  out σ := (σ.count, σ.valid)

def relTagSpec (B : List Nat) : Nat × Bool :=
  (B.length, B.length > 0)

theorem relTag_add_preserves (B : List Nat) (x : Nat) :
    relTagAdd (relTagFromBag B) x = relTagFromBag (x :: B) := by
  cases B with
  | nil =>
      rfl
  | cons a rest =>
      cases rest with
      | nil =>
          rfl
      | cons b rest2 =>
          simp [relTagFromBag, relTagAdd]

theorem relTag_del_preserves (B : List Nat) (x : Nat) (hMem : x ∈ B) :
    relTagDel (relTagFromBag B) x = relTagFromBag (listRemoveOne x B) := by
  cases B with
  | nil =>
      cases hMem
  | cons a rest =>
      cases rest with
      | nil =>
          have hax : a = x := by
            cases hMem with
            | head => rfl
            | tail _ h => cases h
          subst hax
          simp [relTagFromBag, relTagDel, listRemoveOne]
      | cons b rest2 =>
          simp only [relTagFromBag, relTagDel, List.length_cons]
          have hGt : ¬ (rest2.length + 1 + 1 ≤ 1) := by omega
          simp only [hGt, ↓reduceIte]

theorem relTag_retract_sound :
    RetractSoundness relTagSpec relTagFold (fun B σ => σ = relTagFromBag B) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro B σ x hEq
    subst hEq
    exact relTag_add_preserves B x
  · intro B σ x hMem hEq
    subst hEq
    exact relTag_del_preserves B x hMem
  · intro B σ hEq
    subst hEq
    cases B with
    | nil => rfl
    | cons a rest =>
        cases rest with
        | nil => rfl
        | cons b rest2 =>
            simp [relTagFold, relTagFromBag, relTagSpec]

theorem relTag_global_equivalence (ops : List (StreamOp Nat)) (hLeg : LegalTrace [] ops) :
    relTagFold.out (evalFold relTagFold relTagFold.init ops) = relTagSpec (evalBag [] ops) :=
  retract_local_implies_global relTag_retract_sound ops hLeg

/-! ### 4. Constructive Refutation of Naive `max`-Only Retraction (BUG2) -/

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem bug2_max_same_before_retract :
    listMax [0, 2] = listMax [1, 2] := rfl

theorem bug2_max_diff_after_retract :
    listMax (listRemoveOne 2 [0, 2]) ≠ listMax (listRemoveOne 2 [1, 2]) := by
  decide

/-- BUG2: No pure deletion function `del : Nat → Nat → Nat` operating solely on the
    running `max` summary can faithfully retract elements (`{0, 2}` vs `{1, 2}`). -/
theorem bug2_no_max_only_retractor :
    ¬ ∃ del : Nat → Nat → Nat,
      ∀ (B : List Nat) (x : Nat), x ∈ B → del (listMax B) x = listMax (listRemoveOne x B) := by
  intro ⟨del, hDel⟩
  have h1 : del (listMax [0, 2]) 2 = listMax (listRemoveOne 2 [0, 2]) :=
    hDel [0, 2] 2 (List.Mem.tail _ (List.Mem.head _))
  have h2 : del (listMax [1, 2]) 2 = listMax (listRemoveOne 2 [1, 2]) :=
    hDel [1, 2] 2 (List.Mem.tail _ (List.Mem.head _))
  rw [bug2_max_same_before_retract] at h1
  have hEq : listMax (listRemoveOne 2 [0, 2]) = listMax (listRemoveOne 2 [1, 2]) :=
    h1.symm.trans h2
  exact bug2_max_diff_after_retract hEq

end FuseCert
