/-
  FuseCert/Core.lean
  Pure-Init Lean 4.37.0 foundation for FuseCert v1.0.0:
  - Stateful traversal stages, mapM, Kleisli composition (kcomp), sequential vs fused execution
  - Retractable incremental fold specification types
  - Composable ADT bitfield & bit-layout types
  - Read-Write stateful interface types
  - Constructive non-vacuity inhabitation witnesses (0 Mathlib, 0 Classical.choice)
-/

namespace FuseCert

/-- A deterministic finite-state traversal stage `S × A → S × B`. -/
structure Stage (S A B : Type) where
  step : S → A → S × B

/-- Left-to-right stateful list traversal (`mapM`). -/
def mapM {S A B : Type} (f : Stage S A B) : S → List A → S × List B
  | s, [] => (s, [])
  | s, x :: xs =>
      let r1 := f.step s x
      let r2 := mapM f r1.1 xs
      (r2.1, r1.2 :: r2.2)

/-- Single-element Kleisli composition (`f >=> g`). -/
def kcomp {S A B C : Type} (f : Stage S A B) (g : Stage S B C) : Stage S A C where
  step s x :=
    let r1 := f.step s x
    g.step r1.1 r1.2

/-- Identity stateful stage. -/
def idStage (S A : Type) : Stage S A A where
  step s x := (s, x)

/-- Two-stage sequential execution: `mapM f` followed by `mapM g`. -/
def seqRun {S A B C : Type} (f : Stage S A B) (g : Stage S B C) (s : S) (xs : List A) :
    S × List C :=
  let r1 := mapM f s xs
  mapM g r1.1 r1.2

/-- Two-stage fused single-pass execution: `mapM (f >=> g)`. -/
def fusedRun {S A B C : Type} (f : Stage S A B) (g : Stage S B C) (s : S) (xs : List A) :
    S × List C :=
  mapM (kcomp f g) s xs

/-- Three-stage sequential execution. -/
def seqRun3 {S A B C D : Type}
    (f : Stage S A B) (g : Stage S B C) (h : Stage S C D) (s : S) (xs : List A) :
    S × List D :=
  let r1 := mapM f s xs
  let r2 := mapM g r1.1 r1.2
  mapM h r2.1 r2.2

/-- Three-stage fused single-pass execution. -/
def fusedRun3 {S A B C D : Type}
    (f : Stage S A B) (g : Stage S B C) (h : Stage S C D) (s : S) (xs : List A) :
    S × List D :=
  mapM (kcomp (kcomp f g) h) s xs

/-- Fusion safety from a specific initial state `s0`. -/
def FusionSafe {S A B C : Type} (f : Stage S A B) (g : Stage S B C) (s0 : S) : Prop :=
  ∀ xs : List A, seqRun f g s0 xs = fusedRun f g s0 xs

/-- Global fusion safety across all initial states. -/
def GlobalFusionSafe {S A B C : Type} (f : Stage S A B) (g : Stage S B C) : Prop :=
  ∀ (s : S) (xs : List A), seqRun f g s xs = fusedRun f g s xs

/-- Three-stage global fusion safety. -/
def GlobalFusionSafe3 {S A B C D : Type}
    (f : Stage S A B) (g : Stage S B C) (h : Stage S C D) : Prop :=
  ∀ (s : S) (xs : List A), seqRun3 f g h s xs = fusedRun3 f g h s xs

/-- Retractable incremental streaming fold over elements of type `α`. -/
structure RetractableFold (α St β : Type) where
  init : St
  add : St → α → St
  del : St → α → St
  out : St → β

/-- A single bitfield inside an unsigned machine word. -/
structure BitField where
  offset : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- Composable ADT bit-layout inside a `wordBits`-bit machine word. -/
structure BitLayout where
  wordBits : Nat
  fields : List BitField
  deriving DecidableEq, Repr

/-- Stateful Read-Write interface over `m` binary variables. -/
structure RWInterface (S : Type) (m : Nat) where
  init : S
  read : S → Fin m → Bool
  write : S → Fin m → Bool → S

/-! ### Core Lemmas -/

theorem mapM_nil {S A B : Type} (f : Stage S A B) (s : S) :
    mapM f s [] = (s, []) := rfl

theorem mapM_cons {S A B : Type} (f : Stage S A B) (s : S) (x : A) (xs : List A) :
    mapM f s (x :: xs) =
      let r1 := f.step s x
      let r2 := mapM f r1.1 xs
      (r2.1, r1.2 :: r2.2) := rfl

theorem mapM_append {S A B : Type} (f : Stage S A B) (s : S) (xs ys : List A) :
    mapM f s (xs ++ ys) =
      let r1 := mapM f s xs
      let r2 := mapM f r1.1 ys
      (r2.1, r1.2 ++ r2.2) := by
  induction xs generalizing s with
  | nil =>
      simp [mapM]
  | cons x xt ih =>
      simp [mapM, ih]

theorem mapM_length {S A B : Type} (f : Stage S A B) (s : S) (xs : List A) :
    (mapM f s xs).2.length = xs.length := by
  induction xs generalizing s with
  | nil =>
      rfl
  | cons x xt ih =>
      simp [mapM, ih]

theorem kcomp_assoc {S A B C D : Type}
    (f : Stage S A B) (g : Stage S B C) (h : Stage S C D) :
    kcomp (kcomp f g) h = kcomp f (kcomp g h) := by
  cases f
  cases g
  cases h
  rfl

theorem idStage_kcomp_left {S A B : Type} (f : Stage S A B) :
    kcomp (idStage S A) f = f := by
  cases f
  rfl

theorem idStage_kcomp_right {S A B : Type} (f : Stage S A B) :
    kcomp f (idStage S B) = f := by
  cases f
  rfl

theorem mapM_idStage {S A : Type} (s : S) (xs : List A) :
    mapM (idStage S A) s xs = (s, xs) := by
  induction xs with
  | nil => rfl
  | cons x xt ih =>
      show ((mapM (idStage S A) s xt).1, x :: (mapM (idStage S A) s xt).2) = (s, x :: xt)
      rw [ih]

theorem seqRun_length {S A B C : Type} (f : Stage S A B) (g : Stage S B C)
    (s : S) (xs : List A) :
    (seqRun f g s xs).2.length = xs.length := by
  simp [seqRun, mapM_length]

theorem fusedRun_length {S A B C : Type} (f : Stage S A B) (g : Stage S B C)
    (s : S) (xs : List A) :
    (fusedRun f g s xs).2.length = xs.length := by
  simp [fusedRun, mapM_length]

/-- Constructive non-vacuity inhabitation witness across all 4 FuseIR domains. -/
theorem core_inhabitation_witness :
    ∃ (f : Stage Bool Bool Bool)
      (rf : RetractableFold Int Int Int)
      (lay : BitLayout)
      (rw : RWInterface Bool 1),
      GlobalFusionSafe f (idStage Bool Bool) ∧
      rf.del (rf.add rf.init 7) 7 = rf.init ∧
      lay.wordBits = 64 ∧
      rw.read (rw.write rw.init ⟨0, by decide⟩ true) ⟨0, by decide⟩ = true := by
  refine ⟨idStage Bool Bool,
          { init := 0, add := (· + ·), del := (· - ·), out := id },
          { wordBits := 64, fields := [{ offset := 0, width := 32 }] },
          { init := false, read := fun s _ => s, write := fun _ _ b => b },
          ?_, ?_, rfl, rfl⟩
  · intro s xs
    simp [seqRun, fusedRun, idStage_kcomp_left, mapM_idStage]
  · decide

end FuseCert
