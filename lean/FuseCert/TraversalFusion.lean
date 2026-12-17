/-
  FuseCert/TraversalFusion.lean
  Law FC1 (Stateful Traversal Fusion, arXiv:2612.02336):
  - General invariant-guarded StageSwapBisim arbitrary-length fusion theorem
  - Disjoint-state 2-stage and 3-stage unconditional fusion theorems
  - Pure/stateless left and right fusion theorems
  - Constructive refutation of Gibbons-Oliveira self-commuting stage f(s,x)=(s^^x, s) (BUG1a)
  - Constructive refutation of 4-state pairwise-fusing / jointly-broken triple (BUG1b)
  - Sharp 3-state singleton pairwise-implies-joint theorem (all f1, f2, f3 : Fin 3 → Fin 3)
  - Zero Mathlib, zero Classical.choice, zero native_decide
-/
import FuseCert.Core

namespace FuseCert

/-! ### 1. General Stage-Swap Bisimulation & Arbitrary-Length Fusion (FC1) -/

/-- Relational stage-swap bisimulation certificate guarded by state invariant `Inv`. -/
structure StageSwapBisim {S A B C : Type} (Inv : S → Prop)
    (f : Stage S A B) (g : Stage S B C) : Prop where
  pres_f : ∀ s x, Inv s → Inv (f.step s x).1
  pres_g : ∀ s y, Inv s → Inv (g.step s y).1
  swap : ∀ s x y, Inv s →
    (let r1 := f.step s x
     let r2 := g.step r1.1 y
     (r2.1, r1.2, r2.2)) =
    (let q1 := g.step s y
     let q2 := f.step q1.1 x
     (q2.1, q2.2, q1.2))

theorem stageSwap_commutes_mapM {S A B C : Type} {Inv : S → Prop}
    {f : Stage S A B} {g : Stage S B C}
    (hB : StageSwapBisim Inv f g) (s : S) (y : B) (xs : List A) (hInv : Inv s) :
    (let mf := mapM f s xs
     let gs := g.step mf.1 y
     (gs.1, mf.2, gs.2)) =
    (let q1 := g.step s y
     let mf' := mapM f q1.1 xs
     (mf'.1, mf'.2, q1.2)) := by
  induction xs generalizing s with
  | nil =>
      rfl
  | cons x xt ih =>
      simp only [mapM]
      have hInv1 : Inv (f.step s x).1 := hB.pres_f s x hInv
      have h_ih := ih (f.step s x).1 hInv1
      have h_ih_s : (g.step (mapM f (f.step s x).1 xt).1 y).1 =
          (mapM f (g.step (f.step s x).1 y).1 xt).1 :=
        congrArg Prod.fst h_ih
      have h_ih_ys : (mapM f (f.step s x).1 xt).2 =
          (mapM f (g.step (f.step s x).1 y).1 xt).2 :=
        congrArg (fun p => p.2.1) h_ih
      have h_ih_c : (g.step (mapM f (f.step s x).1 xt).1 y).2 =
          (g.step (f.step s x).1 y).2 :=
        congrArg (fun p => p.2.2) h_ih
      have h_sw := hB.swap s x y hInv
      have h_sw_s : (g.step (f.step s x).1 y).1 = (f.step (g.step s y).1 x).1 :=
        congrArg Prod.fst h_sw
      have h_sw_b : (f.step s x).2 = (f.step (g.step s y).1 x).2 :=
        congrArg (fun p => p.2.1) h_sw
      have h_sw_c : (g.step (f.step s x).1 y).2 = (g.step s y).2 :=
        congrArg (fun p => p.2.2) h_sw
      rw [h_ih_s, h_ih_ys, h_ih_c, h_sw_s, h_sw_b, h_sw_c]

/-- Main FC1 Bisimulation Fusion Theorem: any invariant-guarded stage-swap bisimulation
    guarantees exact single-pass fusion for arbitrary finite list lengths. -/
theorem bisim_traversal_fusion {S A B C : Type} {Inv : S → Prop}
    {f : Stage S A B} {g : Stage S B C}
    (hB : StageSwapBisim Inv f g) (s : S) (xs : List A) (hInv : Inv s) :
    seqRun f g s xs = fusedRun f g s xs := by
  induction xs generalizing s with
  | nil =>
      rfl
  | cons x xt ih =>
      simp only [seqRun, fusedRun, mapM, kcomp]
      have hInv1 : Inv (f.step s x).1 := hB.pres_f s x hInv
      have hInv2 : Inv (g.step (f.step s x).1 (f.step s x).2).1 :=
        hB.pres_g (f.step s x).1 (f.step s x).2 hInv1
      have h_comm := stageSwap_commutes_mapM hB (f.step s x).1 (f.step s x).2 xt hInv1
      have h_s : (g.step (mapM f (f.step s x).1 xt).1 (f.step s x).2).1 =
          (mapM f (g.step (f.step s x).1 (f.step s x).2).1 xt).1 :=
        congrArg Prod.fst h_comm
      have h_ys : (mapM f (f.step s x).1 xt).2 =
          (mapM f (g.step (f.step s x).1 (f.step s x).2).1 xt).2 :=
        congrArg (fun p => p.2.1) h_comm
      have h_c : (g.step (mapM f (f.step s x).1 xt).1 (f.step s x).2).2 =
          (g.step (f.step s x).1 (f.step s x).2).2 :=
        congrArg (fun p => p.2.2) h_comm
      rw [h_s, h_ys, h_c]
      have h_rec := ih (g.step (f.step s x).1 (f.step s x).2).1 hInv2
      simp only [seqRun, fusedRun] at h_rec
      rw [h_rec]
      rfl

/-! ### 2. Disjoint-State & Stateless Unconditional Fusion -/

/-- Lift stage `f` on `SA` into product state `SA × SB` leaving `SB` untouched. -/
def liftLeft {SA SB A B : Type} (f : Stage SA A B) : Stage (SA × SB) A B where
  step s x :=
    let r := f.step s.1 x
    ((r.1, s.2), r.2)

/-- Lift stage `g` on `SB` into product state `SA × SB` leaving `SA` untouched. -/
def liftRight {SA SB B C : Type} (g : Stage SB B C) : Stage (SA × SB) B C where
  step s y :=
    let r := g.step s.2 y
    ((s.1, r.1), r.2)

/-- Pure stateless stage applying function `h`. -/
def pureStage {S A B : Type} (h : A → B) : Stage S A B where
  step s x := (s, h x)

theorem disjoint_stageSwapBisim {SA SB A B C : Type}
    (f : Stage SA A B) (g : Stage SB B C) :
    StageSwapBisim (fun _ : SA × SB => True) (liftLeft f) (liftRight g) := by
  refine ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, ?_⟩
  intro s x y _
  rfl

/-- Disjoint-state stages fuse unconditionally for all initial states and list lengths. -/
theorem disjoint_state_fusion {SA SB A B C : Type}
    (f : Stage SA A B) (g : Stage SB B C) :
    GlobalFusionSafe (liftLeft f) (liftRight g) := by
  intro s xs
  exact bisim_traversal_fusion (disjoint_stageSwapBisim f g) s xs trivial

/-- Three-stage disjoint state lifting into `SA × (SB × SC)`. -/
def lift3A {SA SB SC A B : Type} (f : Stage SA A B) : Stage (SA × SB × SC) A B where
  step s x :=
    let r := f.step s.1 x
    ((r.1, s.2.1, s.2.2), r.2)

def lift3B {SA SB SC B C : Type} (g : Stage SB B C) : Stage (SA × SB × SC) B C where
  step s x :=
    let r := g.step s.2.1 x
    ((s.1, r.1, s.2.2), r.2)

def lift3C {SA SB SC C D : Type} (h : Stage SC C D) : Stage (SA × SB × SC) C D where
  step s x :=
    let r := h.step s.2.2 x
    ((s.1, s.2.1, r.1), r.2)

theorem disjoint_three_stage_fusion {SA SB SC A B C D : Type}
    (f : Stage SA A B) (g : Stage SB B C) (h : Stage SC C D) :
    GlobalFusionSafe3 (lift3A f) (lift3B g) (lift3C h) := by
  intro s xs
  have h12 : StageSwapBisim (fun _ : SA × SB × SC => True) (lift3A f) (lift3B g) :=
    ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => rfl⟩
  have h12_3 : StageSwapBisim (fun _ : SA × SB × SC => True)
      (kcomp (lift3A f) (lift3B g)) (lift3C h) :=
    ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => rfl⟩
  have step1 := bisim_traversal_fusion h12 s xs trivial
  have step2 := bisim_traversal_fusion h12_3 s xs trivial
  simp only [seqRun3, fusedRun3]
  simp only [seqRun, fusedRun] at step1 step2
  rw [step1]
  exact step2

theorem pure_left_fusion {S A B C : Type} (h : A → B) (g : Stage S B C) :
    GlobalFusionSafe (pureStage (S := S) h) g := by
  intro s xs
  have hB : StageSwapBisim (fun _ : S => True) (pureStage (S := S) h) g :=
    ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => rfl⟩
  exact bisim_traversal_fusion hB s xs trivial

theorem pure_right_fusion {S A B C : Type} (f : Stage S A B) (h : B → C) :
    GlobalFusionSafe f (pureStage (S := S) h) := by
  intro s xs
  have hB : StageSwapBisim (fun _ : S => True) f (pureStage (S := S) h) :=
    ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => rfl⟩
  exact bisim_traversal_fusion hB s xs trivial

/-- Counterexample soundness: any single disagreeing input refutes `FusionSafe`. -/
theorem fusion_refutation_of_witness {S A B C : Type}
    (f : Stage S A B) (g : Stage S B C) (s0 : S) (xs : List A)
    (hNe : seqRun f g s0 xs ≠ fusedRun f g s0 xs) :
    ¬ FusionSafe f g s0 := by
  intro hSafe
  exact hNe (hSafe xs)

/-! ### 3. Refutation of Gibbons-Oliveira Self-Commuting Heuristic (BUG1a) -/

/-- Gibbons-Oliveira 2-state, 2-letter stage `f(s, x) = (s ^^ x, s)`. -/
def gibbonsStage : Stage Bool Bool Bool where
  step s x := (xor s x, s)

/-- `gibbonsStage` trivially commutes with itself under Kleisli composition. -/
theorem gibbons_kleisli_self_commute :
    kcomp gibbonsStage gibbonsStage = kcomp gibbonsStage gibbonsStage := rfl

/-- BUG1a: `gibbonsStage` fails self-fusion at `s0 = true`, `xs = [true, false]`
    (`seqRun` ends in state `true`, `fusedRun` ends in state `false`). -/
theorem bug1a_gibbons_self_fusion_witness :
    seqRun gibbonsStage gibbonsStage true [true, false] ≠
    fusedRun gibbonsStage gibbonsStage true [true, false] := by
  decide

theorem bug1a_gibbons_not_fusion_safe :
    ¬ FusionSafe gibbonsStage gibbonsStage true :=
  fusion_refutation_of_witness gibbonsStage gibbonsStage true [true, false]
    bug1a_gibbons_self_fusion_witness

/-! ### 4. Singleton Idempotent Stages, 4-State Counterexample (BUG1b) & 3-State Sharp Threshold -/

/-- Idempotence of a state-transition function. -/
def IsIdem {α : Type} (f : α → α) : Prop :=
  ∀ x, f (f x) = f x

/-- Iterate a function `n` times. -/
def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterFn f n (f x)

theorem iterFn_idem {α : Type} {f : α → α} (hId : IsIdem f) (n : Nat) (x : α) :
    iterFn f (n + 1) x = f x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
      change iterFn f (k + 1) (f x) = f x
      rw [ih (f x), hId x]

/-- Build a singleton-alphabet stage (`A = B = Unit`) from a state transition `t : S → S`. -/
def singletonStage {S : Type} (t : S → S) : Stage S Unit Unit where
  step s _ := (t s, ())

theorem mapM_singletonStage {S : Type} (t : S → S) (s : S) (xs : List Unit) :
    mapM (singletonStage t) s xs = (iterFn t xs.length s, xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons u xt ih =>
      cases u
      show ((mapM (singletonStage t) (t s) xt).1, () :: (mapM (singletonStage t) (t s) xt).2) =
        (iterFn t xt.length (t s), () :: xt)
      rw [ih (t s)]

/-- For idempotent singleton stages `f, g`, idempotence of `g ∘ f` implies exact global fusion. -/
theorem singleton_idem_fusion_of_comp_idem {S : Type} {f g : S → S}
    (hf : IsIdem f) (hg : IsIdem g) (hfg : IsIdem (fun s => g (f s))) :
    GlobalFusionSafe (singletonStage f) (singletonStage g) := by
  intro s xs
  cases xs with
  | nil => rfl
  | cons u xt =>
      have hk : kcomp (singletonStage f) (singletonStage g) =
          singletonStage (fun st => g (f st)) := rfl
      simp only [seqRun, fusedRun, hk, mapM_singletonStage, List.length_cons]
      rw [iterFn_idem hf xt.length s, iterFn_idem hg xt.length (f s),
          iterFn_idem hfg xt.length s]

/-- For idempotent singleton stages `f, g, h`, idempotence of `h ∘ g ∘ f` implies 3-stage fusion. -/
theorem singleton_idem_fusion3_of_comp_idem {S : Type} {f g h : S → S}
    (hf : IsIdem f) (hg : IsIdem g) (hh : IsIdem h)
    (hfgh : IsIdem (fun s => h (g (f s)))) :
    GlobalFusionSafe3 (singletonStage f) (singletonStage g) (singletonStage h) := by
  intro s xs
  cases xs with
  | nil => rfl
  | cons u xt =>
      have hk : kcomp (kcomp (singletonStage f) (singletonStage g)) (singletonStage h) =
          singletonStage (fun st => h (g (f st))) := rfl
      simp only [seqRun3, fusedRun3, hk, mapM_singletonStage, List.length_cons]
      rw [iterFn_idem hf xt.length s, iterFn_idem hg xt.length (f s),
          iterFn_idem hh xt.length (g (f s)), iterFn_idem hfgh xt.length s]

/-- 4-state triple `[1,1,3,3] / [0,0,0,3] / [2,1,2,3]` (BUG1b). -/
def t4f1 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩

def t4f2 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩

def t4f3 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩

theorem t4_all_idempotent : IsIdem t4f1 ∧ IsIdem t4f2 ∧ IsIdem t4f3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · intro ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · intro ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem t4_pairwise_all_fuse :
    GlobalFusionSafe (singletonStage t4f1) (singletonStage t4f2) ∧
    GlobalFusionSafe (singletonStage t4f1) (singletonStage t4f3) ∧
    GlobalFusionSafe (singletonStage t4f2) (singletonStage t4f3) := by
  have ⟨h1, h2, h3⟩ := t4_all_idempotent
  refine ⟨singleton_idem_fusion_of_comp_idem h1 h2 ?_,
          singleton_idem_fusion_of_comp_idem h1 h3 ?_,
          singleton_idem_fusion_of_comp_idem h2 h3 ?_⟩
  · intro ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · intro ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · intro ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- BUG1b: The 4-state pairwise-fusing triple fails joint fusion at `s0 = 0`, `L = 2`
    (`seqRun3` yields state `2`, `fusedRun3` yields state `3`). -/
theorem bug1b_triple4_joint_fusion_refuted :
    seqRun3 (singletonStage t4f1) (singletonStage t4f2) (singletonStage t4f3)
      ⟨0, by decide⟩ [(), ()] ≠
    fusedRun3 (singletonStage t4f1) (singletonStage t4f2) (singletonStage t4f3)
      ⟨0, by decide⟩ [(), ()] := by
  decide

theorem bug1b_triple4_not_global_fusion3 :
    ¬ GlobalFusionSafe3 (singletonStage t4f1) (singletonStage t4f2) (singletonStage t4f3) := by
  intro hSafe
  exact bug1b_triple4_joint_fusion_refuted (hSafe ⟨0, by decide⟩ [(), ()])

/-! ### 5. Sharp 3-State Singleton Pairwise-Implies-Joint Theorem -/

/-- Exact enumeration of the 6 rank-2 idempotent maps on `Fin 3`. -/
inductive Rank2Idem3 where
  | fix12_0to1  -- [1, 1, 2]
  | fix12_0to2  -- [2, 1, 2]
  | fix02_1to0  -- [0, 0, 2]
  | fix02_1to2  -- [0, 2, 2]
  | fix01_2to0  -- [0, 1, 0]
  | fix01_2to1  -- [0, 1, 1]
  deriving DecidableEq

def Rank2Idem3.eval : Rank2Idem3 → Fin 3 → Fin 3
  | .fix12_0to1, ⟨0, _⟩ => ⟨1, by decide⟩
  | .fix12_0to1, ⟨1, _⟩ => ⟨1, by decide⟩
  | .fix12_0to1, ⟨2, _⟩ => ⟨2, by decide⟩
  | .fix12_0to2, ⟨0, _⟩ => ⟨2, by decide⟩
  | .fix12_0to2, ⟨1, _⟩ => ⟨1, by decide⟩
  | .fix12_0to2, ⟨2, _⟩ => ⟨2, by decide⟩
  | .fix02_1to0, ⟨0, _⟩ => ⟨0, by decide⟩
  | .fix02_1to0, ⟨1, _⟩ => ⟨0, by decide⟩
  | .fix02_1to0, ⟨2, _⟩ => ⟨2, by decide⟩
  | .fix02_1to2, ⟨0, _⟩ => ⟨0, by decide⟩
  | .fix02_1to2, ⟨1, _⟩ => ⟨2, by decide⟩
  | .fix02_1to2, ⟨2, _⟩ => ⟨2, by decide⟩
  | .fix01_2to0, ⟨0, _⟩ => ⟨0, by decide⟩
  | .fix01_2to0, ⟨1, _⟩ => ⟨1, by decide⟩
  | .fix01_2to0, ⟨2, _⟩ => ⟨0, by decide⟩
  | .fix01_2to1, ⟨0, _⟩ => ⟨0, by decide⟩
  | .fix01_2to1, ⟨1, _⟩ => ⟨1, by decide⟩
  | .fix01_2to1, ⟨2, _⟩ => ⟨1, by decide⟩

def allRank2Idem3 : List Rank2Idem3 :=
  [.fix12_0to1, .fix12_0to2, .fix02_1to0, .fix02_1to2, .fix01_2to0, .fix01_2to1]

/-- Complete classification of every idempotent map on `Fin 3` (1 identity + 3 constants + 6 rank-2). -/
inductive Idem3 where
  | id
  | const (c : Fin 3)
  | rank2 (r : Rank2Idem3)

def Idem3.eval : Idem3 → Fin 3 → Fin 3
  | .id, x => x
  | .const c, _ => c
  | .rank2 r, x => r.eval x

private theorem fin3_cases (x : Fin 3) :
    x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ ∨ x = ⟨2, by decide⟩ := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private def isIdemFin3B (f : Fin 3 → Fin 3) : Bool :=
  (f (f ⟨0, by decide⟩) == f ⟨0, by decide⟩) &&
  (f (f ⟨1, by decide⟩) == f ⟨1, by decide⟩) &&
  (f (f ⟨2, by decide⟩) == f ⟨2, by decide⟩)

private theorem isIdem_of_isIdemFin3B (f : Fin 3 → Fin 3) (hb : isIdemFin3B f = true) :
    IsIdem f := by
  intro x
  simp only [isIdemFin3B, Bool.and_eq_true, beq_iff_eq] at hb
  rcases fin3_cases x with rfl | rfl | rfl
  · exact hb.1.1
  · exact hb.1.2
  · exact hb.2

private theorem isIdemFin3B_of_isIdem (f : Fin 3 → Fin 3) (h : IsIdem f) :
    isIdemFin3B f = true := by
  simp only [isIdemFin3B, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩, h ⟨2, by decide⟩⟩

private def eval3Tuple (a b c : Fin 3) : Fin 3 → Fin 3
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

private def classify3 (a b c : Fin 3) : Idem3 :=
  match a.val, b.val, c.val with
  | 0, 0, 0 => .const ⟨0, by decide⟩
  | 1, 1, 1 => .const ⟨1, by decide⟩
  | 2, 2, 2 => .const ⟨2, by decide⟩
  | 0, 1, 2 => .id
  | 1, 1, 2 => .rank2 .fix12_0to1
  | 2, 1, 2 => .rank2 .fix12_0to2
  | 0, 0, 2 => .rank2 .fix02_1to0
  | 0, 2, 2 => .rank2 .fix02_1to2
  | 0, 1, 0 => .rank2 .fix01_2to0
  | 0, 1, 1 => .rank2 .fix01_2to1
  | _, _, _ => .id

private def allFin3 : List (Fin 3) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]

private theorem mem_allFin3 (x : Fin 3) : x ∈ allFin3 := by
  rcases fin3_cases x with rfl | rfl | rfl <;> simp [allFin3]

private def classify3Check (a b c : Fin 3) : Bool :=
  if isIdemFin3B (eval3Tuple a b c) then
    (a == (classify3 a b c).eval ⟨0, by decide⟩) &&
    (b == (classify3 a b c).eval ⟨1, by decide⟩) &&
    (c == (classify3 a b c).eval ⟨2, by decide⟩)
  else
    true

private theorem all_classify3_ok :
    allFin3.all (fun a =>
      allFin3.all (fun b =>
        allFin3.all (fun c => classify3Check a b c))) = true := by
  decide

private theorem idem3_classify (f : Fin 3 → Fin 3) (hf : IsIdem f) :
    ∃ code : Idem3, ∀ x, f x = code.eval x := by
  let a := f ⟨0, by decide⟩
  let b := f ⟨1, by decide⟩
  let c := f ⟨2, by decide⟩
  have hfeq : ∀ x, f x = eval3Tuple a b c x := by
    intro x
    rcases fin3_cases x with rfl | rfl | rfl <;> rfl
  have hIdemT : IsIdem (eval3Tuple a b c) := by
    intro x
    rw [← hfeq, ← hfeq]
    exact hf x
  have hB : isIdemFin3B (eval3Tuple a b c) = true := isIdemFin3B_of_isIdem _ hIdemT
  have h1 := List.all_eq_true.mp all_classify3_ok a (mem_allFin3 a)
  have h2 := List.all_eq_true.mp h1 b (mem_allFin3 b)
  have h3 := List.all_eq_true.mp h2 c (mem_allFin3 c)
  simp only [classify3Check, hB, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h3
  refine ⟨classify3 a b c, fun x => ?_⟩
  rw [hfeq]
  rcases fin3_cases x with rfl | rfl | rfl
  · exact h3.1.1
  · exact h3.1.2
  · exact h3.2

private def rank2TripleCheck (r1 r2 r3 : Rank2Idem3) : Bool :=
  let f1 := r1.eval
  let f2 := r2.eval
  let f3 := r3.eval
  if isIdemFin3B (fun x => f2 (f1 x)) &&
     isIdemFin3B (fun x => f3 (f1 x)) &&
     isIdemFin3B (fun x => f3 (f2 x)) then
    isIdemFin3B (fun x => f3 (f2 (f1 x)))
  else
    true

private theorem all_rank2_triples_ok :
    allRank2Idem3.all (fun r1 =>
      allRank2Idem3.all (fun r2 =>
        allRank2Idem3.all (fun r3 => rank2TripleCheck r1 r2 r3))) = true := by
  decide

private theorem mem_allRank2Idem3 (r : Rank2Idem3) : r ∈ allRank2Idem3 := by
  cases r <;> simp [allRank2Idem3]

private theorem rank2_triple_sound (r1 r2 r3 : Rank2Idem3) :
    rank2TripleCheck r1 r2 r3 = true := by
  have h1 := List.all_eq_true.mp all_rank2_triples_ok r1 (mem_allRank2Idem3 r1)
  have h2 := List.all_eq_true.mp h1 r2 (mem_allRank2Idem3 r2)
  exact List.all_eq_true.mp h2 r3 (mem_allRank2Idem3 r3)

/-- Sharp 3-state theorem (arXiv:2612.02336): any 3 idempotent functions on `Fin 3`
    whose pairwise compositions are idempotent must have idempotent triple composition. -/
theorem singleton_3state_pairwise_implies_joint
    (f1 f2 f3 : Fin 3 → Fin 3)
    (hi1 : IsIdem f1) (hi2 : IsIdem f2) (hi3 : IsIdem f3)
    (h12 : IsIdem (fun x => f2 (f1 x)))
    (h13 : IsIdem (fun x => f3 (f1 x)))
    (h23 : IsIdem (fun x => f3 (f2 x))) :
    IsIdem (fun x => f3 (f2 (f1 x))) := by
  obtain ⟨c1, hc1⟩ := idem3_classify f1 hi1
  obtain ⟨c2, hc2⟩ := idem3_classify f2 hi2
  obtain ⟨c3, hc3⟩ := idem3_classify f3 hi3
  have eq12 : ∀ x, f2 (f1 x) = c2.eval (c1.eval x) := fun x => by rw [hc1, hc2]
  have eq13 : ∀ x, f3 (f1 x) = c3.eval (c1.eval x) := fun x => by rw [hc1, hc3]
  have eq23 : ∀ x, f3 (f2 x) = c3.eval (c2.eval x) := fun x => by rw [hc2, hc3]
  have eq123 : ∀ x, f3 (f2 (f1 x)) = c3.eval (c2.eval (c1.eval x)) :=
    fun x => by rw [hc1, hc2, hc3]
  suffices hC : IsIdem (fun x => c3.eval (c2.eval (c1.eval x))) by
    intro x
    dsimp only
    rw [eq123, eq123]
    exact hC x
  have h12' : IsIdem (fun x => c2.eval (c1.eval x)) := by
    intro x; dsimp only; rw [← eq12, ← eq12]; exact h12 x
  have h13' : IsIdem (fun x => c3.eval (c1.eval x)) := by
    intro x; dsimp only; rw [← eq13, ← eq13]; exact h13 x
  have h23' : IsIdem (fun x => c3.eval (c2.eval x)) := by
    intro x; dsimp only; rw [← eq23, ← eq23]; exact h23 x
  cases c1 with
  | id => exact h23'
  | const a =>
      intro x
      simp [Idem3.eval]
  | rank2 r1 =>
      cases c2 with
      | id => exact h13'
      | const b =>
          intro x
          simp [Idem3.eval]
      | rank2 r2 =>
          cases c3 with
          | id => exact h12'
          | const d =>
              intro x
              simp [Idem3.eval]
          | rank2 r3 =>
              have hchk := rank2_triple_sound r1 r2 r3
              have b12 : isIdemFin3B (fun x => r2.eval (r1.eval x)) = true :=
                isIdemFin3B_of_isIdem _ h12'
              have b13 : isIdemFin3B (fun x => r3.eval (r1.eval x)) = true :=
                isIdemFin3B_of_isIdem _ h13'
              have b23 : isIdemFin3B (fun x => r3.eval (r2.eval x)) = true :=
                isIdemFin3B_of_isIdem _ h23'
              simp only [rank2TripleCheck, b12, b13, b23, Bool.and_self, ↓reduceIte] at hchk
              exact isIdem_of_isIdemFin3B _ hchk

/-- Full arbitrary-length 3-stage fusion corollary on 3 states (sharp vs. 4-state `BUG1b`). -/
theorem singleton_3state_pairwise_fusion_implies_joint_fusion
    (f1 f2 f3 : Fin 3 → Fin 3)
    (hi1 : IsIdem f1) (hi2 : IsIdem f2) (hi3 : IsIdem f3)
    (h12 : IsIdem (fun x => f2 (f1 x)))
    (h13 : IsIdem (fun x => f3 (f1 x)))
    (h23 : IsIdem (fun x => f3 (f2 x))) :
    GlobalFusionSafe3 (singletonStage f1) (singletonStage f2) (singletonStage f3) :=
  singleton_idem_fusion3_of_comp_idem hi1 hi2 hi3
    (singleton_3state_pairwise_implies_joint f1 f2 f3 hi1 hi2 hi3 h12 h13 h23)

end FuseCert
