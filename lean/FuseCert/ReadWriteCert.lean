/-
  FuseCert/ReadWriteCert.lean
  Law FC4 (Global Read-Write Record Quotient & Exploration Floor, arXiv:2611.11899):
  - Global record-quotient bisimulation with arbitrary hidden-state perturbation
  - Soundness of Global RAW, Non-Interference, Visible Idempotence, Distinct-Write Commutativity,
    Last-Write-Wins Overwrite, and arbitrary write-trace equivalence
  - Exploration-floor arithmetic inequalities (m/2 depth wall, linear worst-case run length,
    O(m^2 log m / eps) monotonicity)
  - Constructive depth-1 local-pass / depth-2 failure witness read0 = b0 ^^ (b0 && b1) (BUG4)
  - Zero Mathlib, zero Classical.choice
-/
import FuseCert.Core

namespace FuseCert

/-! ### 1. Global Record-Quotient Bisimulation with Hidden State (FC4) -/

/-- Update coordinate `i` of a visible Boolean record to `b`. -/
def updateRecord {m : Nat} (r : Fin m → Bool) (i : Fin m) (b : Bool) : Fin m → Bool :=
  fun j => if j = i then b else r j

/-- Global record-quotient witness `q : S → (Fin m → Bool) × H` permitting arbitrary
    hidden-state evolution `hf` while preserving visible record behavior. -/
structure RecordQuotient {S H : Type} {m : Nat}
    (I : RWInterface S m)
    (q : S → (Fin m → Bool) × H)
    (hf : Fin m → Bool → (Fin m → Bool) → H → H) : Prop where
  read_eq : ∀ s i, I.read s i = (q s).1 i
  write_eq : ∀ s i b,
    q (I.write s i b) = (updateRecord (q s).1 i b, hf i b (q s).1 (q s).2)

/-- Law FC4-RAW: Global Read-After-Write across all states and variables. -/
theorem rw_quotient_raw {S H : Type} {m : Nat}
    {I : RWInterface S m} {q : S → (Fin m → Bool) × H} {hf}
    (hQ : RecordQuotient I q hf) (s : S) (i : Fin m) (b : Bool) :
    I.read (I.write s i b) i = b := by
  rw [hQ.read_eq, hQ.write_eq]
  simp [updateRecord]

/-- Law FC4-NI: Global Non-Interference between distinct variables. -/
theorem rw_quotient_non_interference {S H : Type} {m : Nat}
    {I : RWInterface S m} {q : S → (Fin m → Bool) × H} {hf}
    (hQ : RecordQuotient I q hf) (s : S) (i j : Fin m) (b : Bool) (hNe : i ≠ j) :
    I.read (I.write s j b) i = I.read s i := by
  rw [hQ.read_eq, hQ.write_eq, hQ.read_eq]
  simp [updateRecord, hNe]

/-- Law FC4-IDEM: Visible Idempotence of repeated identical writes. -/
theorem rw_quotient_visible_idempotence {S H : Type} {m : Nat}
    {I : RWInterface S m} {q : S → (Fin m → Bool) × H} {hf}
    (hQ : RecordQuotient I q hf) (s : S) (i k : Fin m) (b : Bool) :
    I.read (I.write (I.write s i b) i b) k = I.read (I.write s i b) k := by
  rw [hQ.read_eq, hQ.write_eq, hQ.write_eq, hQ.read_eq, hQ.write_eq]
  simp only [updateRecord]
  by_cases hki : k = i <;> simp [hki]

/-- Law FC4-COMM: Visible Commutativity of writes to distinct variables. -/
theorem rw_quotient_visible_commute {S H : Type} {m : Nat}
    {I : RWInterface S m} {q : S → (Fin m → Bool) × H} {hf}
    (hQ : RecordQuotient I q hf) (s : S) (i j k : Fin m) (bi bj : Bool) (hNe : i ≠ j) :
    I.read (I.write (I.write s i bi) j bj) k =
    I.read (I.write (I.write s j bj) i bi) k := by
  rw [hQ.read_eq, hQ.write_eq, hQ.write_eq, hQ.read_eq, hQ.write_eq, hQ.write_eq]
  simp only [updateRecord]
  by_cases hkj : k = j
  · subst hkj
    simp [hNe.symm]
  · by_cases hki : k = i
    · subst hki
      simp [hNe]
    · simp [hkj, hki]

/-- Law FC4-OW: Visible Last-Write-Wins overwrite semantics. -/
theorem rw_quotient_visible_overwrite {S H : Type} {m : Nat}
    {I : RWInterface S m} {q : S → (Fin m → Bool) × H} {hf}
    (hQ : RecordQuotient I q hf) (s : S) (i k : Fin m) (b1 b2 : Bool) :
    I.read (I.write (I.write s i b1) i b2) k = I.read (I.write s i b2) k := by
  rw [hQ.read_eq, hQ.write_eq, hQ.write_eq, hQ.read_eq, hQ.write_eq]
  simp only [updateRecord]
  by_cases hki : k = i <;> simp [hki]

/-- Execute a finite write trace on an `RWInterface`. -/
def runWrites {S : Type} {m : Nat} (I : RWInterface S m) : S → List (Fin m × Bool) → S
  | s, [] => s
  | s, (i, b) :: ops => runWrites I (I.write s i b) ops

/-- Execute the same write trace on a pure visible Boolean record. -/
def runRecordWrites {m : Nat} : (Fin m → Bool) → List (Fin m × Bool) → (Fin m → Bool)
  | r, [] => r
  | r, (i, b) :: ops => runRecordWrites (updateRecord r i b) ops

/-- Global trace-equivalence theorem: visible reads after any finite edit sequence match
    the ideal Boolean record regardless of hidden-state evolution. -/
theorem rw_quotient_trace_sound {S H : Type} {m : Nat}
    {I : RWInterface S m} {q : S → (Fin m → Bool) × H} {hf}
    (hQ : RecordQuotient I q hf) (s : S) (ops : List (Fin m × Bool)) :
    ∀ k : Fin m, I.read (runWrites I s ops) k = runRecordWrites (q s).1 ops k := by
  induction ops generalizing s with
  | nil =>
      intro k
      exact hQ.read_eq s k
  | cons op rest ih =>
      intro k
      cases op with
      | mk i b =>
          simp only [runWrites, runRecordWrites]
          have h := ih (I.write s i b) k
          rw [hQ.write_eq] at h
          exact h

/-! ### 2. Exploration-Floor Inequalities (`arXiv:2611.11899`) -/

/-- Exact tester-depth half-dimension boundary: `2 * d < m` implies strict shortfall
    below the `(1/2) * m` zero-run certification threshold. -/
theorem exploration_depth_half_wall (d m : Nat) (hSub : 2 * d < m) :
    d < m / 2 ∨ (d = m / 2 ∧ m % 2 = 1) := by
  omega

/-- Positive linear run-length gap required whenever tester depth satisfies `2 * d < m`. -/
theorem exploration_linear_run_gap (d m : Nat) (hSub : 2 * d < m) :
    0 < m - 2 * d ∧ 2 * d + (m - 2 * d) = m := by
  omega

/-- Monotonicity of the geometric-run sample floor `C * m^2 * logM` in dimension `m`. -/
theorem exploration_sample_floor_monotone (c m1 m2 l1 l2 : Nat)
    (hm : m1 ≤ m2) (hl : l1 ≤ l2) :
    c * (m1 * m1) * l1 ≤ c * (m2 * m2) * l2 := by
  have hsq : m1 * m1 ≤ m2 * m2 := Nat.mul_le_mul hm hm
  have h1 : c * (m1 * m1) ≤ c * (m2 * m2) := Nat.mul_le_mul_left c hsq
  exact Nat.mul_le_mul h1 hl

/-! ### 3. Depth-1 Local-Pass / Depth-2 Hidden-Parity Bomb (BUG4) -/

/-- Faulty 2-variable interface: `read0(b0, b1) = b0 ^^ (b0 && b1)`, `read1(b0, b1) = b1`. -/
def bug4Interface : RWInterface (Bool × Bool) 2 where
  init := (false, false)
  read s i :=
    match i with
    | ⟨0, _⟩ => xor s.1 (s.1 && s.2)
    | ⟨1, _⟩ => s.2
  write s i b :=
    match i with
    | ⟨0, _⟩ => (b, s.2)
    | ⟨1, _⟩ => (s.1, b)

/-- BUG4 Local Deception: `bug4Interface` passes 100% of depth-1 RAW and Non-Interference
    checks starting from `init = (false, false)`. -/
theorem bug4_passes_all_depth1_from_init :
    (∀ (i : Fin 2) (b : Bool),
      bug4Interface.read (bug4Interface.write bug4Interface.init i b) i = b) ∧
    (∀ (i j : Fin 2) (b : Bool), i ≠ j →
      bug4Interface.read (bug4Interface.write bug4Interface.init j b) i =
      bug4Interface.read bug4Interface.init i) := by
  decide

/-- BUG4 Depth-2 Failure Witness: writing var 1 = true then var 0 = true reaches `(true, true)`
    where `read 0 = false ≠ true`. -/
theorem bug4_fails_raw_at_depth2 :
    let s1 := bug4Interface.write bug4Interface.init ⟨1, by decide⟩ true
    let s2 := bug4Interface.write s1 ⟨0, by decide⟩ true
    bug4Interface.read s2 ⟨0, by decide⟩ = false ∧
    bug4Interface.read s2 ⟨0, by decide⟩ ≠ true := by
  decide

/-- BUG4 Refutation: `bug4Interface` admits no global `RecordQuotient` over any hidden state `H`. -/
theorem bug4_no_record_quotient :
    ¬ ∃ (H : Type) (q : (Bool × Bool) → (Fin 2 → Bool) × H) (hf : _),
      RecordQuotient bug4Interface q hf := by
  intro ⟨H, q, hf, hQ⟩
  have hRaw := rw_quotient_raw hQ (false, true) ⟨0, by decide⟩ true
  have hFail := bug4_fails_raw_at_depth2.2
  exact hFail hRaw

end FuseCert
