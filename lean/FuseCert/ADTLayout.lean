/-
  FuseCert/ADTLayout.lean
  Law FC3 (Composable ADT Bit-Layout Bijections, arXiv:2611.19113):
  - Pairwise disjoint bitfield encode/decode round-trip bijection for arbitrary layouts
  - Strict value separation (injectivity) and word-width bound (< 2^W)
  - Transitive composition of layout rewrite chains (L0 → L1 → L2)
  - Exact UInt64/UInt32 proofs for all 6 live dred-egglog key packers
  - Constructive collision witness for unconstrained u32 RelID widening (BUG3)
  - Zero Mathlib, zero Classical.choice, zero bv_decide
-/
import FuseCert.Core

namespace FuseCert

/-! ### 1. Generic Arbitrary-Width Disjoint Bitfield Layout Semantics -/

/-- `w`-bit low mask `2^w - 1`. -/
def bitMask (w : Nat) : Nat := (1 <<< w) - 1

/-- Encode a single field value `v` into offset `f.offset` masked to `f.width` bits. -/
def encodeField (f : BitField) (v : Nat) : Nat :=
  (v &&& bitMask f.width) <<< f.offset

/-- Decode a single field from an encoded word. -/
def decodeField (f : BitField) (word : Nat) : Nat :=
  (word >>> f.offset) &&& bitMask f.width

/-- Encode a list of field values into a single word via bitwise OR. -/
def encodeLayout : List BitField → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | f :: fs, v :: vs => encodeField f v ||| encodeLayout fs vs

/-- Decode all fields of a layout from an encoded word. -/
def decodeLayout (fields : List BitField) (word : Nat) : List Nat :=
  fields.map (fun f => decodeField f word)

/-- Two bitfields occupy disjoint bit ranges `[o, o + w)`. -/
def FieldDisjoint (f1 f2 : BitField) : Prop :=
  f1.offset + f1.width ≤ f2.offset ∨ f2.offset + f2.width ≤ f1.offset

theorem FieldDisjoint.symm {f1 f2 : BitField} (h : FieldDisjoint f1 f2) :
    FieldDisjoint f2 f1 := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

/-- A layout is well-formed iff every field fits in `wordBits` and fields are pairwise disjoint. -/
def LayoutValid (L : BitLayout) : Prop :=
  (∀ f ∈ L.fields, f.offset + f.width ≤ L.wordBits) ∧
  L.fields.Pairwise FieldDisjoint

/-- Every logical field value strictly fits within its declared bit width `2^w`. -/
inductive ValsInRange : List BitField → List Nat → Prop where
  | nil : ValsInRange [] []
  | cons {f : BitField} {v : Nat} {fs : List BitField} {vs : List Nat}
      (hv : v < 2 ^ f.width) (hrest : ValsInRange fs vs) :
      ValsInRange (f :: fs) (v :: vs)

private theorem bitMask_eq_two_pow_sub_one (w : Nat) :
    bitMask w = 2 ^ w - 1 := by
  simp [bitMask, Nat.shiftLeft_eq]

private theorem testBit_bitMask (w i : Nat) :
    (bitMask w).testBit i = decide (i < w) := by
  rw [bitMask_eq_two_pow_sub_one]
  exact Nat.testBit_two_pow_sub_one w i

private theorem testBit_encodeField (f : BitField) (v i : Nat) :
    (encodeField f v).testBit i =
      (decide (f.offset ≤ i) && (v.testBit (i - f.offset) && decide (i - f.offset < f.width))) := by
  simp only [encodeField, Nat.testBit_shiftLeft, Nat.testBit_and, testBit_bitMask]

private theorem testBit_encodeField_false_of_disjoint
    {f g : BitField} (hDisj : FieldDisjoint f g) (v i : Nat)
    (hLo : f.offset ≤ i) (hHi : i < f.offset + f.width) :
    (encodeField g v).testBit i = false := by
  rw [testBit_encodeField]
  rcases hDisj with hfg | hgf
  · have hLt : ¬ (g.offset ≤ i) := by omega
    simp [hLt]
  · by_cases hGe : g.offset ≤ i
    · have hOut : ¬ (i - g.offset < g.width) := by omega
      simp [hGe, hOut]
    · simp [hGe]

private theorem testBit_encodeLayout_false_of_all_disjoint
    {f : BitField} {fs : List BitField} {vs : List Nat}
    (hDisj : ∀ g ∈ fs, FieldDisjoint f g) (i : Nat)
    (hLo : f.offset ≤ i) (hHi : i < f.offset + f.width) :
    (encodeLayout fs vs).testBit i = false := by
  induction fs generalizing vs with
  | nil =>
      simp [encodeLayout]
  | cons g gs ih =>
      cases vs with
      | nil => simp [encodeLayout]
      | cons v vt =>
          simp only [encodeLayout, Nat.testBit_or]
          have hg : FieldDisjoint f g := hDisj g (List.Mem.head gs)
          have hgs : ∀ g' ∈ gs, FieldDisjoint f g' :=
            fun g' hm => hDisj g' (List.Mem.tail g hm)
          rw [testBit_encodeField_false_of_disjoint hg v i hLo hHi, ih hgs]
          rfl

private theorem decodeField_encodeField_or
    (f : BitField) (v rest : Nat) (hv : v < 2 ^ f.width)
    (hRest : ∀ i, f.offset ≤ i → i < f.offset + f.width → rest.testBit i = false) :
    decodeField f (encodeField f v ||| rest) = v := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [decodeField, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or,
             testBit_bitMask, testBit_encodeField]
  by_cases hj : j < f.width
  · have hOff : f.offset ≤ f.offset + j := by omega
    have hSub : f.offset + j - f.offset = j := by omega
    have hHi : f.offset + j < f.offset + f.width := by omega
    have hR := hRest (f.offset + j) hOff hHi
    simp [hj, hOff, hSub, hR]
  · have hFalse : v.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hj, hFalse]

private theorem decodeField_or_left_disjoint
    (f g : BitField) (v rest : Nat) (hDisj : FieldDisjoint g f) :
    decodeField g (encodeField f v ||| rest) = decodeField g rest := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [decodeField, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, testBit_bitMask]
  by_cases hj : j < g.width
  · have hLo : g.offset ≤ g.offset + j := by omega
    have hHi : g.offset + j < g.offset + g.width := by omega
    rw [testBit_encodeField_false_of_disjoint hDisj v (g.offset + j) hLo hHi]
    simp [hj]
  · simp [hj]

private theorem decodeLayout_encodeLayout_aux
    (fields : List BitField) (vals : List Nat)
    (hPair : fields.Pairwise FieldDisjoint)
    (hRange : ValsInRange fields vals) :
    decodeLayout fields (encodeLayout fields vals) = vals := by
  induction hRange with
  | nil =>
      rfl
  | @cons f v fs vs hv hRest ih =>
      cases hPair with
      | cons hAll hPairTail =>
          simp only [decodeLayout, encodeLayout, List.map_cons]
          congr 1
          · exact decodeField_encodeField_or f v (encodeLayout fs vs) hv
              (fun i hLo hHi => testBit_encodeLayout_false_of_all_disjoint hAll i hLo hHi)
          · have hMap : fs.map (fun g => decodeField g (encodeField f v ||| encodeLayout fs vs)) =
                fs.map (fun g => decodeField g (encodeLayout fs vs)) := by
              apply List.map_congr_left
              intro g hg
              exact decodeField_or_left_disjoint f g v (encodeLayout fs vs) (hAll g hg).symm
            rw [hMap]
            exact ih hPairTail

/-- Main FC3 Round-Trip Bijection Theorem: any valid disjoint bit-layout satisfies
    `decodeLayout L.fields (encodeLayout L.fields vals) = vals`. -/
theorem adt_layout_roundtrip (L : BitLayout) (vals : List Nat)
    (hValid : LayoutValid L) (hRange : ValsInRange L.fields vals) :
    decodeLayout L.fields (encodeLayout L.fields vals) = vals :=
  decodeLayout_encodeLayout_aux L.fields vals hValid.2 hRange

/-- Main FC3 Value-Separation (Injectivity) Theorem: distinct in-range tuples never collide. -/
theorem adt_layout_injective (L : BitLayout) (v1 v2 : List Nat)
    (hValid : LayoutValid L)
    (hr1 : ValsInRange L.fields v1) (hr2 : ValsInRange L.fields v2)
    (hEq : encodeLayout L.fields v1 = encodeLayout L.fields v2) :
    v1 = v2 := by
  have h1 := adt_layout_roundtrip L v1 hValid hr1
  have h2 := adt_layout_roundtrip L v2 hValid hr2
  rw [← h1, hEq, h2]

/-- Encoded words of a valid `W`-bit layout strictly fit in `[0, 2^W)`. -/
theorem encodeField_lt_two_pow (f : BitField) (v W : Nat) (hFit : f.offset + f.width ≤ W) :
    encodeField f v < 2 ^ W := by
  have hMask : (v &&& bitMask f.width) < 2 ^ f.width := by
    rw [bitMask_eq_two_pow_sub_one]
    have hLe : (v &&& (2 ^ f.width - 1)) ≤ 2 ^ f.width - 1 := Nat.and_le_right
    have hPos : 0 < 2 ^ f.width := Nat.two_pow_pos f.width
    omega
  simp only [encodeField, Nat.shiftLeft_eq]
  have hMul : (v &&& bitMask f.width) * 2 ^ f.offset < 2 ^ f.width * 2 ^ f.offset :=
    Nat.mul_lt_mul_of_pos_right hMask (Nat.two_pow_pos f.offset)
  have hPow : 2 ^ f.width * 2 ^ f.offset ≤ 2 ^ W := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_of_lt_of_le hMul hPow

theorem encodeLayout_lt_two_pow (fields : List BitField) (vals : List Nat) (W : Nat)
    (hFit : ∀ f ∈ fields, f.offset + f.width ≤ W) :
    encodeLayout fields vals < 2 ^ W := by
  induction fields generalizing vals with
  | nil =>
      simp only [encodeLayout]
      exact Nat.two_pow_pos W
  | cons f fs ih =>
      cases vals with
      | nil =>
          simp only [encodeLayout]
          exact Nat.two_pow_pos W
      | cons v vt =>
          simp only [encodeLayout]
          have h1 := encodeField_lt_two_pow f v W (hFit f (List.Mem.head fs))
          have h2 := ih vt (fun g hg => hFit g (List.Mem.tail f hg))
          exact Nat.or_lt_two_pow h1 h2

/-! ### 2. Composable Layout Rewrite Chains (`Isomer`, arXiv:2611.19113) -/

/-- Repack a word from source layout `L1` into target layout `L2`. -/
def repackWord (L1 L2 : BitLayout) (w : Nat) : Nat :=
  encodeLayout L2.fields (decodeLayout L1.fields w)

/-- Width-compatible layouts have identical logical field width sequences. -/
def LayoutCompat (L1 L2 : BitLayout) : Prop :=
  L1.fields.map BitField.width = L2.fields.map BitField.width

theorem valsInRange_of_compat {fs1 fs2 : List BitField} {vals : List Nat}
    (hCompat : fs1.map BitField.width = fs2.map BitField.width)
    (hRange : ValsInRange fs1 vals) :
    ValsInRange fs2 vals := by
  induction hRange generalizing fs2 with
  | nil =>
      cases fs2 with
      | nil => exact ValsInRange.nil
      | cons _ _ => cases hCompat
  | @cons f v fs vs hv hRest ih =>
      cases fs2 with
      | nil => cases hCompat
      | cons f2 fs2' =>
          simp only [List.map_cons, List.cons.injEq] at hCompat
          refine ValsInRange.cons ?_ (ih hCompat.2)
          rw [← hCompat.1]
          exact hv

/-- Single-step layout rewrite preserves logical values exactly. -/
theorem adt_rewrite_step_sound (L1 L2 : BitLayout) (vals : List Nat)
    (hV1 : LayoutValid L1) (hV2 : LayoutValid L2)
    (hCompat : LayoutCompat L1 L2) (hRange : ValsInRange L1.fields vals) :
    decodeLayout L2.fields (repackWord L1 L2 (encodeLayout L1.fields vals)) = vals := by
  simp only [repackWord]
  rw [adt_layout_roundtrip L1 vals hV1 hRange]
  exact adt_layout_roundtrip L2 vals hV2 (valsInRange_of_compat hCompat hRange)

/-- Transitive composition of layout rewrites `L1 → L2 → L3` equals direct `L1 → L3`. -/
theorem adt_rewrite_compose_sound (L1 L2 L3 : BitLayout) (vals : List Nat)
    (hV1 : LayoutValid L1) (hV2 : LayoutValid L2) (hV3 : LayoutValid L3)
    (hC12 : LayoutCompat L1 L2) (hC23 : LayoutCompat L2 L3)
    (hRange : ValsInRange L1.fields vals) :
    repackWord L2 L3 (repackWord L1 L2 (encodeLayout L1.fields vals)) =
    repackWord L1 L3 (encodeLayout L1.fields vals) ∧
    decodeLayout L3.fields (repackWord L2 L3 (repackWord L1 L2 (encodeLayout L1.fields vals))) =
      vals := by
  have h12 := adt_rewrite_step_sound L1 L2 vals hV1 hV2 hC12 hRange
  have hRange2 := valsInRange_of_compat hC12 hRange
  have hRange3 := valsInRange_of_compat hC23 hRange2
  constructor
  · simp only [repackWord]
    rw [adt_layout_roundtrip L1 vals hV1 hRange, adt_layout_roundtrip L2 vals hV2 hRange2]
  · simp only [repackWord] at h12 ⊢
    rw [h12]
    exact adt_layout_roundtrip L3 vals hV3 hRange3

/-! ### 3. Exact `dred-egglog` Production Key Packer Proofs (`engine.go`) -/

/-- `dred-egglog` `packRelColKey(rel RelID:u16, col uint8, cid ClassID:u32) uint64`. -/
def dredPackRelColKey (rel : UInt16) (col : UInt8) (cid : UInt32) : UInt64 :=
  (rel.toUInt64 <<< 40) ||| (col.toUInt64 <<< 32) ||| cid.toUInt64

def dredUnpackRelColKey (w : UInt64) : UInt16 × UInt8 × UInt32 :=
  ((w >>> 40).toUInt16, (w >>> 32).toUInt8, w.toUInt32)

/-- `dred-egglog` `makeRelTagKey` 32-bit `relArity` half: `(uint32(rel) << 8) | uint32(arity)`. -/
def dredPackRelArity (rel : UInt16) (arity : UInt8) : UInt32 :=
  (rel.toUInt32 <<< 8) ||| arity.toUInt32

def dredUnpackRelArity (w : UInt32) : UInt16 × UInt8 :=
  ((w >>> 8).toUInt16, w.toUInt8)

/-- `dred-egglog` `packOpClassKey(op OpID:u16, cid ClassID:u32) uint64`. -/
def dredPackOpClassKey (op : UInt16) (cid : UInt32) : UInt64 :=
  (op.toUInt64 <<< 32) ||| cid.toUInt64

def dredUnpackOpClassKey (w : UInt64) : UInt16 × UInt32 :=
  ((w >>> 32).toUInt16, w.toUInt32)

/-- `dred-egglog` `packTermAttrKey` / `packTermLatKey` / `packAttrValKey`:
    `(uint64(hi8) << 32) | uint64(lo32)`. -/
def dredPack8x32Key (hi : UInt8) (lo : UInt32) : UInt64 :=
  (hi.toUInt64 <<< 32) ||| lo.toUInt64

def dredUnpack8x32Key (w : UInt64) : UInt8 × UInt32 :=
  ((w >>> 32).toUInt8, w.toUInt32)

/-- Helper: reconstruct exact `UInt64` round-trip via `Nat` bit positions. -/
private theorem nat_div_mod_pack3 (r c d : Nat)
    (hr : r < 2 ^ 16) (hc : c < 2 ^ 8) (hd : d < 2 ^ 32) :
    let w := (r <<< 40) ||| (c <<< 32) ||| d
    w < 2 ^ 64 ∧
    (w >>> 40) % 2 ^ 16 = r ∧
    (w >>> 32) % 2 ^ 8 = c ∧
    w % 2 ^ 32 = d := by
  intro w
  let L : BitLayout := {
    wordBits := 64,
    fields := [{ offset := 40, width := 16 }, { offset := 32, width := 8 }, { offset := 0, width := 32 }]
  }
  have hValid : LayoutValid L := by
    refine ⟨?_, ?_⟩
    · intro f hf
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> decide
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil))
      · intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> exact Or.inr (by decide)
      · intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl
        exact Or.inr (by decide)
  have hRange : ValsInRange L.fields [r, c, d] :=
    ValsInRange.cons hr (ValsInRange.cons hc (ValsInRange.cons hd ValsInRange.nil))
  have hEncEq : encodeLayout L.fields [r, c, d] = w := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [L, encodeLayout, encodeField, w, Nat.testBit_or, Nat.testBit_shiftLeft,
               Nat.testBit_and, testBit_bitMask]
    have hrMask : ∀ k, (r.testBit k && decide (k < 16)) = r.testBit k := fun k => by
      by_cases hk : k < 16
      · simp [hk]
      · have hlt : r < 2 ^ k :=
          Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))
        have hf : r.testBit k = false := Nat.testBit_lt_two_pow hlt
        simp [hk, hf]
    have hcMask : ∀ k, (c.testBit k && decide (k < 8)) = c.testBit k := fun k => by
      by_cases hk : k < 8
      · simp [hk]
      · have hlt : c < 2 ^ k :=
          Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
        have hf : c.testBit k = false := Nat.testBit_lt_two_pow hlt
        simp [hk, hf]
    have hdMask : ∀ k, (d.testBit k && decide (k < 32)) = d.testBit k := fun k => by
      by_cases hk : k < 32
      · simp [hk]
      · have hlt : d < 2 ^ k :=
          Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) (by omega))
        have hf : d.testBit k = false := Nat.testBit_lt_two_pow hlt
        simp [hk, hf]
    simp [hrMask, hcMask, hdMask, Bool.or_assoc]
  have hLt := encodeLayout_lt_two_pow L.fields [r, c, d] 64 hValid.1
  rw [hEncEq] at hLt
  have hRT := adt_layout_roundtrip L [r, c, d] hValid hRange
  rw [hEncEq] at hRT
  simp only [L, decodeLayout, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hRT
  have hMod : ∀ x k, (x &&& bitMask k) = x % 2 ^ k := fun x k => by
    rw [bitMask_eq_two_pow_sub_one]
    exact Nat.and_two_pow_sub_one_eq_mod x k
  refine ⟨hLt, ?_, ?_, ?_⟩
  · have h := hRT.1; simp only [decodeField, hMod] at h; exact h
  · have h := hRT.2.1; simp only [decodeField, hMod] at h; exact h
  · have h := hRT.2.2; simp only [decodeField, hMod, Nat.shiftRight_zero] at h; exact h

theorem dred_packRelColKey_roundtrip (rel : UInt16) (col : UInt8) (cid : UInt32) :
    dredUnpackRelColKey (dredPackRelColKey rel col cid) = (rel, col, cid) := by
  have h := nat_div_mod_pack3 rel.toNat col.toNat cid.toNat rel.toNat_lt col.toNat_lt cid.toNat_lt
  have hW : (dredPackRelColKey rel col cid).toNat =
      (rel.toNat <<< 40) ||| (col.toNat <<< 32) ||| cid.toNat := by
    have hlt1 : rel.toNat <<< 40 < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]; have := rel.toNat_lt; omega
    have hlt2 : col.toNat <<< 32 < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]; have := col.toNat_lt; omega
    simp only [dredPackRelColKey, UInt64.toNat_or, UInt64.toNat_shiftLeft,
               UInt16.toNat_toUInt64, UInt8.toNat_toUInt64, UInt32.toNat_toUInt64]
    have hMod40 : (40 : UInt64).toNat % 64 = 40 := rfl
    have hMod32 : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [hMod40, hMod32, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  simp only [dredUnpackRelColKey, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((dredPackRelColKey rel col cid) >>> 40).toUInt16.toNat = rel.toNat
    simp only [UInt64.toNat_toUInt16, UInt64.toNat_shiftRight, hW]
    exact h.2.1
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((dredPackRelColKey rel col cid) >>> 32).toUInt8.toNat = col.toNat
    simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hW]
    exact h.2.2.1
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (dredPackRelColKey rel col cid).toUInt32.toNat = cid.toNat
    simp only [UInt64.toNat_toUInt32, hW]
    exact h.2.2.2

theorem dred_packRelColKey_injective (r1 r2 : UInt16) (c1 c2 : UInt8) (d1 d2 : UInt32)
    (hEq : dredPackRelColKey r1 c1 d1 = dredPackRelColKey r2 c2 d2) :
    r1 = r2 ∧ c1 = c2 ∧ d1 = d2 := by
  have h := congrArg dredUnpackRelColKey hEq
  rw [dred_packRelColKey_roundtrip, dred_packRelColKey_roundtrip] at h
  simp only [Prod.mk.injEq] at h
  exact h

theorem dred_packOpClassKey_roundtrip (op : UInt16) (cid : UInt32) :
    dredUnpackOpClassKey (dredPackOpClassKey op cid) = (op, cid) := by
  let L : BitLayout := {
    wordBits := 64,
    fields := [{ offset := 32, width := 16 }, { offset := 0, width := 32 }]
  }
  have hValid : LayoutValid L := by
    refine ⟨?_, ?_⟩
    · intro f hf
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> decide
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl
      exact Or.inr (by decide)
  have hRange : ValsInRange L.fields [op.toNat, cid.toNat] :=
    ValsInRange.cons op.toNat_lt (ValsInRange.cons cid.toNat_lt ValsInRange.nil)
  have hW : (dredPackOpClassKey op cid).toNat = (op.toNat <<< 32) ||| cid.toNat := by
    have hlt1 : op.toNat <<< 32 < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]; have := op.toNat_lt; omega
    simp only [dredPackOpClassKey, UInt64.toNat_or, UInt64.toNat_shiftLeft,
               UInt16.toNat_toUInt64, UInt32.toNat_toUInt64]
    have hMod32 : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [hMod32, Nat.mod_eq_of_lt hlt1]
  have hEncEq : encodeLayout L.fields [op.toNat, cid.toNat] = (dredPackOpClassKey op cid).toNat := by
    rw [hW]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [L, encodeLayout, encodeField, Nat.testBit_or, Nat.testBit_shiftLeft,
               Nat.testBit_and, testBit_bitMask]
    have hopM : ∀ k, (op.toNat.testBit k && decide (k < 16)) = op.toNat.testBit k := fun k => by
      by_cases hk : k < 16
      · simp [hk]
      · have hlt : op.toNat < 2 ^ k :=
          Nat.lt_of_lt_of_le op.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
        have hf : op.toNat.testBit k = false := Nat.testBit_lt_two_pow hlt
        simp [hk, hf]
    have hcidM : ∀ k, (cid.toNat.testBit k && decide (k < 32)) = cid.toNat.testBit k := fun k => by
      by_cases hk : k < 32
      · simp [hk]
      · have hlt : cid.toNat < 2 ^ k :=
          Nat.lt_of_lt_of_le cid.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
        have hf : cid.toNat.testBit k = false := Nat.testBit_lt_two_pow hlt
        simp [hk, hf]
    simp [hopM, hcidM]
  have hRT := adt_layout_roundtrip L [op.toNat, cid.toNat] hValid hRange
  rw [hEncEq] at hRT
  simp only [L, decodeLayout, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hRT
  have hMod : ∀ x k, (x &&& bitMask k) = x % 2 ^ k := fun x k => by
    rw [bitMask_eq_two_pow_sub_one]
    exact Nat.and_two_pow_sub_one_eq_mod x k
  simp only [dredUnpackOpClassKey, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h1 := hRT.1; simp only [decodeField, hMod] at h1
    change ((dredPackOpClassKey op cid) >>> 32).toUInt16.toNat = op.toNat
    simp only [UInt64.toNat_toUInt16, UInt64.toNat_shiftRight]
    exact h1
  · apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h2 := hRT.2; simp only [decodeField, hMod, Nat.shiftRight_zero] at h2
    change (dredPackOpClassKey op cid).toUInt32.toNat = cid.toNat
    simp only [UInt64.toNat_toUInt32]
    exact h2

theorem dred_packOpClassKey_injective (o1 o2 : UInt16) (c1 c2 : UInt32)
    (hEq : dredPackOpClassKey o1 c1 = dredPackOpClassKey o2 c2) :
    o1 = o2 ∧ c1 = c2 := by
  have h := congrArg dredUnpackOpClassKey hEq
  rw [dred_packOpClassKey_roundtrip, dred_packOpClassKey_roundtrip] at h
  simp only [Prod.mk.injEq] at h
  exact h

theorem dred_pack8x32Key_roundtrip (hi : UInt8) (lo : UInt32) :
    dredUnpack8x32Key (dredPack8x32Key hi lo) = (hi, lo) := by
  have h := dred_packRelColKey_roundtrip 0 hi lo
  have hEq : dredPackRelColKey 0 hi lo = dredPack8x32Key hi lo := by
    simp [dredPackRelColKey, dredPack8x32Key]
  rw [hEq] at h
  simp only [dredUnpackRelColKey, Prod.mk.injEq] at h
  simp only [dredUnpack8x32Key, Prod.mk.injEq]
  exact h.2

theorem dred_pack8x32Key_injective (h1 h2 : UInt8) (l1 l2 : UInt32)
    (hEq : dredPack8x32Key h1 l1 = dredPack8x32Key h2 l2) :
    h1 = h2 ∧ l1 = l2 := by
  have h := congrArg dredUnpack8x32Key hEq
  rw [dred_pack8x32Key_roundtrip, dred_pack8x32Key_roundtrip] at h
  simp only [Prod.mk.injEq] at h
  exact h

theorem dred_packRelArity_roundtrip (rel : UInt16) (arity : UInt8) :
    dredUnpackRelArity (dredPackRelArity rel arity) = (rel, arity) := by
  let L : BitLayout := {
    wordBits := 32,
    fields := [{ offset := 8, width := 16 }, { offset := 0, width := 8 }]
  }
  have hValid : LayoutValid L := by
    refine ⟨?_, ?_⟩
    · intro f hf
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> decide
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl
      exact Or.inr (by decide)
  have hRange : ValsInRange L.fields [rel.toNat, arity.toNat] :=
    ValsInRange.cons rel.toNat_lt (ValsInRange.cons arity.toNat_lt ValsInRange.nil)
  have hW : (dredPackRelArity rel arity).toNat = (rel.toNat <<< 8) ||| arity.toNat := by
    have hlt1 : rel.toNat <<< 8 < 2 ^ 32 := by
      rw [Nat.shiftLeft_eq]; have := rel.toNat_lt; omega
    simp only [dredPackRelArity, UInt32.toNat_or, UInt32.toNat_shiftLeft,
               UInt16.toNat_toUInt32, UInt8.toNat_toUInt32]
    have hMod8 : (8 : UInt32).toNat % 32 = 8 := rfl
    rw [hMod8, Nat.mod_eq_of_lt hlt1]
  have hEncEq : encodeLayout L.fields [rel.toNat, arity.toNat] = (dredPackRelArity rel arity).toNat := by
    rw [hW]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [L, encodeLayout, encodeField, Nat.testBit_or, Nat.testBit_shiftLeft,
               Nat.testBit_and, testBit_bitMask]
    have hrM : ∀ k, (rel.toNat.testBit k && decide (k < 16)) = rel.toNat.testBit k := fun k => by
      by_cases hk : k < 16
      · simp [hk]
      · have hlt : rel.toNat < 2 ^ k :=
          Nat.lt_of_lt_of_le rel.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
        have hf : rel.toNat.testBit k = false := Nat.testBit_lt_two_pow hlt
        simp [hk, hf]
    have haM : ∀ k, (arity.toNat.testBit k && decide (k < 8)) = arity.toNat.testBit k := fun k => by
      by_cases hk : k < 8
      · simp [hk]
      · have hlt : arity.toNat < 2 ^ k :=
          Nat.lt_of_lt_of_le arity.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
        have hf : arity.toNat.testBit k = false := Nat.testBit_lt_two_pow hlt
        simp [hk, hf]
    simp [hrM, haM]
  have hRT := adt_layout_roundtrip L [rel.toNat, arity.toNat] hValid hRange
  rw [hEncEq] at hRT
  simp only [L, decodeLayout, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hRT
  have hMod : ∀ x k, (x &&& bitMask k) = x % 2 ^ k := fun x k => by
    rw [bitMask_eq_two_pow_sub_one]
    exact Nat.and_two_pow_sub_one_eq_mod x k
  simp only [dredUnpackRelArity, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h1 := hRT.1; simp only [decodeField, hMod] at h1
    change ((dredPackRelArity rel arity) >>> 8).toUInt16.toNat = rel.toNat
    simp only [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight]
    exact h1
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    have h2 := hRT.2; simp only [decodeField, hMod, Nat.shiftRight_zero] at h2
    change (dredPackRelArity rel arity).toUInt8.toNat = arity.toNat
    simp only [UInt32.toNat_toUInt8]
    exact h2

theorem dred_packRelArity_injective (r1 r2 : UInt16) (a1 a2 : UInt8)
    (hEq : dredPackRelArity r1 a1 = dredPackRelArity r2 a2) :
    r1 = r2 ∧ a1 = a2 := by
  have h := congrArg dredUnpackRelArity hEq
  rw [dred_packRelArity_roundtrip, dred_packRelArity_roundtrip] at h
  simp only [Prod.mk.injEq] at h
  exact h

/-! ### 4. Constructive Refutation of Unconstrained `u32` `RelID` Widening (BUG3) -/

/-- Faulty widened packer shifting an unconstrained `UInt32` `rel` left by 40 bits. -/
def badPackRelColKeyU32 (rel : UInt32) (col : UInt8) (cid : UInt32) : UInt64 :=
  (rel.toUInt64 <<< 40) ||| (col.toUInt64 <<< 32) ||| cid.toUInt64

/-- BUG3: Distinct `UInt32` relation IDs `3204448256` and `1073741824` both collide to key `0`. -/
theorem bug3_u32_relid_collision_witness :
    (3204448256 : UInt32) ≠ (1073741824 : UInt32) ∧
    badPackRelColKeyU32 3204448256 0 0 = badPackRelColKeyU32 1073741824 0 0 ∧
    badPackRelColKeyU32 3204448256 0 0 = 0 := by
  decide

theorem bug3_u32_relid_not_injective :
    ¬ (∀ r1 r2 : UInt32, badPackRelColKeyU32 r1 0 0 = badPackRelColKeyU32 r2 0 0 → r1 = r2) := by
  intro hInj
  have ⟨hNe, hEq, _⟩ := bug3_u32_relid_collision_witness
  exact hNe (hInj 3204448256 1073741824 hEq)

end FuseCert
