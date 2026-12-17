/-
  neg_06_overlapping_bitfields_bijection.lean (MUST FAIL GENUINE KERNEL ELABORATION, rc = 1)
  False claim: overlapping bitfields [0..15] and [8..23] satisfy LayoutValid and round-trip bijection.
-/
import FuseCert

open FuseCert

def badOverlapLayout : BitLayout := {
  wordBits := 64,
  fields := [{ offset := 0, width := 16 }, { offset := 8, width := 16 }]
}

theorem neg_06_false_overlap_roundtrip :
    decodeLayout badOverlapLayout.fields (encodeLayout badOverlapLayout.fields [0x1234, 0xABCD]) =
    [0x1234, 0xABCD] := by
  decide
