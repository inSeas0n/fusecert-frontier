/-
  neg_08_truncated_width_roundtrip.lean (MUST FAIL GENUINE KERNEL ELABORATION, rc = 1)
  False claim: out-of-range value 256 round-trips losslessly through an 8-bit field.
-/
import FuseCert

open FuseCert

theorem neg_08_false_truncated_width_roundtrip :
    decodeField { offset := 0, width := 8 } (encodeField { offset := 0, width := 8 } 256) = 256 := by
  decide
