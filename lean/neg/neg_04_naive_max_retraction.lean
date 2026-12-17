/-
  neg_04_naive_max_retraction.lean (MUST FAIL GENUINE KERNEL ELABORATION, rc = 1)
  False claim (BUG2): deleting 2 from {0, 2} and {1, 2} yields the same post-deletion max.
-/
import FuseCert

open FuseCert

theorem neg_04_false_naive_max_retraction :
    listMax (listRemoveOne 2 [0, 2]) = listMax (listRemoveOne 2 [1, 2]) := by
  decide
