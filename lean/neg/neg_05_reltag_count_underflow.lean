/-
  neg_05_reltag_count_underflow.lean (MUST FAIL GENUINE KERNEL ELABORATION, rc = 1)
  False claim: retracting from an empty count=0 relTagEntry preserves non-empty validity / length invariance.
-/
import FuseCert

open FuseCert

theorem neg_05_false_reltag_empty_underflow :
    (relTagDel relTagFold.init 99).count + 1 = relTagFold.init.count := by
  decide
