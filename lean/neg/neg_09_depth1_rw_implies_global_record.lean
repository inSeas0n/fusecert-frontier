/-
  neg_09_depth1_rw_implies_global_record.lean (MUST FAIL GENUINE KERNEL ELABORATION, rc = 1)
  False claim (BUG4): depth-1 local pass on bug4Interface implies RAW holds at (true, true).
-/
import FuseCert

open FuseCert

theorem neg_09_false_depth1_implies_global_raw :
    bug4Interface.read (bug4Interface.write (false, true) ⟨0, by decide⟩ true) ⟨0, by decide⟩ = true := by
  decide
