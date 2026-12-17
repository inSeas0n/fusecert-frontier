/-
  neg_03_shared_state_arbitrary_fusion.lean (MUST FAIL GENUINE KERNEL ELABORATION, rc = 1)
  False claim: arbitrary shared-state stages satisfy GlobalFusionSafe.
-/
import FuseCert

open FuseCert

theorem neg_03_false_arbitrary_shared_fusion :
    ∀ (f g : Stage Bool Bool Bool), GlobalFusionSafe f g := by
  intro f g s xs
  rfl
