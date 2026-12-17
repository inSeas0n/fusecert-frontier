/-
  neg_07_relid_u32_overflow_collision.lean (MUST FAIL GENUINE KERNEL ELABORATION, rc = 1)
  False claim (BUG3): widened uint32 RelID packer distinguishes 3204448256 and 1073741824.
-/
import FuseCert

open FuseCert

theorem neg_07_false_u32_relid_injective :
    badPackRelColKeyU32 3204448256 0 0 ≠ badPackRelColKeyU32 1073741824 0 0 := by
  decide
