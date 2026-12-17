/-
  neg_02_pairwise_triple_joint_fusion.lean (MUST FAIL GENUINE KERNEL ELABORATION, rc = 1)
  False claim (BUG1b): 4-state pairwise-fusing triple t4f1/t4f2/t4f3 is jointly idempotent at state 0.
-/
import FuseCert

open FuseCert

theorem neg_02_false_triple4_joint_idem :
    seqRun3 (singletonStage t4f1) (singletonStage t4f2) (singletonStage t4f3)
      ⟨0, by decide⟩ [(), ()] =
    fusedRun3 (singletonStage t4f1) (singletonStage t4f2) (singletonStage t4f3)
      ⟨0, by decide⟩ [(), ()] := by
  decide
