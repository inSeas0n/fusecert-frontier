/-
  neg_01_gibbons_oliveira_self_fusion.lean (MUST FAIL GENUINE KERNEL ELABORATION, rc = 1)
  False claim (BUG1a): Gibbons-Oliveira stage f(s,x) = (s ^^ x, s) self-fuses on [true, false] from s0 = true.
-/
import FuseCert

open FuseCert

theorem neg_01_false_gibbons_self_fusion :
    seqRun gibbonsStage gibbonsStage true [true, false] =
    fusedRun gibbonsStage gibbonsStage true [true, false] := by
  decide
