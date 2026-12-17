/-
  VerifyAxioms.lean — Complete axiom audit across all 6 FuseCert Lean 4.37.0 modules.
  Confirms 88 theorems, 0 sorryAx, 0 native_decide, 0 Lean.ofReduceBool,
  axioms <= {propext, Classical.choice, Quot.sound} (0 Classical.choice on constructive core).
-/
import FuseCert

-- Module 1: FuseCert.Core (11 theorems)
#print axioms FuseCert.mapM_nil
#print axioms FuseCert.mapM_cons
#print axioms FuseCert.mapM_append
#print axioms FuseCert.mapM_length
#print axioms FuseCert.kcomp_assoc
#print axioms FuseCert.idStage_kcomp_left
#print axioms FuseCert.idStage_kcomp_right
#print axioms FuseCert.mapM_idStage
#print axioms FuseCert.seqRun_length
#print axioms FuseCert.fusedRun_length
#print axioms FuseCert.core_inhabitation_witness

-- Module 2: FuseCert.TraversalFusion (21 theorems)
#print axioms FuseCert.stageSwap_commutes_mapM
#print axioms FuseCert.bisim_traversal_fusion
#print axioms FuseCert.disjoint_stageSwapBisim
#print axioms FuseCert.disjoint_state_fusion
#print axioms FuseCert.disjoint_three_stage_fusion
#print axioms FuseCert.pure_left_fusion
#print axioms FuseCert.pure_right_fusion
#print axioms FuseCert.fusion_refutation_of_witness
#print axioms FuseCert.gibbons_kleisli_self_commute
#print axioms FuseCert.bug1a_gibbons_self_fusion_witness
#print axioms FuseCert.bug1a_gibbons_not_fusion_safe
#print axioms FuseCert.iterFn_idem
#print axioms FuseCert.mapM_singletonStage
#print axioms FuseCert.singleton_idem_fusion_of_comp_idem
#print axioms FuseCert.singleton_idem_fusion3_of_comp_idem
#print axioms FuseCert.t4_all_idempotent
#print axioms FuseCert.t4_pairwise_all_fuse
#print axioms FuseCert.bug1b_triple4_joint_fusion_refuted
#print axioms FuseCert.bug1b_triple4_not_global_fusion3
#print axioms FuseCert.singleton_3state_pairwise_implies_joint
#print axioms FuseCert.singleton_3state_pairwise_fusion_implies_joint_fusion

-- Module 3: FuseCert.RetractableFold (15 theorems)
#print axioms FuseCert.retract_local_preserves_inv
#print axioms FuseCert.retract_local_implies_global
#print axioms FuseCert.listRemoveOne_length
#print axioms FuseCert.listRemoveOne_sum
#print axioms FuseCert.listRemoveOne_sumSq
#print axioms FuseCert.groupFold_add_del_cancel
#print axioms FuseCert.groupFold_retract_sound
#print axioms FuseCert.groupFold_global_equivalence
#print axioms FuseCert.relTag_add_preserves
#print axioms FuseCert.relTag_del_preserves
#print axioms FuseCert.relTag_retract_sound
#print axioms FuseCert.relTag_global_equivalence
#print axioms FuseCert.bug2_max_same_before_retract
#print axioms FuseCert.bug2_max_diff_after_retract
#print axioms FuseCert.bug2_no_max_only_retractor

-- Module 4: FuseCert.ADTLayout (18 theorems)
#print axioms FuseCert.FieldDisjoint.symm
#print axioms FuseCert.adt_layout_roundtrip
#print axioms FuseCert.adt_layout_injective
#print axioms FuseCert.encodeField_lt_two_pow
#print axioms FuseCert.encodeLayout_lt_two_pow
#print axioms FuseCert.valsInRange_of_compat
#print axioms FuseCert.adt_rewrite_step_sound
#print axioms FuseCert.adt_rewrite_compose_sound
#print axioms FuseCert.dred_packRelColKey_roundtrip
#print axioms FuseCert.dred_packRelColKey_injective
#print axioms FuseCert.dred_packOpClassKey_roundtrip
#print axioms FuseCert.dred_packOpClassKey_injective
#print axioms FuseCert.dred_pack8x32Key_roundtrip
#print axioms FuseCert.dred_pack8x32Key_injective
#print axioms FuseCert.dred_packRelArity_roundtrip
#print axioms FuseCert.dred_packRelArity_injective
#print axioms FuseCert.bug3_u32_relid_collision_witness
#print axioms FuseCert.bug3_u32_relid_not_injective

-- Module 5: FuseCert.ReadWriteCert (12 theorems)
#print axioms FuseCert.rw_quotient_raw
#print axioms FuseCert.rw_quotient_non_interference
#print axioms FuseCert.rw_quotient_visible_idempotence
#print axioms FuseCert.rw_quotient_visible_commute
#print axioms FuseCert.rw_quotient_visible_overwrite
#print axioms FuseCert.rw_quotient_trace_sound
#print axioms FuseCert.exploration_depth_half_wall
#print axioms FuseCert.exploration_linear_run_gap
#print axioms FuseCert.exploration_sample_floor_monotone
#print axioms FuseCert.bug4_passes_all_depth1_from_init
#print axioms FuseCert.bug4_fails_raw_at_depth2
#print axioms FuseCert.bug4_no_record_quotient

-- Module 6: FuseCert.GoldenAndChallenge (11 theorems)
#print axioms FuseCert.checkPairwiseDisjointB_sound
#print axioms FuseCert.checkLayoutValidB_sound
#print axioms FuseCert.fusecert_bundle_sound
#print axioms FuseCert.fusecert_bundle_fail_closed_layout
#print axioms FuseCert.fusecert_bundle_fail_closed_exploration
#print axioms FuseCert.golden_disjoint_fusion_exact
#print axioms FuseCert.golden_gibbons_exact_outputs
#print axioms FuseCert.golden_triple4_exact_outputs
#print axioms FuseCert.golden_group_trace_legal
#print axioms FuseCert.golden_group_trace_exact
#print axioms FuseCert.golden_dred_packRelColKey_exact
