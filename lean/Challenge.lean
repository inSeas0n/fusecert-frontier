import FuseCert

/-!
  Day-0 Palomar Challenge.lean for FuseCert v1.0.0.
  Single line-1 umbrella import (`FuseCert`), fully-qualified theorem names,
  pinned with `#guard_msgs` to prevent axiom regressions.
-/

/-- info: 'FuseCert.core_inhabitation_witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FuseCert.core_inhabitation_witness

/-- info: 'FuseCert.bisim_traversal_fusion' does not depend on any axioms -/
#guard_msgs in
#print axioms FuseCert.bisim_traversal_fusion

/-- info: 'FuseCert.disjoint_state_fusion' does not depend on any axioms -/
#guard_msgs in
#print axioms FuseCert.disjoint_state_fusion

/-- info: 'FuseCert.disjoint_three_stage_fusion' does not depend on any axioms -/
#guard_msgs in
#print axioms FuseCert.disjoint_three_stage_fusion

/-- info: 'FuseCert.bug1a_gibbons_not_fusion_safe' does not depend on any axioms -/
#guard_msgs in
#print axioms FuseCert.bug1a_gibbons_not_fusion_safe

/-- info: 'FuseCert.t4_pairwise_all_fuse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FuseCert.t4_pairwise_all_fuse

/-- info: 'FuseCert.bug1b_triple4_not_global_fusion3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FuseCert.bug1b_triple4_not_global_fusion3

/-- info: 'FuseCert.singleton_3state_pairwise_implies_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.singleton_3state_pairwise_implies_joint

/-- info: 'FuseCert.singleton_3state_pairwise_fusion_implies_joint_fusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.singleton_3state_pairwise_fusion_implies_joint_fusion

/-- info: 'FuseCert.retract_local_implies_global' does not depend on any axioms -/
#guard_msgs in
#print axioms FuseCert.retract_local_implies_global

/-- info: 'FuseCert.groupFold_retract_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.groupFold_retract_sound

/-- info: 'FuseCert.groupFold_global_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.groupFold_global_equivalence

/-- info: 'FuseCert.relTag_retract_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.relTag_retract_sound

/-- info: 'FuseCert.relTag_global_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.relTag_global_equivalence

/-- info: 'FuseCert.bug2_no_max_only_retractor' does not depend on any axioms -/
#guard_msgs in
#print axioms FuseCert.bug2_no_max_only_retractor

/-- info: 'FuseCert.adt_layout_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.adt_layout_roundtrip

/-- info: 'FuseCert.adt_layout_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.adt_layout_injective

/-- info: 'FuseCert.adt_rewrite_compose_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.adt_rewrite_compose_sound

/-- info: 'FuseCert.dred_packRelColKey_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.dred_packRelColKey_roundtrip

/-- info: 'FuseCert.dred_packRelColKey_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.dred_packRelColKey_injective

/-- info: 'FuseCert.dred_packOpClassKey_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.dred_packOpClassKey_roundtrip

/-- info: 'FuseCert.dred_pack8x32Key_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.dred_pack8x32Key_roundtrip

/-- info: 'FuseCert.dred_packRelArity_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.dred_packRelArity_roundtrip

/-- info: 'FuseCert.bug3_u32_relid_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.bug3_u32_relid_not_injective

/-- info: 'FuseCert.rw_quotient_raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FuseCert.rw_quotient_raw

/-- info: 'FuseCert.rw_quotient_non_interference' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FuseCert.rw_quotient_non_interference

/-- info: 'FuseCert.rw_quotient_visible_idempotence' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FuseCert.rw_quotient_visible_idempotence

/-- info: 'FuseCert.rw_quotient_visible_commute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FuseCert.rw_quotient_visible_commute

/-- info: 'FuseCert.rw_quotient_trace_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms FuseCert.rw_quotient_trace_sound

/-- info: 'FuseCert.bug4_passes_all_depth1_from_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FuseCert.bug4_passes_all_depth1_from_init

/-- info: 'FuseCert.bug4_no_record_quotient' depends on axioms: [propext] -/
#guard_msgs in
#print axioms FuseCert.bug4_no_record_quotient

/-- info: 'FuseCert.fusecert_bundle_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms FuseCert.fusecert_bundle_sound
