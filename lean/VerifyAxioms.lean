/-
  VerifyAxioms — Exhaustive `#print axioms` audit over 100% of public theorems in `RatchetCert`
  (66/66 theorems) pinned via `#guard_msgs` under `-DwarningAsError=true`.
  Zero `sorryAx`, zero `Classical.choice`, zero `Quot.sound`, zero `Lean.ofReduceBool`,
  zero `Lean.trustCompiler`; axioms strictly subset of `{propext}`.
-/
import RatchetCert

-- Spec.VectorSchema (4)
/-- info: 'RatchetCert.Spec.VectorSchema.golden_vectors_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Spec.VectorSchema.golden_vectors_count
/-- info: 'RatchetCert.Spec.VectorSchema.golden_vectors_balanced' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.Spec.VectorSchema.golden_vectors_balanced
/-- info: 'RatchetCert.Spec.VectorSchema.golden_vectors_self_parity' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.Spec.VectorSchema.golden_vectors_self_parity
/-- info: 'RatchetCert.Spec.VectorSchema.golden_vectors_parity_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Spec.VectorSchema.golden_vectors_parity_count

-- Proofs.PqxdhAndCounters (5)
/-- info: 'RatchetCert.Proofs.PqxdhAndCounters.rc01_pqxdh_hybrid_transcript_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.PqxdhAndCounters.rc01_pqxdh_hybrid_transcript_sound
/-- info: 'RatchetCert.Proofs.PqxdhAndCounters.rc02_u32_chain_increment_no_wrap' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.PqxdhAndCounters.rc02_u32_chain_increment_no_wrap
/-- info: 'RatchetCert.Proofs.PqxdhAndCounters.rc02_monotonic_counter_no_aead_reuse' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.Proofs.PqxdhAndCounters.rc02_monotonic_counter_no_aead_reuse
/-- info: 'RatchetCert.Proofs.PqxdhAndCounters.rc02_counter_order_bool_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.PqxdhAndCounters.rc02_counter_order_bool_sound
/-- info: 'RatchetCert.Proofs.PqxdhAndCounters.p1_all_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.PqxdhAndCounters.p1_all_safe

-- Proofs.SkippedKeysAndErasure (4)
/-- info: 'RatchetCert.Proofs.SkippedKeysAndErasure.rc03_skipped_keys_bounded_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.SkippedKeysAndErasure.rc03_skipped_keys_bounded_sound
/-- info: 'RatchetCert.Proofs.SkippedKeysAndErasure.rc04_key_zeroize_span_disjoint_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.SkippedKeysAndErasure.rc04_key_zeroize_span_disjoint_sound
/-- info: 'RatchetCert.Proofs.SkippedKeysAndErasure.rc04_forward_secrecy_zeroize_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.SkippedKeysAndErasure.rc04_forward_secrecy_zeroize_sound
/-- info: 'RatchetCert.Proofs.SkippedKeysAndErasure.p2_all_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.SkippedKeysAndErasure.p2_all_safe

-- Proofs.PcsAndAdBinding (6)
/-- info: 'RatchetCert.Proofs.PcsAndAdBinding.rc05_pcs_healing_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.PcsAndAdBinding.rc05_pcs_healing_sound
/-- info: 'RatchetCert.Proofs.PcsAndAdBinding.rc05_ratchet_pcs_sys_epoch_mono' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.Proofs.PcsAndAdBinding.rc05_ratchet_pcs_sys_epoch_mono
/-- info: 'RatchetCert.Proofs.PcsAndAdBinding.rc05_reachable_past_comp_implies_healed' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.Proofs.PcsAndAdBinding.rc05_reachable_past_comp_implies_healed
/-- info: 'RatchetCert.Proofs.PcsAndAdBinding.rc06_ad_ciphertext_partition_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.PcsAndAdBinding.rc06_ad_ciphertext_partition_sound
/-- info: 'RatchetCert.Proofs.PcsAndAdBinding.rc06_ad_header_binding_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.PcsAndAdBinding.rc06_ad_header_binding_sound
/-- info: 'RatchetCert.Proofs.PcsAndAdBinding.p3_all_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.PcsAndAdBinding.p3_all_safe

-- Proofs.ConstantTimeAndRollback (8)
/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.ctEqBytesAcc_zero_implies_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.ConstantTimeAndRollback.ctEqBytesAcc_zero_implies_eq
/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.ctEqBytesAcc_refl' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.ConstantTimeAndRollback.ctEqBytesAcc_refl
/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.ctBytesEq_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.ConstantTimeAndRollback.ctBytesEq_iff
/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.isAllZeroBytes_false_exists_nonzero' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.ConstantTimeAndRollback.isAllZeroBytes_false_exists_nonzero
/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.rc07_ct_verify_and_rfc7748_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.ConstantTimeAndRollback.rc07_ct_verify_and_rfc7748_sound
/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.rc08_rollback_and_prev_chain_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.ConstantTimeAndRollback.rc08_rollback_and_prev_chain_sound
/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.rc08_protocol_epoch_no_rollback' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.Proofs.ConstantTimeAndRollback.rc08_protocol_epoch_no_rollback
/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.p4_all_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.ConstantTimeAndRollback.p4_all_safe

-- Proofs.Compositional (6)
/-- info: 'RatchetCert.Proofs.Compositional.rc09_compositional_4pillar_ratchet_cert' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.Compositional.rc09_compositional_4pillar_ratchet_cert
/-- info: 'RatchetCert.Proofs.Compositional.rc10_anti_goodhart_dual_tcb_v180' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.Proofs.Compositional.rc10_anti_goodhart_dual_tcb_v180
/-- info: 'RatchetCert.Proofs.Compositional.rc10_dual_tcb_gaming_witness' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.Proofs.Compositional.rc10_dual_tcb_gaming_witness
/-- info: 'RatchetCert.Proofs.Compositional.p5_certcomb_ct_tag_zip_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.Compositional.p5_certcomb_ct_tag_zip_sound
/-- info: 'RatchetCert.Proofs.Compositional.p5_pairwise_witness_disjoint_slots_10' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.Compositional.p5_pairwise_witness_disjoint_slots_10
/-- info: 'RatchetCert.Proofs.Compositional.p5_ratchet_master_crown' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.Proofs.Compositional.p5_ratchet_master_crown

-- BugInjection.All (33)
/-- info: 'RatchetCert.BugInjection.w1_clean_forall_safe' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w1_clean_forall_safe
/-- info: 'RatchetCert.BugInjection.w1_nonvacuous' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w1_nonvacuous
/-- info: 'RatchetCert.BugInjection.w1_buggy_disproved' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w1_buggy_disproved
/-- info: 'RatchetCert.BugInjection.w2_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w2_clean_forall_safe
/-- info: 'RatchetCert.BugInjection.w2_nonvacuous' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w2_nonvacuous
/-- info: 'RatchetCert.BugInjection.w2_buggy_disproved' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w2_buggy_disproved
/-- info: 'RatchetCert.BugInjection.w3_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w3_clean_forall_safe
/-- info: 'RatchetCert.BugInjection.w3_nonvacuous' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w3_nonvacuous
/-- info: 'RatchetCert.BugInjection.w3_buggy_disproved' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w3_buggy_disproved
/-- info: 'RatchetCert.BugInjection.w4_clean_forall_safe' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w4_clean_forall_safe
/-- info: 'RatchetCert.BugInjection.w4_nonvacuous' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w4_nonvacuous
/-- info: 'RatchetCert.BugInjection.w4_buggy_disproved' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w4_buggy_disproved
/-- info: 'RatchetCert.BugInjection.w5_clean_forall_safe' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w5_clean_forall_safe
/-- info: 'RatchetCert.BugInjection.w5_nonvacuous' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w5_nonvacuous
/-- info: 'RatchetCert.BugInjection.w5_buggy_disproved' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w5_buggy_disproved
/-- info: 'RatchetCert.BugInjection.w6_clean_forall_safe' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w6_clean_forall_safe
/-- info: 'RatchetCert.BugInjection.w6_nonvacuous' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w6_nonvacuous
/-- info: 'RatchetCert.BugInjection.w6_buggy_disproved' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w6_buggy_disproved
/-- info: 'RatchetCert.BugInjection.w7_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w7_clean_forall_safe
/-- info: 'RatchetCert.BugInjection.w7_nonvacuous' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w7_nonvacuous
/-- info: 'RatchetCert.BugInjection.w7_buggy_disproved' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w7_buggy_disproved
/-- info: 'RatchetCert.BugInjection.w8_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w8_clean_forall_safe
/-- info: 'RatchetCert.BugInjection.w8_nonvacuous' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w8_nonvacuous
/-- info: 'RatchetCert.BugInjection.w8_buggy_disproved' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.w8_buggy_disproved
/-- info: 'RatchetCert.BugInjection.m1_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.BugInjection.m1_clean_forall_safe
/-- info: 'RatchetCert.BugInjection.m1_nonvacuous' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.m1_nonvacuous
/-- info: 'RatchetCert.BugInjection.m1_buggy_disproved' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.m1_buggy_disproved
/-- info: 'RatchetCert.BugInjection.m2_clean_forall_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.BugInjection.m2_clean_forall_safe
/-- info: 'RatchetCert.BugInjection.m2_nonvacuous' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.m2_nonvacuous
/-- info: 'RatchetCert.BugInjection.m2_buggy_disproved' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.m2_buggy_disproved
/-- info: 'RatchetCert.BugInjection.rc_all_ten_bug_slots_verified' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.rc_all_ten_bug_slots_verified
/-- info: 'RatchetCert.BugInjection.rc_all_ten_clean_universally_safe' depends on axioms: [propext] -/
#guard_msgs in #print axioms RatchetCert.BugInjection.rc_all_ten_clean_universally_safe
/-- info: 'RatchetCert.BugInjection.rc_all_ten_mutants_disproved' does not depend on any axioms -/
#guard_msgs in #print axioms RatchetCert.BugInjection.rc_all_ten_mutants_disproved
