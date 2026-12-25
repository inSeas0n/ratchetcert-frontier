/-
  Challenge — Palomar Minimal-Import Headline Challenge Contract for `#96 RatchetCert-Frontier`.
  Every anonymous `example` mirrors a headline theorem from `RatchetCert.Proofs.*`,
  `RatchetCert.Spec.VectorSchema`, and `RatchetCert.BugInjection.All`, pinned 1:1 to
  `comparator.json` and `comparator/ratchet.json` (42 headline theorems across P1-P5, W1-W8, M1-M2).
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
-/
import RatchetCert

open RatchetCert.Spec
open RatchetCert.Spec.PqxdhAndCounters
open RatchetCert.Spec.SkippedKeysAndErasure
open RatchetCert.Spec.PcsAndAdBinding
open RatchetCert.Spec.ConstantTimeAndRollback
open RatchetCert.Proofs.PqxdhAndCounters
open RatchetCert.Proofs.SkippedKeysAndErasure
open RatchetCert.Proofs.PcsAndAdBinding
open RatchetCert.Proofs.ConstantTimeAndRollback
open RatchetCert.Proofs.Compositional
open RatchetCert.BugInjection

-- 11 Anonymous challenge examples pinning RC01-RC10 + 10/10 universal clean & mutant disproofs.
example (dhNz kemNz trBound domValid : Bool) (dhBytes kemBytes : Nat)
    (h : rc01CheckPqxdh dhNz kemNz trBound domValid dhBytes kemBytes = true) :
    Rc01PqxdhHybridSpec (dhNz = true) (kemNz = true) (trBound = true) (domValid = true)
      dhBytes kemBytes :=
  rc01_pqxdh_hybrid_transcript_sound dhNz kemNz trBound domValid dhBytes kemBytes h

example (e1 n1 e2 n2 : Nat) : Rc02NoAeadNonceReuseSpec e1 n1 e2 n2 :=
  rc02_monotonic_counter_no_aead_reuse e1 n1 e2 n2

example (nr msgN stored : Nat) (replayed : Bool)
    (h : rc03CheckSkippedKeys nr msgN stored replayed = true) :
    Rc03SkippedKeyBoundSpec nr msgN stored replayed :=
  rc03_skipped_keys_bounded_sound nr msgN stored replayed h

example (targetStep compStep : Nat) (ckErased mkErased noSpill : Bool)
    (h : rc04CheckForwardErasure targetStep compStep ckErased mkErased noSpill = true) :
    Rc04ForwardSecrecyEraseSpec targetStep compStep ckErased mkErased noSpill :=
  rc04_forward_secrecy_zeroize_sound targetStep compStep ckErased mkErased noSpill h

example (compEpoch healEpoch evalEpoch : Nat) (ephFresh dhValid rkRekeyed : Bool)
    (h : rc05CheckPcsHealing compEpoch healEpoch evalEpoch ephFresh dhValid rkRekeyed = true) :
    Rc05PcsHealingSpec compEpoch healEpoch evalEpoch ephFresh dhValid rkRekeyed :=
  rc05_pcs_healing_sound compEpoch healEpoch evalEpoch ephFresh dhValid rkRekeyed h

example (ikA ikB hdrDh hdrPn hdrN tagOk : Bool) (ctLen : Nat)
    (h : rc06CheckAdBinding ikA ikB hdrDh hdrPn hdrN tagOk ctLen = true) :
    Rc06AdHeaderBindingSpec ikA ikB hdrDh hdrPn hdrN tagOk ctLen :=
  rc06_ad_header_binding_sound ikA ikB hdrDh hdrPn hdrN tagOk ctLen h

example (ctCmp : Bool) (secBranches : Nat) (dhZero dhSmall : Bool) (tagBytes : Nat)
    (h : rc07CheckCtAndDh ctCmp secBranches dhZero dhSmall tagBytes = true) :
    Rc07CtAndRfc7748Spec ctCmp secBranches dhZero dhSmall tagBytes :=
  rc07_ct_verify_and_rfc7748_sound ctCmp secBranches dhZero dhSmall tagBytes h

example (curGen hdrGen prevNr pn stored : Nat)
    (h : rc08CheckRollbackAndPrevChain curGen hdrGen prevNr pn stored = true) :
    Rc08RollbackAndPrevChainSpec curGen hdrGen prevNr pn stored :=
  rc08_rollback_and_prev_chain_sound curGen hdrGen prevNr pn stored h

example (tier1 ownedTotal : Nat) :
    Rc10DualTcbDominanceSpec tier1 ownedTotal VENDOR_CORE_V180_CODE_LOC :=
  rc10_anti_goodhart_dual_tcb_v180 tier1 ownedTotal

example :
    (∀ p, w1CleanSafe p = true) ∧
    (∀ n1, w2CleanSafe n1 = true) ∧
    (∀ msgN, w3CleanSafe msgN = true) ∧
    (∀ p, w4CleanSafe p = true) ∧
    (∀ p, w5CleanSafe p = true) ∧
    (∀ p, w6CleanSafe p = true) ∧
    (∀ sb, w7CleanSafe sb = true) ∧
    (∀ hg, w8CleanSafe hg = true) ∧
    (∀ st, m1CleanSafe st = true) ∧
    (∀ hg, m2CleanSafe hg = true) :=
  rc_all_ten_clean_universally_safe

example :
    ¬ (∀ p, w1BuggySafe p = true) ∧
    ¬ (∀ n1, w2BuggySafe n1 = true) ∧
    ¬ (∀ msgN, w3BuggySafe msgN = true) ∧
    ¬ (∀ p, w4BuggySafe p = true) ∧
    ¬ (∀ p, w5BuggySafe p = true) ∧
    ¬ (∀ p, w6BuggySafe p = true) ∧
    ¬ (∀ sb, w7BuggySafe sb = true) ∧
    ¬ (∀ hg, w8BuggySafe hg = true) ∧
    ¬ (∀ st, m1BuggySafe st = true) ∧
    ¬ (∀ hg, m2BuggySafe hg = true) :=
  rc_all_ten_mutants_disproved

-- 42 Palomar Headline Axiom Pins (1:1 with comparator.json & comparator/ratchet.json)
/-- info: 'RatchetCert.Proofs.PqxdhAndCounters.rc01_pqxdh_hybrid_transcript_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.PqxdhAndCounters.rc01_pqxdh_hybrid_transcript_sound

/-- info: 'RatchetCert.Proofs.PqxdhAndCounters.rc02_u32_chain_increment_no_wrap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.PqxdhAndCounters.rc02_u32_chain_increment_no_wrap

/-- info: 'RatchetCert.Proofs.PqxdhAndCounters.rc02_monotonic_counter_no_aead_reuse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.PqxdhAndCounters.rc02_monotonic_counter_no_aead_reuse

/-- info: 'RatchetCert.Proofs.PqxdhAndCounters.rc02_counter_order_bool_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.PqxdhAndCounters.rc02_counter_order_bool_sound

/-- info: 'RatchetCert.Proofs.PqxdhAndCounters.p1_all_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.PqxdhAndCounters.p1_all_safe

/-- info: 'RatchetCert.Proofs.SkippedKeysAndErasure.rc03_skipped_keys_bounded_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.SkippedKeysAndErasure.rc03_skipped_keys_bounded_sound

/-- info: 'RatchetCert.Proofs.SkippedKeysAndErasure.rc04_key_zeroize_span_disjoint_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.SkippedKeysAndErasure.rc04_key_zeroize_span_disjoint_sound

/-- info: 'RatchetCert.Proofs.SkippedKeysAndErasure.rc04_forward_secrecy_zeroize_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.SkippedKeysAndErasure.rc04_forward_secrecy_zeroize_sound

/-- info: 'RatchetCert.Proofs.SkippedKeysAndErasure.p2_all_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.SkippedKeysAndErasure.p2_all_safe

/-- info: 'RatchetCert.Proofs.PcsAndAdBinding.rc05_pcs_healing_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.PcsAndAdBinding.rc05_pcs_healing_sound

/-- info: 'RatchetCert.Proofs.PcsAndAdBinding.rc05_ratchet_pcs_sys_epoch_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.PcsAndAdBinding.rc05_ratchet_pcs_sys_epoch_mono

/-- info: 'RatchetCert.Proofs.PcsAndAdBinding.rc05_reachable_past_comp_implies_healed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.PcsAndAdBinding.rc05_reachable_past_comp_implies_healed

/-- info: 'RatchetCert.Proofs.PcsAndAdBinding.rc06_ad_ciphertext_partition_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.PcsAndAdBinding.rc06_ad_ciphertext_partition_sound

/-- info: 'RatchetCert.Proofs.PcsAndAdBinding.rc06_ad_header_binding_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.PcsAndAdBinding.rc06_ad_header_binding_sound

/-- info: 'RatchetCert.Proofs.PcsAndAdBinding.p3_all_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.PcsAndAdBinding.p3_all_safe

/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.ctEqBytesAcc_zero_implies_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.ConstantTimeAndRollback.ctEqBytesAcc_zero_implies_eq

/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.ctEqBytesAcc_refl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.ConstantTimeAndRollback.ctEqBytesAcc_refl

/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.ctBytesEq_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.ConstantTimeAndRollback.ctBytesEq_iff

/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.isAllZeroBytes_false_exists_nonzero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.ConstantTimeAndRollback.isAllZeroBytes_false_exists_nonzero

/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.rc07_ct_verify_and_rfc7748_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.ConstantTimeAndRollback.rc07_ct_verify_and_rfc7748_sound

/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.rc08_rollback_and_prev_chain_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.ConstantTimeAndRollback.rc08_rollback_and_prev_chain_sound

/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.rc08_protocol_epoch_no_rollback' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.ConstantTimeAndRollback.rc08_protocol_epoch_no_rollback

/-- info: 'RatchetCert.Proofs.ConstantTimeAndRollback.p4_all_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.ConstantTimeAndRollback.p4_all_safe

/-- info: 'RatchetCert.Proofs.Compositional.rc09_compositional_4pillar_ratchet_cert' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.Compositional.rc09_compositional_4pillar_ratchet_cert

/-- info: 'RatchetCert.Proofs.Compositional.rc10_anti_goodhart_dual_tcb_v180' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.Compositional.rc10_anti_goodhart_dual_tcb_v180

/-- info: 'RatchetCert.Proofs.Compositional.rc10_dual_tcb_gaming_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.Compositional.rc10_dual_tcb_gaming_witness

/-- info: 'RatchetCert.Proofs.Compositional.p5_certcomb_ct_tag_zip_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.Compositional.p5_certcomb_ct_tag_zip_sound

/-- info: 'RatchetCert.Proofs.Compositional.p5_pairwise_witness_disjoint_slots_10' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.Compositional.p5_pairwise_witness_disjoint_slots_10

/-- info: 'RatchetCert.Proofs.Compositional.p5_ratchet_master_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Proofs.Compositional.p5_ratchet_master_crown

/-- info: 'RatchetCert.Spec.VectorSchema.golden_vectors_self_parity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.Spec.VectorSchema.golden_vectors_self_parity

/-- info: 'RatchetCert.BugInjection.rc_all_ten_bug_slots_verified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.BugInjection.rc_all_ten_bug_slots_verified

/-- info: 'RatchetCert.BugInjection.rc_all_ten_clean_universally_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.BugInjection.rc_all_ten_clean_universally_safe

/-- info: 'RatchetCert.BugInjection.w1_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.BugInjection.w1_buggy_disproved

/-- info: 'RatchetCert.BugInjection.w2_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.BugInjection.w2_buggy_disproved

/-- info: 'RatchetCert.BugInjection.w3_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.BugInjection.w3_buggy_disproved

/-- info: 'RatchetCert.BugInjection.w4_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.BugInjection.w4_buggy_disproved

/-- info: 'RatchetCert.BugInjection.w5_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.BugInjection.w5_buggy_disproved

/-- info: 'RatchetCert.BugInjection.w6_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.BugInjection.w6_buggy_disproved

/-- info: 'RatchetCert.BugInjection.w7_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.BugInjection.w7_buggy_disproved

/-- info: 'RatchetCert.BugInjection.w8_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.BugInjection.w8_buggy_disproved

/-- info: 'RatchetCert.BugInjection.m1_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.BugInjection.m1_buggy_disproved

/-- info: 'RatchetCert.BugInjection.m2_buggy_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms RatchetCert.BugInjection.m2_buggy_disproved
