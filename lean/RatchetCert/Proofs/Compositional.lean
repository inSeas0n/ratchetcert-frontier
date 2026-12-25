/-
  RatchetCert.Proofs.Compositional — Pillar P5 Proofs: 4-Pillar End-to-End Compositional
  Ratchet Certificate (RC09), Anti-Goodhart Dual-TCB Dominance for ConstellationCore v1.8.0
  (RC10), `ConstellationCore.CertComb.checkAllZip_sound` AEAD Tag Verification,
  `ConstellationCore.PairwiseWitness.checkAllNatPairs_sound` 10-Slot Disjointness, and
  Master Crown Theorem.
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import RatchetCert.Spec.SecuritySpec
import RatchetCert.Spec.PqxdhAndCounters
import RatchetCert.Spec.SkippedKeysAndErasure
import RatchetCert.Spec.PcsAndAdBinding
import RatchetCert.Spec.ConstantTimeAndRollback
import RatchetCert.Proofs.PqxdhAndCounters
import RatchetCert.Proofs.SkippedKeysAndErasure
import RatchetCert.Proofs.PcsAndAdBinding
import RatchetCert.Proofs.ConstantTimeAndRollback
import RatchetCert.BugInjection.All

namespace RatchetCert.Proofs.Compositional

open ConstellationCore.BugCert
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness
open RatchetCert.Spec
open RatchetCert.Spec.PqxdhAndCounters
open RatchetCert.Spec.SkippedKeysAndErasure
open RatchetCert.Spec.PcsAndAdBinding
open RatchetCert.Spec.ConstantTimeAndRollback
open RatchetCert.Proofs.PqxdhAndCounters
open RatchetCert.Proofs.SkippedKeysAndErasure
open RatchetCert.Proofs.PcsAndAdBinding
open RatchetCert.Proofs.ConstantTimeAndRollback
open RatchetCert.BugInjection

/-- Exact stripped code LOC of vendored `ConstellationCoreSingle.lean` v1.8.0 (6,392 raw lines). -/
def VENDOR_CORE_V180_CODE_LOC : Nat := 5169

/-- RC09 Theorem: End-to-end 4-pillar compositional Signal PQXDH + Double-Ratchet + Zeroize certificate. -/
theorem rc09_compositional_4pillar_ratchet_cert
    (dhNz kemNz trBound domValid : Bool) (dhBytes kemBytes e1 n1 e2 n2 : Nat)
    (nr msgN stored targetStep compStep : Nat) (replayed ckErased mkErased noSpill : Bool)
    (compEpoch healEpoch evalEpoch ctLen : Nat)
    (ephFresh dhValid rkRekeyed ikA ikB hdrDh hdrPn hdrN tagOk : Bool)
    (ctCmp dhZero dhSmall : Bool) (secBranches tagBytes curGen hdrGen prevNr pn stored2 : Nat)
    (h1 : rc01CheckPqxdh dhNz kemNz trBound domValid dhBytes kemBytes = true)
    (h2 : rc02CheckCounterOrder e1 n1 e2 n2 = true)
    (h3 : rc03CheckSkippedKeys nr msgN stored replayed = true)
    (h4 : rc04CheckForwardErasure targetStep compStep ckErased mkErased noSpill = true)
    (h5 : rc05CheckPcsHealing compEpoch healEpoch evalEpoch ephFresh dhValid rkRekeyed = true)
    (h6 : rc06CheckAdBinding ikA ikB hdrDh hdrPn hdrN tagOk ctLen = true)
    (h7 : rc07CheckCtAndDh ctCmp secBranches dhZero dhSmall tagBytes = true)
    (h8 : rc08CheckRollbackAndPrevChain curGen hdrGen prevNr pn stored2 = true) :
    Rc09CompositionalSafeSpec
      (Rc01PqxdhHybridSpec (dhNz = true) (kemNz = true) (trBound = true) (domValid = true)
         dhBytes kemBytes ∧
       n1 < MAX_CHAIN_MSG ∧ n2 ≤ MAX_CHAIN_MSG ∧ ¬ (e1 = e2 ∧ n1 = n2))
      (Rc03SkippedKeyBoundSpec nr msgN stored replayed ∧
       Rc04ForwardSecrecyEraseSpec targetStep compStep ckErased mkErased noSpill)
      (Rc05PcsHealingSpec compEpoch healEpoch evalEpoch ephFresh dhValid rkRekeyed ∧
       Rc06AdHeaderBindingSpec ikA ikB hdrDh hdrPn hdrN tagOk ctLen)
      (Rc07CtAndRfc7748Spec ctCmp secBranches dhZero dhSmall tagBytes ∧
       Rc08RollbackAndPrevChainSpec curGen hdrGen prevNr pn stored2) :=
  ⟨p1_all_safe dhNz kemNz trBound domValid dhBytes kemBytes e1 n1 e2 n2 h1 h2,
   p2_all_safe nr msgN stored targetStep compStep replayed ckErased mkErased noSpill h3 h4,
   p3_all_safe compEpoch healEpoch evalEpoch ctLen ephFresh dhValid rkRekeyed
     ikA ikB hdrDh hdrPn hdrN tagOk h5 h6,
   p4_all_safe ctCmp dhZero dhSmall secBranches tagBytes curGen hdrGen prevNr pn stored2 h7 h8⟩

/-- RC10 Theorem: Anti-Goodhart Dual-TCB Dominance. Any repo satisfying the stricter
    project-owned Tier-1 budget (`<= 5%` excluding vendored `ConstellationCore v1.8.0`)
    necessarily satisfies the inclusive `<= 5%` budget (`ownedTotal + vendorLoc`). -/
theorem rc10_anti_goodhart_dual_tcb_v180 (tier1 ownedTotal : Nat) :
    Rc10DualTcbDominanceSpec tier1 ownedTotal VENDOR_CORE_V180_CODE_LOC := by
  intro hOwned
  exact Nat.le_trans hOwned (Nat.le_add_right ownedTotal VENDOR_CORE_V180_CODE_LOC)

/-- Anti-Goodhart Gaming Counterexample Witness: a repo with `tier1 = 100` and `ownedTotal = 1000`
    (`10.0%` project-owned, VIOLATING the `5%` budget) would falsely appear `< 5%` (`1.62%`)
    if the `5,169`-LOC vendored `ConstellationCore v1.8.0` were included in the denominator. -/
theorem rc10_dual_tcb_gaming_witness :
    ∃ (tier1 ownedTotal : Nat),
      tier1 * 20 > ownedTotal ∧ tier1 * 20 ≤ ownedTotal + VENDOR_CORE_V180_CODE_LOC :=
  ⟨100, 1000, by decide, by decide⟩

/-- `CertComb.checkAllZip_sound` proof: zip-comparing expected vs. observed AEAD tag bytes
    guarantees equal lengths and bytewise equality at every index. -/
theorem p5_certcomb_ct_tag_zip_sound (expected actual : List Nat)
    (h : checkAllZip (fun a b => decide (a = b)) expected actual = true) :
    expected.length = actual.length ∧
    ∀ (i : Nat) (hx : i < expected.length) (hy : i < actual.length),
      expected[i] = actual[i] := by
  have hzip := checkAllZip_sound (fun a b => decide (a = b)) expected actual h
  refine ⟨hzip.1, ?_⟩
  intro i hx hy
  exact decide_eq_true_iff.mp (hzip.2 i hx hy)

/-- The 10 canonical bug/mutant slot identifiers (`1..8` = `W1..W8`, `9..10` = `M1..M2`). -/
def rcTenSlotIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- `PairwiseWitness.checkAllNatPairs_sound` proof: all 10 bug/mutant witness slot IDs
    are pairwise strictly distinct (`i < j -> slotIds[i] != slotIds[j]`). -/
theorem p5_pairwise_witness_disjoint_slots_10 :
    ∀ (i j : Nat) (hi : i < rcTenSlotIds.length) (hj : j < rcTenSlotIds.length),
      i < j → rcTenSlotIds[i] ≠ rcTenSlotIds[j] := by
  have hcheck : checkAllNatPairs (fun a b => decide (a ≠ b)) rcTenSlotIds = true := rfl
  have hsound := checkAllNatPairs_sound (fun a b => decide (a ≠ b)) rcTenSlotIds hcheck
  intro i j hi hj hij
  exact decide_eq_true_iff.mp (hsound i j hi hj hij)

/-- Master Crown Theorem: packages 4-pillar compositional safety (RC09), Anti-Goodhart Dual-TCB
    dominance for `ConstellationCore v1.8.0` (RC10), 10/10 pairwise-disjoint bug-injection slots,
    10/10 universal clean-safety proofs, and 10/10 constructive `BugCert` mutant disproofs. -/
theorem p5_ratchet_master_crown
    (dhNz kemNz trBound domValid : Bool) (dhBytes kemBytes e1 n1 e2 n2 : Nat)
    (nr msgN stored targetStep compStep : Nat) (replayed ckErased mkErased noSpill : Bool)
    (compEpoch healEpoch evalEpoch ctLen : Nat)
    (ephFresh dhValid rkRekeyed ikA ikB hdrDh hdrPn hdrN tagOk : Bool)
    (ctCmp dhZero dhSmall : Bool) (secBranches tagBytes curGen hdrGen prevNr pn stored2 : Nat)
    (tier1 ownedTotal : Nat)
    (h1 : rc01CheckPqxdh dhNz kemNz trBound domValid dhBytes kemBytes = true)
    (h2 : rc02CheckCounterOrder e1 n1 e2 n2 = true)
    (h3 : rc03CheckSkippedKeys nr msgN stored replayed = true)
    (h4 : rc04CheckForwardErasure targetStep compStep ckErased mkErased noSpill = true)
    (h5 : rc05CheckPcsHealing compEpoch healEpoch evalEpoch ephFresh dhValid rkRekeyed = true)
    (h6 : rc06CheckAdBinding ikA ikB hdrDh hdrPn hdrN tagOk ctLen = true)
    (h7 : rc07CheckCtAndDh ctCmp secBranches dhZero dhSmall tagBytes = true)
    (h8 : rc08CheckRollbackAndPrevChain curGen hdrGen prevNr pn stored2 = true) :
    Rc09CompositionalSafeSpec
      (Rc01PqxdhHybridSpec (dhNz = true) (kemNz = true) (trBound = true) (domValid = true)
         dhBytes kemBytes ∧
       n1 < MAX_CHAIN_MSG ∧ n2 ≤ MAX_CHAIN_MSG ∧ ¬ (e1 = e2 ∧ n1 = n2))
      (Rc03SkippedKeyBoundSpec nr msgN stored replayed ∧
       Rc04ForwardSecrecyEraseSpec targetStep compStep ckErased mkErased noSpill)
      (Rc05PcsHealingSpec compEpoch healEpoch evalEpoch ephFresh dhValid rkRekeyed ∧
       Rc06AdHeaderBindingSpec ikA ikB hdrDh hdrPn hdrN tagOk ctLen)
      (Rc07CtAndRfc7748Spec ctCmp secBranches dhZero dhSmall tagBytes ∧
       Rc08RollbackAndPrevChainSpec curGen hdrGen prevNr pn stored2) ∧
    Rc10DualTcbDominanceSpec tier1 ownedTotal VENDOR_CORE_V180_CODE_LOC ∧
    allSlotsPass rcBugSlotSummaries = true ∧
    (¬ (∀ p, w1BuggySafe p = true) ∧
     ¬ (∀ n1, w2BuggySafe n1 = true) ∧
     ¬ (∀ msgN, w3BuggySafe msgN = true) ∧
     ¬ (∀ p, w4BuggySafe p = true) ∧
     ¬ (∀ p, w5BuggySafe p = true) ∧
     ¬ (∀ p, w6BuggySafe p = true) ∧
     ¬ (∀ sb, w7BuggySafe sb = true) ∧
     ¬ (∀ hg, w8BuggySafe hg = true) ∧
     ¬ (∀ st, m1BuggySafe st = true) ∧
     ¬ (∀ hg, m2BuggySafe hg = true)) :=
  ⟨rc09_compositional_4pillar_ratchet_cert
     dhNz kemNz trBound domValid dhBytes kemBytes e1 n1 e2 n2
     nr msgN stored targetStep compStep replayed ckErased mkErased noSpill
     compEpoch healEpoch evalEpoch ctLen ephFresh dhValid rkRekeyed
     ikA ikB hdrDh hdrPn hdrN tagOk
     ctCmp dhZero dhSmall secBranches tagBytes curGen hdrGen prevNr pn stored2
     h1 h2 h3 h4 h5 h6 h7 h8,
   rc10_anti_goodhart_dual_tcb_v180 tier1 ownedTotal,
   rc_all_ten_bug_slots_verified,
   rc_all_ten_mutants_disproved⟩

end RatchetCert.Proofs.Compositional
