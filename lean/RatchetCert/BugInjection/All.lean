/-
  RatchetCert.BugInjection.All — 10/10 Guarded Universal Clean-Safety Proofs,
  Constructive Adversarial Attack & Mutant Disproofs (W1-W8 + M1-M2), and Non-Vacuity
  Separations via `ConstellationCore.BugCert`.
  Every slot proves BOTH `∀ x, cleanSafe x = true` (clean universally enforces the
  guarded security invariant on unsafe inputs) AND `¬ (∀ x, buggySafe x = true)`
  (buggy mutant refuted at its concrete witness) plus `cleanSafe ≠ buggySafe`.
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, 0 sorry).
-/
import Vendor.ConstellationCoreSingle
import RatchetCert.Spec.PqxdhAndCounters
import RatchetCert.Spec.SkippedKeysAndErasure
import RatchetCert.Spec.PcsAndAdBinding
import RatchetCert.Spec.ConstantTimeAndRollback

namespace RatchetCert.BugInjection

open ConstellationCore.CryptoPrim
open ConstellationCore.CertComb
open ConstellationCore.BugCert
open RatchetCert.Spec.PqxdhAndCounters
open RatchetCert.Spec.SkippedKeysAndErasure
open RatchetCert.Spec.PcsAndAdBinding
open RatchetCert.Spec.ConstantTimeAndRollback

/-! ### W1: Classical-only PQXDH downgrade (missing PQKEM or transcript binding) -/
def w1CleanSafe (p : Bool × Bool) : Bool :=
  if !(p.1 && p.2) then !(rc01CheckPqxdh true p.1 p.2 true 128 32) else true

def w1BuggySafe (p : Bool × Bool) : Bool :=
  if !(p.1 && p.2) then !(rc01CheckPqxdhBuggy true p.1 p.2 true 128 32) else true

def w1Witness : Bool × Bool := (false, false)

theorem w1_clean_forall_safe : ∀ p, w1CleanSafe p = true := by
  intro p
  cases p with
  | mk a b => cases a <;> cases b <;> rfl

private theorem w1_clean_safe : w1CleanSafe w1Witness = true := rfl
private theorem w1_buggy_unsafe : w1BuggySafe w1Witness = false := rfl
theorem w1_nonvacuous : w1CleanSafe ≠ w1BuggySafe :=
  clean_ne_buggy_of_bool_witness w1CleanSafe w1BuggySafe w1Witness w1_clean_safe w1_buggy_unsafe
theorem w1_buggy_disproved : ¬ (∀ p, w1BuggySafe p = true) :=
  disproof_forall_bool w1BuggySafe w1Witness w1_buggy_unsafe

/-! ### W2: 32-bit unsigned chain counter wraparound (`n1 = 2^32 - 1 -> n2 = 0`) -/
def w2CleanSafe (n1 : Nat) : Bool :=
  if decide (MAX_CHAIN_MSG ≤ n1) then !(rc02CheckCounterOrder 0 n1 0 ((n1 + 1) % POW32)) else true

def w2BuggySafe (n1 : Nat) : Bool :=
  if decide (MAX_CHAIN_MSG ≤ n1) then !(rc02CheckCounterOrderBuggy 0 n1 0 ((n1 + 1) % POW32)) else true

def w2Witness : Nat := MAX_CHAIN_MSG

theorem w2_clean_forall_safe : ∀ n1, w2CleanSafe n1 = true := by
  intro n1
  unfold w2CleanSafe
  cases hge : decide (MAX_CHAIN_MSG ≤ n1) with
  | false => rfl
  | true =>
    have hMax : MAX_CHAIN_MSG ≤ n1 := decide_eq_true_iff.mp hge
    have hLtFalse : decide (n1 < MAX_CHAIN_MSG) = false :=
      bool_eq_false_of_not_true fun hlt => Nat.not_lt_of_ge hMax (decide_eq_true_iff.mp hlt)
    unfold rc02CheckCounterOrder
    rw [hLtFalse]
    rfl

private theorem w2_clean_safe : w2CleanSafe w2Witness = true := rfl
private theorem w2_buggy_unsafe : w2BuggySafe w2Witness = false := rfl
theorem w2_nonvacuous : w2CleanSafe ≠ w2BuggySafe :=
  clean_ne_buggy_of_bool_witness w2CleanSafe w2BuggySafe w2Witness w2_clean_safe w2_buggy_unsafe
theorem w2_buggy_disproved : ¬ (∀ n1, w2BuggySafe n1 = true) :=
  disproof_forall_bool w2BuggySafe w2Witness w2_buggy_unsafe

/-! ### W3: Unbounded header jump (`msgN > MAX_SKIP = 1000`, isolated from replay/stored caps) -/
def w3CleanSafe (msgN : Nat) : Bool :=
  if decide (MAX_SKIP < msgN) then !(rc03CheckSkippedKeys 0 msgN 0 false) else true

def w3BuggySafe (msgN : Nat) : Bool :=
  if decide (MAX_SKIP < msgN) then !(rc03CheckSkippedKeysBuggy 0 msgN 0 false) else true

def w3Witness : Nat := 50000

theorem w3_clean_forall_safe : ∀ msgN, w3CleanSafe msgN = true := by
  intro msgN
  unfold w3CleanSafe
  cases hgt : decide (MAX_SKIP < msgN) with
  | false => rfl
  | true =>
    have hOver : MAX_SKIP < msgN := decide_eq_true_iff.mp hgt
    have hLeFalse : decide (msgN - 0 ≤ MAX_SKIP) = false :=
      bool_eq_false_of_not_true fun hle => Nat.not_lt_of_ge (decide_eq_true_iff.mp hle) hOver
    unfold rc03CheckSkippedKeys
    rw [hLeFalse]
    cases decide (0 ≤ msgN) <;> rfl

private theorem w3_clean_safe : w3CleanSafe w3Witness = true := rfl
private theorem w3_buggy_unsafe : w3BuggySafe w3Witness = false := rfl
theorem w3_nonvacuous : w3CleanSafe ≠ w3BuggySafe :=
  clean_ne_buggy_of_bool_witness w3CleanSafe w3BuggySafe w3Witness w3_clean_safe w3_buggy_unsafe
theorem w3_buggy_disproved : ¬ (∀ msgN, w3BuggySafe msgN = true) :=
  disproof_forall_bool w3BuggySafe w3Witness w3_buggy_unsafe

/-! ### W4: Dead-store eliminated message-key erasure (`mkErased = false` or `noSpill = false`) -/
def w4CleanSafe (p : Bool × Bool) : Bool :=
  if !(p.1 && p.2) then !(rc04CheckForwardErasure 5 10 true p.1 p.2) else true

def w4BuggySafe (p : Bool × Bool) : Bool :=
  if !(p.1 && p.2) then !(rc04CheckForwardErasureBuggy 5 10 true p.1 p.2) else true

def w4Witness : Bool × Bool := (false, false)

theorem w4_clean_forall_safe : ∀ p, w4CleanSafe p = true := by
  intro p
  cases p with
  | mk a b => cases a <;> cases b <;> rfl

private theorem w4_clean_safe : w4CleanSafe w4Witness = true := rfl
private theorem w4_buggy_unsafe : w4BuggySafe w4Witness = false := rfl
theorem w4_nonvacuous : w4CleanSafe ≠ w4BuggySafe :=
  clean_ne_buggy_of_bool_witness w4CleanSafe w4BuggySafe w4Witness w4_clean_safe w4_buggy_unsafe
theorem w4_buggy_disproved : ¬ (∀ p, w4BuggySafe p = true) :=
  disproof_forall_bool w4BuggySafe w4Witness w4_buggy_unsafe

/-! ### W5: Stalled PCS (valid epoch window `2 < 3 <= 5` but missing fresh ephemeral DH or RK rekey) -/
def w5CleanSafe (p : Bool × Bool) : Bool :=
  if !(p.1 && p.2) then !(rc05CheckPcsHealing 2 3 5 p.1 true p.2) else true

def w5BuggySafe (p : Bool × Bool) : Bool :=
  if !(p.1 && p.2) then !(rc05CheckPcsHealingBuggy 2 3 5 p.1 true p.2) else true

def w5Witness : Bool × Bool := (false, false)

theorem w5_clean_forall_safe : ∀ p, w5CleanSafe p = true := by
  intro p
  cases p with
  | mk a b => cases a <;> cases b <;> rfl

private theorem w5_clean_safe : w5CleanSafe w5Witness = true := rfl
private theorem w5_buggy_unsafe : w5BuggySafe w5Witness = false := rfl
theorem w5_nonvacuous : w5CleanSafe ≠ w5BuggySafe :=
  clean_ne_buggy_of_bool_witness w5CleanSafe w5BuggySafe w5Witness w5_clean_safe w5_buggy_unsafe
theorem w5_buggy_disproved : ¬ (∀ p, w5BuggySafe p = true) :=
  disproof_forall_bool w5BuggySafe w5Witness w5_buggy_unsafe

/-! ### W6: Cross-session AD / header splice (`hdrDh = false` or `hdrN = false`, `ctLen = 48`) -/
def w6CleanSafe (p : Bool × Bool) : Bool :=
  if !(p.1 && p.2) then !(rc06CheckAdBinding true true p.1 true p.2 true 48) else true

def w6BuggySafe (p : Bool × Bool) : Bool :=
  if !(p.1 && p.2) then !(rc06CheckAdBindingBuggy true true p.1 true p.2 true 48) else true

def w6Witness : Bool × Bool := (false, false)

theorem w6_clean_forall_safe : ∀ p, w6CleanSafe p = true := by
  intro p
  cases p with
  | mk a b => cases a <;> cases b <;> rfl

private theorem w6_clean_safe : w6CleanSafe w6Witness = true := rfl
private theorem w6_buggy_unsafe : w6BuggySafe w6Witness = false := rfl
theorem w6_nonvacuous : w6CleanSafe ≠ w6BuggySafe :=
  clean_ne_buggy_of_bool_witness w6CleanSafe w6BuggySafe w6Witness w6_clean_safe w6_buggy_unsafe
theorem w6_buggy_disproved : ¬ (∀ p, w6BuggySafe p = true) :=
  disproof_forall_bool w6BuggySafe w6Witness w6_buggy_unsafe

/-! ### W7: Secret-dependent timing branch (`secBranches > 0`, isolated with clean tag/DH) -/
def w7CleanSafe (secBranches : Nat) : Bool :=
  if decide (0 < secBranches) then !(rc07CheckCtAndDh true secBranches false false 16) else true

def w7BuggySafe (secBranches : Nat) : Bool :=
  if decide (0 < secBranches) then !(rc07CheckCtAndDhBuggy true secBranches false false 16) else true

def w7Witness : Nat := 1

theorem w7_clean_forall_safe : ∀ sb, w7CleanSafe sb = true := by
  intro sb
  unfold w7CleanSafe
  cases hgt : decide (0 < sb) with
  | false => rfl
  | true =>
    have hPos : 0 < sb := decide_eq_true_iff.mp hgt
    have hEq0False : decide (sb = 0) = false :=
      bool_eq_false_of_not_true fun h0 => by
        have hEq : sb = 0 := decide_eq_true_iff.mp h0
        rw [hEq] at hPos
        exact Nat.not_lt_zero 0 hPos
    unfold rc07CheckCtAndDh
    rw [hEq0False]
    rfl

private theorem w7_clean_safe : w7CleanSafe w7Witness = true := rfl
private theorem w7_buggy_unsafe : w7BuggySafe w7Witness = false := rfl
theorem w7_nonvacuous : w7CleanSafe ≠ w7BuggySafe :=
  clean_ne_buggy_of_bool_witness w7CleanSafe w7BuggySafe w7Witness w7_clean_safe w7_buggy_unsafe
theorem w7_buggy_disproved : ¬ (∀ sb, w7BuggySafe sb = true) :=
  disproof_forall_bool w7BuggySafe w7Witness w7_buggy_unsafe

/-! ### W8: Cross-epoch DH rollback (`hdrGen = 4 < curGen = 5`) & forged `prev_chain_len = 99999` -/
def w8CleanSafe (hdrGen : Nat) : Bool :=
  if decide (hdrGen ≠ 6) then !(rc08CheckRollbackAndPrevChain 5 hdrGen 0 99999 100) else true

def w8BuggySafe (hdrGen : Nat) : Bool :=
  if decide (hdrGen ≠ 6) then !(rc08CheckRollbackAndPrevChainBuggy 5 hdrGen 0 99999 100) else true

def w8Witness : Nat := 4

theorem w8_clean_forall_safe : ∀ hg, w8CleanSafe hg = true := by
  intro hg
  unfold w8CleanSafe
  cases hne : decide (hg ≠ 6) with
  | false => rfl
  | true =>
    have hneq : hg ≠ 6 := decide_eq_true_iff.mp hne
    have heqFalse : decide (hg = 5 + 1) = false :=
      bool_eq_false_of_not_true fun heq => hneq (decide_eq_true_iff.mp heq)
    unfold rc08CheckRollbackAndPrevChain
    rw [heqFalse]
    rfl

private theorem w8_clean_safe : w8CleanSafe w8Witness = true := rfl
private theorem w8_buggy_unsafe : w8BuggySafe w8Witness = false := rfl
theorem w8_nonvacuous : w8CleanSafe ≠ w8BuggySafe :=
  clean_ne_buggy_of_bool_witness w8CleanSafe w8BuggySafe w8Witness w8_clean_safe w8_buggy_unsafe
theorem w8_buggy_disproved : ¬ (∀ hg, w8BuggySafe hg = true) :=
  disproof_forall_bool w8BuggySafe w8Witness w8_buggy_unsafe

/-! ### M1 (Structural Mutant): Global skipped-key table overflow (`stored + delta > MAX_STORED`) -/
def m1CleanSafe (stored : Nat) : Bool :=
  if decide (MAX_STORED_SKIPPED < stored + 500) then
    !(rc03CheckSkippedKeys 0 500 stored false)
  else true

def m1BuggySafe (stored : Nat) : Bool :=
  if decide (MAX_STORED_SKIPPED < stored + 500) then
    !(rc03CheckSkippedKeysMutantM1 0 500 stored false)
  else true

def m1Witness : Nat := 1600

theorem m1_clean_forall_safe : ∀ stored, m1CleanSafe stored = true := by
  intro stored
  unfold m1CleanSafe
  cases hgt : decide (MAX_STORED_SKIPPED < stored + 500) with
  | false => rfl
  | true =>
    have hOver : MAX_STORED_SKIPPED < stored + 500 := decide_eq_true_iff.mp hgt
    have hLeFalse : decide (stored + (500 - 0) ≤ MAX_STORED_SKIPPED) = false :=
      bool_eq_false_of_not_true fun hle => Nat.not_lt_of_ge (decide_eq_true_iff.mp hle) hOver
    unfold rc03CheckSkippedKeys
    rw [hLeFalse]
    rfl

private theorem m1_clean_safe : m1CleanSafe m1Witness = true := rfl
private theorem m1_buggy_unsafe : m1BuggySafe m1Witness = false := rfl
theorem m1_nonvacuous : m1CleanSafe ≠ m1BuggySafe :=
  clean_ne_buggy_of_bool_witness m1CleanSafe m1BuggySafe m1Witness m1_clean_safe m1_buggy_unsafe
theorem m1_buggy_disproved : ¬ (∀ stored, m1BuggySafe stored = true) :=
  disproof_forall_bool m1BuggySafe m1Witness m1_buggy_unsafe

/-! ### M2 (Structural Mutant): Cross-epoch DH rollback with otherwise valid `prev_chain_len` -/
def m2CleanSafe (hdrGen : Nat) : Bool :=
  if decide (hdrGen ≤ 5) then !(rc08CheckRollbackAndPrevChain 5 hdrGen 0 10 100) else true

def m2BuggySafe (hdrGen : Nat) : Bool :=
  if decide (hdrGen ≤ 5) then !(rc08CheckRollbackMutantM2 5 hdrGen 0 10 100) else true

def m2Witness : Nat := 5

theorem m2_clean_forall_safe : ∀ hg, m2CleanSafe hg = true := by
  intro hg
  unfold m2CleanSafe
  cases hle : decide (hg ≤ 5) with
  | false => rfl
  | true =>
    have hLe5 : hg ≤ 5 := decide_eq_true_iff.mp hle
    have hEqFalse : decide (hg = 5 + 1) = false :=
      bool_eq_false_of_not_true fun heq => by
        have h6 : hg = 6 := decide_eq_true_iff.mp heq
        rw [h6] at hLe5
        exact Nat.not_succ_le_self 5 hLe5
    unfold rc08CheckRollbackAndPrevChain
    rw [hEqFalse]
    rfl

private theorem m2_clean_safe : m2CleanSafe m2Witness = true := rfl
private theorem m2_buggy_unsafe : m2BuggySafe m2Witness = false := rfl
theorem m2_nonvacuous : m2CleanSafe ≠ m2BuggySafe :=
  clean_ne_buggy_of_bool_witness m2CleanSafe m2BuggySafe m2Witness m2_clean_safe m2_buggy_unsafe
theorem m2_buggy_disproved : ¬ (∀ hg, m2BuggySafe hg = true) :=
  disproof_forall_bool m2BuggySafe m2Witness m2_buggy_unsafe

/-! ### Aggregate 10/10 Universal Clean-Safety, Disproof & `BugCert.SlotSummary` Bundles -/
def mkSlotSummary (slotId : Nat) (cleanOk buggyRejected : Bool) : SlotSummary :=
  ⟨slotId,
   [ if cleanOk then ClauseResult.pass else ClauseResult.fail (slotId * 10 + 1),
     if buggyRejected then ClauseResult.pass else ClauseResult.fail (slotId * 10 + 2) ]⟩

def rcBugSlotSummaries : List SlotSummary :=
  [ mkSlotSummary  1 (w1CleanSafe w1Witness) (!(w1BuggySafe w1Witness)),
    mkSlotSummary  2 (w2CleanSafe w2Witness) (!(w2BuggySafe w2Witness)),
    mkSlotSummary  3 (w3CleanSafe w3Witness) (!(w3BuggySafe w3Witness)),
    mkSlotSummary  4 (w4CleanSafe w4Witness) (!(w4BuggySafe w4Witness)),
    mkSlotSummary  5 (w5CleanSafe w5Witness) (!(w5BuggySafe w5Witness)),
    mkSlotSummary  6 (w6CleanSafe w6Witness) (!(w6BuggySafe w6Witness)),
    mkSlotSummary  7 (w7CleanSafe w7Witness) (!(w7BuggySafe w7Witness)),
    mkSlotSummary  8 (w8CleanSafe w8Witness) (!(w8BuggySafe w8Witness)),
    mkSlotSummary  9 (m1CleanSafe m1Witness) (!(m1BuggySafe m1Witness)),
    mkSlotSummary 10 (m2CleanSafe m2Witness) (!(m2BuggySafe m2Witness)) ]

theorem rc_all_ten_bug_slots_verified :
    allSlotsPass rcBugSlotSummaries = true := rfl

theorem rc_all_ten_clean_universally_safe :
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
  ⟨w1_clean_forall_safe, w2_clean_forall_safe, w3_clean_forall_safe, w4_clean_forall_safe,
   w5_clean_forall_safe, w6_clean_forall_safe, w7_clean_forall_safe, w8_clean_forall_safe,
   m1_clean_forall_safe, m2_clean_forall_safe⟩

theorem rc_all_ten_mutants_disproved :
    (¬ ∀ p, w1BuggySafe p = true) ∧
    (¬ ∀ n1, w2BuggySafe n1 = true) ∧
    (¬ ∀ msgN, w3BuggySafe msgN = true) ∧
    (¬ ∀ p, w4BuggySafe p = true) ∧
    (¬ ∀ p, w5BuggySafe p = true) ∧
    (¬ ∀ p, w6BuggySafe p = true) ∧
    (¬ ∀ sb, w7BuggySafe sb = true) ∧
    (¬ ∀ hg, w8BuggySafe hg = true) ∧
    (¬ ∀ st, m1BuggySafe st = true) ∧
    (¬ ∀ hg, m2BuggySafe hg = true) :=
  ⟨w1_buggy_disproved, w2_buggy_disproved, w3_buggy_disproved, w4_buggy_disproved,
   w5_buggy_disproved, w6_buggy_disproved, w7_buggy_disproved, w8_buggy_disproved,
   m1_buggy_disproved, m2_buggy_disproved⟩

end RatchetCert.BugInjection
