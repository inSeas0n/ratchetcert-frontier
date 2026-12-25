/-
  RatchetCert.Proofs.ConstantTimeAndRollback — Pillar P4 Proofs: Branchless Constant-Time
  Byte Equality Soundness & RFC 7748 X25519 Rejection (RC07), plus Cross-Epoch DH-Ratchet
  Rollback Resistance & `prev_chain_len` Bounds (RC08).
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import RatchetCert.Spec.SecuritySpec
import RatchetCert.Spec.ConstantTimeAndRollback
import RatchetCert.Spec.PcsAndAdBinding
import RatchetCert.Proofs.PcsAndAdBinding

namespace RatchetCert.Proofs.ConstantTimeAndRollback

open ConstellationCore.Protocol
open ConstellationCore.CertComb
open RatchetCert.Spec
open RatchetCert.Spec.SkippedKeysAndErasure
open RatchetCert.Spec.PcsAndAdBinding
open RatchetCert.Spec.ConstantTimeAndRollback
open RatchetCert.Proofs.PcsAndAdBinding

/-- Helper: `ctEqBytesAcc` is monotonically non-decreasing in its accumulator `acc`. -/
private theorem ctEqBytesAcc_ge_acc :
    ∀ (xs ys : List Nat) (acc : Nat), acc ≤ ctEqBytesAcc xs ys acc
  | [], ys, acc =>
    match ys with
    | [] => Nat.le_refl acc
    | _ :: _ => Nat.le_succ acc
  | _ :: xs, ys, acc =>
    match ys with
    | [] => Nat.le_succ acc
    | _ :: ys' =>
      Nat.le_trans (Nat.le_add_right acc _) (ctEqBytesAcc_ge_acc xs ys' _)

/-- Constructive soundness of branchless constant-time byte accumulator (`acc = 0 -> a = b`, 0 choice). -/
theorem ctEqBytesAcc_zero_implies_eq :
    ∀ (xs ys : List Nat), ctEqBytesAcc xs ys 0 = 0 → xs = ys
  | [], ys =>
    match ys with
    | [] => fun _ => rfl
    | _ :: _ => fun h => False.elim (Nat.noConfusion h)
  | x :: xs, ys =>
    match ys with
    | [] => fun h => False.elim (Nat.noConfusion h)
    | y :: ys' => fun h => by
      have h' : ctEqBytesAcc xs ys' (0 + (if decide (x = y) then 0 else 1)) = 0 := h
      have hge := ctEqBytesAcc_ge_acc xs ys' (0 + (if decide (x = y) then 0 else 1))
      rw [h'] at hge
      have hdiff0 : (if decide (x = y) then 0 else 1) = 0 := by
        rw [Nat.zero_add] at hge
        exact Nat.eq_zero_of_le_zero hge
      have hxy : x = y := by
        cases hdec : decide (x = y) with
        | true => exact decide_eq_true_iff.mp hdec
        | false =>
          rw [hdec] at hdiff0
          exact False.elim (Nat.noConfusion hdiff0)
      subst hxy
      have hacc0 : ctEqBytesAcc xs ys' 0 = 0 := by
        have hd : decide (x = x) = true := decide_eq_true_iff.mpr rfl
        show ctEqBytesAcc xs ys' 0 = 0
        have h' : ctEqBytesAcc xs ys' (0 + (if decide (x = x) then 0 else 1)) = 0 := h
        rw [hd] at h'
        exact h'
      exact congrArg (List.cons x) (ctEqBytesAcc_zero_implies_eq xs ys' hacc0)

/-- Constructive completeness of branchless constant-time byte equality (`a = b -> ctBytesEq a b = true`). -/
theorem ctEqBytesAcc_refl : ∀ (xs : List Nat), ctEqBytesAcc xs xs 0 = 0
  | [] => rfl
  | x :: xs => by
    show ctEqBytesAcc xs xs (0 + (if decide (x = x) then 0 else 1)) = 0
    have hd : decide (x = x) = true := decide_eq_true_iff.mpr rfl
    rw [hd]
    exact ctEqBytesAcc_refl xs

theorem ctBytesEq_iff (a b : List Nat) : ctBytesEq a b = true ↔ a = b := by
  constructor
  · intro h
    exact ctEqBytesAcc_zero_implies_eq a b (decide_eq_true_iff.mp h)
  · intro heq
    subst heq
    exact decide_eq_true_iff.mpr (ctEqBytesAcc_refl a)

/-- RFC 7748 all-zero detector soundness: if `isAllZeroBytes bs = false`, some byte is non-zero. -/
theorem isAllZeroBytes_false_exists_nonzero :
    ∀ (bs : List Nat), isAllZeroBytes bs = false → ∃ b, b ∈ bs ∧ b ≠ 0
  | [], h => False.elim (Bool.noConfusion h)
  | b :: bs, h => by
    cases hb : decide (b = 0) with
    | false =>
      have hne : b ≠ 0 := fun h0 => Bool.noConfusion (hb.symm.trans (decide_eq_true_iff.mpr h0))
      exact ⟨b, List.Mem.head bs, hne⟩
    | true =>
      have htl : isAllZeroBytes bs = false := by
        have h' : (decide (b = 0) && isAllZeroBytes bs) = false := h
        rw [hb] at h'
        exact h'
      match isAllZeroBytes_false_exists_nonzero bs htl with
      | ⟨x, hmem, hne⟩ => exact ⟨x, List.Mem.tail b hmem, hne⟩

/-- RC07 Theorem: `rc07CheckCtAndDh = true` guarantees branchless constant-time tag verification
    (`0` secret branches, `>= 16 B` tag) and RFC 7748 non-zero, non-small-order X25519 shared secret. -/
theorem rc07_ct_verify_and_rfc7748_sound (ctCmp : Bool) (secBranches : Nat)
    (dhZero dhSmall : Bool) (tagBytes : Nat)
    (h : rc07CheckCtAndDh ctCmp secBranches dhZero dhSmall tagBytes = true) :
    Rc07CtAndRfc7748Spec ctCmp secBranches dhZero dhSmall tagBytes := by
  unfold rc07CheckCtAndDh at h
  have h1234 := bool_and_left h
  have hTagLen : MIN_CT_TAG_BYTES ≤ tagBytes := decide_eq_true_iff.mp (bool_and_right h)
  have h123 := bool_and_left h1234
  have hNotSmall := bool_and_right h1234
  have h12 := bool_and_left h123
  have hNotZero := bool_and_right h123
  have hCt := bool_and_left h12
  have hBr : secBranches = 0 := decide_eq_true_iff.mp (bool_and_right h12)
  have hZ : dhZero = false := by
    cases dhZero with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion hNotZero)
  have hS : dhSmall = false := by
    cases dhSmall with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion hNotSmall)
  exact ⟨hCt, hBr, hZ, hS, hTagLen⟩

/-- RC08 Theorem: `rc08CheckRollbackAndPrevChain = true` enforces strict epoch increment
    (`hdrGen = curGen + 1`, `curGen < hdrGen`) and bounded `prev_chain_len` skip/table occupancy. -/
theorem rc08_rollback_and_prev_chain_sound (curGen hdrGen prevNr pn stored : Nat)
    (h : rc08CheckRollbackAndPrevChain curGen hdrGen prevNr pn stored = true) :
    Rc08RollbackAndPrevChainSpec curGen hdrGen prevNr pn stored := by
  unfold rc08CheckRollbackAndPrevChain at h
  have h123 := bool_and_left h
  have hSt : stored + (pn - prevNr) ≤ MAX_STORED_SKIPPED :=
    decide_eq_true_iff.mp (bool_and_right h)
  have h12 := bool_and_left h123
  have hSkip : pn - prevNr ≤ MAX_SKIP := decide_eq_true_iff.mp (bool_and_right h123)
  have hEq : hdrGen = curGen + 1 := decide_eq_true_iff.mp (bool_and_left h12)
  have hLe : prevNr ≤ pn := decide_eq_true_iff.mp (bool_and_right h12)
  have hLt : curGen < hdrGen := by
    rw [hEq]
    exact Nat.lt_succ_self curGen
  exact ⟨hEq, hLt, hLe, hSkip, hSt⟩

/-- `Protocol.epoch_no_rollback` bridge: no execution suffix in `ratchetPcsSys` can roll back epoch. -/
theorem rc08_protocol_epoch_no_rollback (compEpoch : Nat) {s0 s : RatchetEpochState}
    (hr : ReachableFrom (ratchetPcsSys compEpoch) s0 s) (hlt : s.epoch < s0.epoch) : False :=
  epoch_no_rollback (ratchetPcsSys compEpoch) RatchetEpochState.epoch
    (rc05_ratchet_pcs_sys_epoch_mono compEpoch) hr hlt

/-- Pillar P4 Aggregate Safety Theorem. -/
theorem p4_all_safe (ctCmp dhZero dhSmall : Bool)
    (secBranches tagBytes curGen hdrGen prevNr pn stored : Nat)
    (h7 : rc07CheckCtAndDh ctCmp secBranches dhZero dhSmall tagBytes = true)
    (h8 : rc08CheckRollbackAndPrevChain curGen hdrGen prevNr pn stored = true) :
    Rc07CtAndRfc7748Spec ctCmp secBranches dhZero dhSmall tagBytes ∧
    Rc08RollbackAndPrevChainSpec curGen hdrGen prevNr pn stored :=
  ⟨rc07_ct_verify_and_rfc7748_sound ctCmp secBranches dhZero dhSmall tagBytes h7,
   rc08_rollback_and_prev_chain_sound curGen hdrGen prevNr pn stored h8⟩

end RatchetCert.Proofs.ConstantTimeAndRollback
