/-
  RatchetCert.Proofs.SkippedKeysAndErasure — Pillar P2 Proofs: Bounded Single-Use
  Skipped-Message-Key Table (RC03) & Machine-Code Key Erasure / Span Disjointness (RC04)
  consuming `ConstellationCore.MemLayout`, `ByteSec`, and `CertComb`.
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import RatchetCert.Spec.SecuritySpec
import RatchetCert.Spec.SkippedKeysAndErasure

namespace RatchetCert.Proofs.SkippedKeysAndErasure

open ConstellationCore.MemLayout
open ConstellationCore.ByteSec
open ConstellationCore.CertComb
open RatchetCert.Spec
open RatchetCert.Spec.SkippedKeysAndErasure

/-- RC03 Theorem: `rc03CheckSkippedKeys = true` guarantees bounded per-message skip (`<= 1000`),
    bounded total table occupancy (`<= 2000`), and strict single-use (`replayed = false`). -/
theorem rc03_skipped_keys_bounded_sound (nr msgN stored : Nat) (replayed : Bool)
    (h : rc03CheckSkippedKeys nr msgN stored replayed = true) :
    Rc03SkippedKeyBoundSpec nr msgN stored replayed := by
  unfold rc03CheckSkippedKeys at h
  have h123 := bool_and_left h
  have hNotRep := bool_and_right h
  have h12 := bool_and_left h123
  have hStored : stored + (msgN - nr) ≤ MAX_STORED_SKIPPED :=
    decide_eq_true_iff.mp (bool_and_right h123)
  have hNr : nr ≤ msgN := decide_eq_true_iff.mp (bool_and_left h12)
  have hSkip : msgN - nr ≤ MAX_SKIP := decide_eq_true_iff.mp (bool_and_right h12)
  have hRep : replayed = false := by
    cases replayed with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion hNotRep)
  exact ⟨hNr, hSkip, hStored, hRep⟩

/-- Machine-code key-buffer zeroization layout soundness via `MemLayout.alignPadFits_sound`,
    `adjacent_aligned_spans_disjoint`, and `ByteSec.sliceInBounds_sound`: guarantees the erased
    key span fits strictly inside `frameCap` and is disjoint from the next aligned stack slot. -/
theorem rc04_key_zeroize_span_disjoint_sound (slotOff keyLen align frameCap : Nat)
    (h : keyBufferZeroizeLayoutOk slotOff keyLen align frameCap = true) :
    (0 < align ∧ ∃ k, align = 2 ^ k) ∧
    noOverflowWindow slotOff (alignPad keyLen align) frameCap ∧
    spansDisjoint slotOff keyLen (slotOff + alignPad keyLen align) := by
  unfold keyBufferZeroizeLayoutOk at h
  have hFit := alignPadFits_sound keyLen align frameCap (bool_and_left h)
  have hWin := sliceInBounds_sound slotOff (alignPad keyLen align) frameCap (bool_and_right h)
  have hDisj := adjacent_aligned_spans_disjoint slotOff keyLen align hFit.1.1
  exact ⟨hFit.1, hWin, hDisj⟩

/-- RC04 Theorem: `rc04CheckForwardErasure = true` guarantees strict forward secrecy (`target < comp`)
    with chain key erased, message key erased, and zero unzeroized stack/register spill. -/
theorem rc04_forward_secrecy_zeroize_sound (targetStep compStep : Nat)
    (ckErased mkErased noSpill : Bool)
    (h : rc04CheckForwardErasure targetStep compStep ckErased mkErased noSpill = true) :
    Rc04ForwardSecrecyEraseSpec targetStep compStep ckErased mkErased noSpill := by
  unfold rc04CheckForwardErasure at h
  have h123 := bool_and_left h
  have hSpill := bool_and_right h
  have h12 := bool_and_left h123
  have hMk := bool_and_right h123
  exact ⟨decide_eq_true_iff.mp (bool_and_left h12), bool_and_right h12, hMk, hSpill⟩

/-- Pillar P2 Aggregate Safety Theorem. -/
theorem p2_all_safe (nr msgN stored targetStep compStep : Nat)
    (replayed ckErased mkErased noSpill : Bool)
    (h3 : rc03CheckSkippedKeys nr msgN stored replayed = true)
    (h4 : rc04CheckForwardErasure targetStep compStep ckErased mkErased noSpill = true) :
    Rc03SkippedKeyBoundSpec nr msgN stored replayed ∧
    Rc04ForwardSecrecyEraseSpec targetStep compStep ckErased mkErased noSpill :=
  ⟨rc03_skipped_keys_bounded_sound nr msgN stored replayed h3,
   rc04_forward_secrecy_zeroize_sound targetStep compStep ckErased mkErased noSpill h4⟩

end RatchetCert.Proofs.SkippedKeysAndErasure
