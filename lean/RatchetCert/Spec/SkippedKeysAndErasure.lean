/-
  RatchetCert.Spec.SkippedKeysAndErasure — Tier-2 Pillar P2: Bounded Single-Use
  Skipped-Message-Key Table (RC03) & Forward Secrecy Machine-Code Key Erasure (RC04)
  consuming `ConstellationCore.MemLayout` & `ConstellationCore.ByteSec`.
-/
import Vendor.ConstellationCoreSingle

namespace RatchetCert.Spec.SkippedKeysAndErasure

open ConstellationCore.MemLayout
open ConstellationCore.ByteSec

/-- Signal Double-Ratchet per-message skip cap (`MAX_SKIP = 1000`). -/
def MAX_SKIP : Nat := 1000

/-- Global skipped-key table storage ceiling (`MAX_STORED = 2000`). -/
def MAX_STORED_SKIPPED : Nat := 2000

/-- Cryptographic key span width (`32` bytes for X25519 / symmetric keys). -/
def KEY_BYTES : Nat := 32

/-- Decidable RC03 bounded single-use skipped-message-key gate. -/
def rc03CheckSkippedKeys (nr msgN stored : Nat) (replayed : Bool) : Bool :=
  decide (nr ≤ msgN) &&
  decide (msgN - nr ≤ MAX_SKIP) &&
  decide (stored + (msgN - nr) ≤ MAX_STORED_SKIPPED) &&
  (!replayed)

/-- Buggy RC03 mutant (W3): omits `MAX_SKIP` & `MAX_STORED` caps and replay check (DoS / key reuse). -/
def rc03CheckSkippedKeysBuggy (nr msgN _stored : Nat) (_replayed : Bool) : Bool :=
  decide (nr ≤ msgN)

/-- Structural mutant (M1): checks per-message `MAX_SKIP` but drops global `MAX_STORED_SKIPPED` table cap. -/
def rc03CheckSkippedKeysMutantM1 (nr msgN _stored : Nat) (replayed : Bool) : Bool :=
  decide (nr ≤ msgN) &&
  decide (msgN - nr ≤ MAX_SKIP) &&
  (!replayed)

/-- Machine-code key-buffer zeroization layout validator via `MemLayout.alignPadFits` + `ByteSec.sliceInBounds`. -/
def keyBufferZeroizeLayoutOk (slotOff keyLen align frameCap : Nat) : Bool :=
  alignPadFits keyLen align frameCap &&
  sliceInBounds slotOff (alignPad keyLen align) frameCap

/-- Decidable RC04 forward-secrecy & machine-code key-erasure (`zeroize`) check. -/
def rc04CheckForwardErasure (targetStep compStep : Nat) (ckErased mkErased noSpill : Bool) : Bool :=
  decide (targetStep < compStep) && ckErased && mkErased && noSpill

/-- Buggy RC04 mutant (W4): compiler dead-store elimination skips `mkErased` and `noSpill` verification. -/
def rc04CheckForwardErasureBuggy (targetStep compStep : Nat) (ckErased _mkErased _noSpill : Bool) : Bool :=
  decide (targetStep < compStep) && ckErased

end RatchetCert.Spec.SkippedKeysAndErasure
