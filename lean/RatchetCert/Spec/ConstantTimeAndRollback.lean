/-
  RatchetCert.Spec.ConstantTimeAndRollback — Tier-2 Pillar P4: Branchless Constant-Time
  Tag Comparison & RFC 7748 All-Zero/Small-Order X25519 Rejection (RC07), plus
  Cross-Epoch DH-Ratchet Rollback Resistance & `prev_chain_len` Bound (RC08).
-/
import Vendor.ConstellationCoreSingle
import RatchetCert.Spec.SkippedKeysAndErasure

namespace RatchetCert.Spec.ConstantTimeAndRollback

open ConstellationCore.ByteSec
open RatchetCert.Spec.SkippedKeysAndErasure

/-- Branchless byte-wise constant-time equality accumulator (single-argument recursion, 0 `Classical.choice`). -/
def ctEqBytesAcc : List Nat → List Nat → Nat → Nat
  | [], ys, acc =>
    match ys with
    | [] => acc
    | _ :: _ => acc + 1
  | x :: xs, ys, acc =>
    match ys with
    | [] => acc + 1
    | y :: ys' =>
      let diff := if decide (x = y) then 0 else 1
      ctEqBytesAcc xs ys' (acc + diff)

/-- Constant-time tag equality check (`acc = 0` iff exact length & byte equality, zero early exit). -/
def ctBytesEq (a b : List Nat) : Bool :=
  decide (ctEqBytesAcc a b 0 = 0)

/-- RFC 7748 §6.1 all-zero shared-secret detector (returns `true` iff every byte in the secret is `0`). -/
def isAllZeroBytes : List Nat → Bool
  | [] => true
  | b :: bs => decide (b = 0) && isAllZeroBytes bs

/-- Minimum constant-time authentication tag length (`16` bytes). -/
def MIN_CT_TAG_BYTES : Nat := 16

/-- Decidable RC07 constant-time verification & RFC 7748 non-zero, non-small-order X25519 DH gate. -/
def rc07CheckCtAndDh (ctCmp : Bool) (secBranches : Nat) (dhZero dhSmall : Bool) (tagBytes : Nat) : Bool :=
  ctCmp && decide (secBranches = 0) && (!dhZero) && (!dhSmall) && decide (MIN_CT_TAG_BYTES ≤ tagBytes)

/-- Buggy RC07 mutant (W7): allows early-exit timing branch or skips RFC 7748 all-zero DH rejection. -/
def rc07CheckCtAndDhBuggy (_ctCmp : Bool) (_secBranches : Nat) (_dhZero dhSmall : Bool) (tagBytes : Nat) : Bool :=
  (!dhSmall) && decide (MIN_CT_TAG_BYTES ≤ tagBytes)

/-- Decidable RC08 cross-epoch DH-ratchet rollback resistance & `prev_chain_len` bounding gate. -/
def rc08CheckRollbackAndPrevChain (curGen hdrGen prevNr pn stored : Nat) : Bool :=
  decide (hdrGen = curGen + 1) &&
  decide (prevNr ≤ pn) &&
  decide (pn - prevNr ≤ MAX_SKIP) &&
  decide (stored + (pn - prevNr) ≤ MAX_STORED_SKIPPED)

/-- Buggy RC08 mutant (W8): omits `hdrGen = curGen + 1` rollback check and `MAX_SKIP`/`MAX_STORED` cap. -/
def rc08CheckRollbackAndPrevChainBuggy (_curGen _hdrGen prevNr pn _stored : Nat) : Bool :=
  decide (prevNr ≤ pn)

/-- Structural mutant (M2): checks `prev_chain_len` bounds but permits older/replayed `hdrGen ≤ curGen`. -/
def rc08CheckRollbackMutantM2 (_curGen _hdrGen prevNr pn stored : Nat) : Bool :=
  decide (prevNr ≤ pn) &&
  decide (pn - prevNr ≤ MAX_SKIP) &&
  decide (stored + (pn - prevNr) ≤ MAX_STORED_SKIPPED)

end RatchetCert.Spec.ConstantTimeAndRollback
