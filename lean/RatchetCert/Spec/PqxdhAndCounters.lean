/-
  RatchetCert.Spec.PqxdhAndCounters — Tier-2 Pillar P1: PQXDH Hybrid Key Schedule
  Transcript Binding (RC01) & Strict Monotonic UInt32-Safe AEAD Chain Counters (RC02)
  consuming `ConstellationCore.CryptoPrim`.
-/
import Vendor.ConstellationCoreSingle

namespace RatchetCert.Spec.PqxdhAndCounters

open ConstellationCore.CryptoPrim

/-- Maximum valid 32-bit chain message index (`2^32 - 1`). -/
def MAX_CHAIN_MSG : Nat := POW32 - 1

/-- Minimum concatenated X25519 DH secret length (`3 * 32 = 96` bytes without OPK; `128` with OPK). -/
def MIN_PQXDH_DH_BYTES : Nat := 96

/-- Minimum post-quantum ML-KEM shared-secret length (`32` bytes). -/
def MIN_PQKEM_SS_BYTES : Nat := 32

/-- Decidable RC01 PQXDH hybrid key schedule & transcript binding check. -/
def rc01CheckPqxdh (dhNz kemNz trBound domValid : Bool) (dhBytes kemBytes : Nat) : Bool :=
  dhNz && kemNz && trBound && domValid &&
  decide (MIN_PQXDH_DH_BYTES ≤ dhBytes) &&
  decide (MIN_PQKEM_SS_BYTES ≤ kemBytes)

/-- Buggy RC01 mutant (W1): omits ML-KEM shared-secret & transcript binding checks (classical downgrade). -/
def rc01CheckPqxdhBuggy (dhNz _kemNz _trBound domValid : Bool) (dhBytes _kemBytes : Nat) : Bool :=
  dhNz && domValid && decide (MIN_PQXDH_DH_BYTES ≤ dhBytes)

/-- Checked `UInt32` chain counter increment delegating to `ConstellationCore.CryptoPrim.addNoOverflowU32`. -/
def canIncrementChainU32 (n : UInt32) : Bool :=
  addNoOverflowU32 n 1

/-- Decidable RC02 strict monotonic `(epoch, n)` chain ordering & `u32` wraparound guard. -/
def rc02CheckCounterOrder (e1 n1 e2 n2 : Nat) : Bool :=
  decide (n1 < MAX_CHAIN_MSG) &&
  decide (n2 ≤ MAX_CHAIN_MSG) &&
  (decide (e1 < e2) || (decide (e1 = e2) && decide (n1 < n2)))

/-- Buggy RC02 mutant (W2): wraps 32-bit chain counter modulo `POW32`, permitting `(e, 0)` reuse. -/
def rc02CheckCounterOrderBuggy (e1 n1 e2 n2 : Nat) : Bool :=
  let wrappedNext := (n1 + 1) % POW32
  decide (e1 < e2) || (decide (e1 = e2) && decide (n2 = wrappedNext))

end RatchetCert.Spec.PqxdhAndCounters
