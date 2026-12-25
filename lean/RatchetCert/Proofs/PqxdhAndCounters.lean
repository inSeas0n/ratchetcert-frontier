/-
  RatchetCert.Proofs.PqxdhAndCounters — Pillar P1 Proofs: PQXDH Hybrid Key Schedule
  Transcript Binding (RC01) & Strict Monotonic UInt32-Safe AEAD Chain Counters (RC02)
  consuming `ConstellationCore.CryptoPrim` & `CertComb`.
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import RatchetCert.Spec.SecuritySpec
import RatchetCert.Spec.PqxdhAndCounters

namespace RatchetCert.Proofs.PqxdhAndCounters

open ConstellationCore.CryptoPrim
open ConstellationCore.CertComb
open RatchetCert.Spec
open RatchetCert.Spec.PqxdhAndCounters

/-- RC01 Theorem: `rc01CheckPqxdh = true` establishes hybrid X25519 (>=96 B) + ML-KEM (>=32 B)
    non-zero secrets, transcript binding, and HKDF domain separation. -/
theorem rc01_pqxdh_hybrid_transcript_sound (dhNz kemNz trBound domValid : Bool)
    (dhBytes kemBytes : Nat)
    (h : rc01CheckPqxdh dhNz kemNz trBound domValid dhBytes kemBytes = true) :
    Rc01PqxdhHybridSpec (dhNz = true) (kemNz = true) (trBound = true) (domValid = true)
      dhBytes kemBytes := by
  unfold rc01CheckPqxdh at h
  have h12345 := bool_and_left h
  have hKemLen : MIN_PQKEM_SS_BYTES ≤ kemBytes := decide_eq_true_iff.mp (bool_and_right h)
  have h1234 := bool_and_left h12345
  have hDhLen : MIN_PQXDH_DH_BYTES ≤ dhBytes := decide_eq_true_iff.mp (bool_and_right h12345)
  have h123 := bool_and_left h1234
  have hDom := bool_and_right h1234
  have h12 := bool_and_left h123
  have hTr := bool_and_right h123
  exact ⟨bool_and_left h12, bool_and_right h12, hTr, hDom, hDhLen, hKemLen⟩

/-- `CryptoPrim.addNoOverflowU32` certifies `(n + 1).toNat = n.toNat + 1` with zero 32-bit wraparound. -/
theorem rc02_u32_chain_increment_no_wrap (n : UInt32) (h : canIncrementChainU32 n = true) :
    (n + 1).toNat = n.toNat + 1 ∧ n.toNat < (n + 1).toNat := by
  have heq : (n + 1).toNat = n.toNat + 1 := addNoOverflowU32_sound n 1 h
  refine ⟨heq, ?_⟩
  rw [heq]
  exact Nat.lt_succ_self n.toNat

/-- RC02 Theorem: Strictly monotonic `(epoch, n)` ordering precludes AEAD `(key, nonce)` reuse. -/
theorem rc02_monotonic_counter_no_aead_reuse (e1 n1 e2 n2 : Nat) :
    Rc02NoAeadNonceReuseSpec e1 n1 e2 n2 := by
  intro hord heq
  cases heq with
  | intro he hn =>
    subst he
    subst hn
    cases hord with
    | inl hlt => exact Nat.lt_irrefl e1 hlt
    | inr hpair => exact Nat.lt_irrefl n1 hpair.2

/-- Decidable `rc02CheckCounterOrder` soundness lifting into `Rc02NoAeadNonceReuseSpec`. -/
theorem rc02_counter_order_bool_sound (e1 n1 e2 n2 : Nat)
    (h : rc02CheckCounterOrder e1 n1 e2 n2 = true) :
    n1 < MAX_CHAIN_MSG ∧ n2 ≤ MAX_CHAIN_MSG ∧ ¬ (e1 = e2 ∧ n1 = n2) := by
  unfold rc02CheckCounterOrder at h
  have h12 := bool_and_left h
  have hordB := bool_and_right h
  have hn1 : n1 < MAX_CHAIN_MSG := decide_eq_true_iff.mp (bool_and_left h12)
  have hn2 : n2 ≤ MAX_CHAIN_MSG := decide_eq_true_iff.mp (bool_and_right h12)
  have hord : e1 < e2 ∨ (e1 = e2 ∧ n1 < n2) := by
    cases bool_or_cases hordB with
    | inl hlt => exact Or.inl (decide_eq_true_iff.mp hlt)
    | inr hsame =>
      exact Or.inr ⟨decide_eq_true_iff.mp (bool_and_left hsame),
                    decide_eq_true_iff.mp (bool_and_right hsame)⟩
  exact ⟨hn1, hn2, rc02_monotonic_counter_no_aead_reuse e1 n1 e2 n2 hord⟩

/-- Pillar P1 Aggregate Safety Theorem. -/
theorem p1_all_safe (dhNz kemNz trBound domValid : Bool) (dhBytes kemBytes e1 n1 e2 n2 : Nat)
    (h1 : rc01CheckPqxdh dhNz kemNz trBound domValid dhBytes kemBytes = true)
    (h2 : rc02CheckCounterOrder e1 n1 e2 n2 = true) :
    Rc01PqxdhHybridSpec (dhNz = true) (kemNz = true) (trBound = true) (domValid = true)
      dhBytes kemBytes ∧
    (n1 < MAX_CHAIN_MSG ∧ n2 ≤ MAX_CHAIN_MSG ∧ ¬ (e1 = e2 ∧ n1 = n2)) :=
  ⟨rc01_pqxdh_hybrid_transcript_sound dhNz kemNz trBound domValid dhBytes kemBytes h1,
   rc02_counter_order_bool_sound e1 n1 e2 n2 h2⟩

end RatchetCert.Proofs.PqxdhAndCounters
