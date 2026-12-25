/-
  RatchetCert.Proofs.PcsAndAdBinding — Pillar P3 Proofs: Post-Compromise Security (PCS)
  Healing via `ConstellationCore.Protocol.TransSys` (RC05) & Associated-Data (`AD`)
  Header/Tag Binding via `ConstellationCore.ByteSec` (RC06).
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import RatchetCert.Spec.SecuritySpec
import RatchetCert.Spec.PcsAndAdBinding

namespace RatchetCert.Proofs.PcsAndAdBinding

open ConstellationCore.Protocol
open ConstellationCore.ByteSec
open ConstellationCore.CertComb
open RatchetCert.Spec
open RatchetCert.Spec.PcsAndAdBinding

/-- RC05 Theorem: `rc05CheckPcsHealing = true` certifies post-compromise healing strictly past
    `compEpoch` via fresh ephemeral DH, non-degenerate DH output, and root-key rekeying. -/
theorem rc05_pcs_healing_sound (compEpoch healEpoch evalEpoch : Nat)
    (ephFresh dhValid rkRekeyed : Bool)
    (h : rc05CheckPcsHealing compEpoch healEpoch evalEpoch ephFresh dhValid rkRekeyed = true) :
    Rc05PcsHealingSpec compEpoch healEpoch evalEpoch ephFresh dhValid rkRekeyed := by
  unfold rc05CheckPcsHealing at h
  have h1234 := bool_and_left h
  have hRk := bool_and_right h
  have h123 := bool_and_left h1234
  have hDh := bool_and_right h1234
  have h12 := bool_and_left h123
  have hEph := bool_and_right h123
  have hLt : compEpoch < healEpoch := decide_eq_true_iff.mp (bool_and_left h12)
  have hLe : healEpoch ≤ evalEpoch := decide_eq_true_iff.mp (bool_and_right h12)
  exact ⟨hLt, hLe, Nat.lt_of_lt_of_le hLt hLe, hEph, hDh, hRk⟩

/-- `Protocol.EpochMono` proof: `ratchetPcsSys` epochs never roll back across any transition. -/
theorem rc05_ratchet_pcs_sys_epoch_mono (compEpoch : Nat) :
    EpochMono (ratchetPcsSys compEpoch) RatchetEpochState.epoch := by
  intro s s' hstep
  cases hstep.2 with
  | inl hstay =>
    rw [hstay.1]
    exact Nat.le_refl s.epoch
  | inr hinc =>
    rw [hinc.1]
    exact Nat.le_succ s.epoch

/-- `Protocol.inv_holds_all_reachable` proof: every reachable state strictly past `compEpoch`
    in `ratchetPcsSys` has necessarily executed an honest DH ratchet step (`st.healed = true`). -/
theorem rc05_reachable_past_comp_implies_healed (compEpoch : Nat) :
    ∀ st, Reachable (ratchetPcsSys compEpoch) st →
      st.compromisedAt = compEpoch ∧ (compEpoch < st.epoch → st.healed = true) := by
  refine inv_holds_all_reachable (ratchetPcsSys compEpoch)
    (fun st => st.compromisedAt = compEpoch ∧ (compEpoch < st.epoch → st.healed = true))
    ⟨?_, ?_⟩
  · intro st hinit
    refine ⟨hinit.2.1, ?_⟩
    intro hlt
    rw [hinit.1] at hlt
    exact False.elim (Nat.lt_irrefl compEpoch hlt)
  · intro s s' hinv hstep
    refine ⟨hstep.1.trans hinv.1, ?_⟩
    intro hlt
    cases hstep.2 with
    | inl hstay =>
      rw [hstay.1] at hlt
      rw [hstay.2]
      exact hinv.2 hlt
    | inr hinc => exact hinc.2

/-- `ByteSec.prefix_suffix_partition_safe` proof: splitting `AD || ciphertext` at `adLen`
    guarantees both `AD` and ciphertext slices stay strictly inside `frameCap` with `ctLen >= 16`. -/
theorem rc06_ad_ciphertext_partition_sound (adLen ctLen frameCap : Nat)
    (h : adCiphertextSliceValid adLen ctLen frameCap = true) :
    MIN_AEAD_TAG_BYTES ≤ ctLen ∧
    sliceInBounds 0 adLen frameCap = true ∧
    sliceInBounds adLen ctLen frameCap = true := by
  unfold adCiphertextSliceValid at h
  have hMin : MIN_AEAD_TAG_BYTES ≤ ctLen := decide_eq_true_iff.mp (bool_and_left h)
  have hWin : sliceInBounds 0 (adLen + ctLen) frameCap = true := bool_and_right h
  have hPart := prefix_suffix_partition_safe 0 (adLen + ctLen) frameCap adLen hWin (Nat.le_add_right adLen ctLen)
  have hSuf : sliceInBounds adLen ctLen frameCap = true := by
    have h2 := hPart.2
    rw [Nat.zero_add, Nat.add_sub_cancel_left] at h2
    exact h2
  exact ⟨hMin, hPart.1, hSuf⟩

/-- RC06 Theorem: `rc06CheckAdBinding = true` certifies full `AD = IK_A || IK_B || header`
    binding, valid AEAD tag, and `ctLen >= 16`. -/
theorem rc06_ad_header_binding_sound (ikA ikB hdrDh hdrPn hdrN tagOk : Bool) (ctLen : Nat)
    (h : rc06CheckAdBinding ikA ikB hdrDh hdrPn hdrN tagOk ctLen = true) :
    Rc06AdHeaderBindingSpec ikA ikB hdrDh hdrPn hdrN tagOk ctLen := by
  unfold rc06CheckAdBinding at h
  have h123456 := bool_and_left h
  have hLen : MIN_AEAD_TAG_BYTES ≤ ctLen := decide_eq_true_iff.mp (bool_and_right h)
  have h12345 := bool_and_left h123456
  have hTag := bool_and_right h123456
  have h1234 := bool_and_left h12345
  have hN := bool_and_right h12345
  have h123 := bool_and_left h1234
  have hPn := bool_and_right h1234
  have h12 := bool_and_left h123
  have hDh := bool_and_right h123
  exact ⟨bool_and_left h12, bool_and_right h12, hDh, hPn, hN, hTag, hLen⟩

/-- Pillar P3 Aggregate Safety Theorem. -/
theorem p3_all_safe (compEpoch healEpoch evalEpoch ctLen : Nat)
    (ephFresh dhValid rkRekeyed ikA ikB hdrDh hdrPn hdrN tagOk : Bool)
    (h5 : rc05CheckPcsHealing compEpoch healEpoch evalEpoch ephFresh dhValid rkRekeyed = true)
    (h6 : rc06CheckAdBinding ikA ikB hdrDh hdrPn hdrN tagOk ctLen = true) :
    Rc05PcsHealingSpec compEpoch healEpoch evalEpoch ephFresh dhValid rkRekeyed ∧
    Rc06AdHeaderBindingSpec ikA ikB hdrDh hdrPn hdrN tagOk ctLen :=
  ⟨rc05_pcs_healing_sound compEpoch healEpoch evalEpoch ephFresh dhValid rkRekeyed h5,
   rc06_ad_header_binding_sound ikA ikB hdrDh hdrPn hdrN tagOk ctLen h6⟩

end RatchetCert.Proofs.PcsAndAdBinding
