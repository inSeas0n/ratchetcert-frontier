/-
  RatchetCert.Spec.PcsAndAdBinding — Tier-2 Pillar P3: Post-Compromise Security (PCS)
  Healing via `ConstellationCore.Protocol.TransSys` (RC05) & Associated-Data (`AD`)
  Header/Tag Binding via `ConstellationCore.ByteSec` (RC06).
-/
import Vendor.ConstellationCoreSingle

namespace RatchetCert.Spec.PcsAndAdBinding

open ConstellationCore.Protocol
open ConstellationCore.ByteSec

/-- Minimum AEAD authentication tag length in bytes (`16` bytes for AES-GCM / ChaCha20-Poly1305). -/
def MIN_AEAD_TAG_BYTES : Nat := 16

/-- Decidable RC05 Post-Compromise Security (PCS) healing check after honest DH ratchet. -/
def rc05CheckPcsHealing (compEpoch healEpoch evalEpoch : Nat)
    (ephFresh dhValid rkRekeyed : Bool) : Bool :=
  decide (compEpoch < healEpoch) &&
  decide (healEpoch ≤ evalEpoch) &&
  ephFresh && dhValid && rkRekeyed

/-- Buggy RC05 mutant (W5): assumes advancing `evalEpoch > compEpoch` heals without a fresh DH ratchet step. -/
def rc05CheckPcsHealingBuggy (compEpoch _healEpoch evalEpoch : Nat)
    (_ephFresh dhValid _rkRekeyed : Bool) : Bool :=
  decide (compEpoch < evalEpoch) && dhValid

/-- Stateful Double-Ratchet session snapshot for `ConstellationCore.Protocol.TransSys`. -/
structure RatchetEpochState where
  epoch : Nat
  compromisedAt : Nat
  healed : Bool
deriving DecidableEq, Repr

/-- Monotone DH-ratchet transition system: every honest DH step advances `epoch` and latches `healed`. -/
def ratchetPcsSys (compEpoch : Nat) : TransSys RatchetEpochState where
  init := fun st => st.epoch = compEpoch ∧ st.compromisedAt = compEpoch ∧ st.healed = false
  step := fun st st' =>
    st'.compromisedAt = st.compromisedAt ∧
    ( (st'.epoch = st.epoch ∧ st'.healed = st.healed) ∨
      (st'.epoch = st.epoch + 1 ∧ st'.healed = true) )

/-- Exact Associated Data (`AD = IK_A || IK_B || header`) and ciphertext slice check via `ByteSec`. -/
def adCiphertextSliceValid (adLen ctLen frameCap : Nat) : Bool :=
  decide (MIN_AEAD_TAG_BYTES ≤ ctLen) &&
  sliceInBounds 0 (adLen + ctLen) frameCap

/-- Decidable RC06 Associated-Data (`AD = IK_A || IK_B || header`) & tag integrity check. -/
def rc06CheckAdBinding (ikA ikB hdrDh hdrPn hdrN tagOk : Bool) (ctLen : Nat) : Bool :=
  ikA && ikB && hdrDh && hdrPn && hdrN && tagOk && decide (MIN_AEAD_TAG_BYTES ≤ ctLen)

/-- Buggy RC06 mutant (W6): omits peer identity `ikB` and header fields from `AD`, enabling splice attacks. -/
def rc06CheckAdBindingBuggy (ikA _ikB _hdrDh _hdrPn _hdrN tagOk : Bool) (ctLen : Nat) : Bool :=
  ikA && tagOk && decide (MIN_AEAD_TAG_BYTES ≤ ctLen)

end RatchetCert.Spec.PcsAndAdBinding
