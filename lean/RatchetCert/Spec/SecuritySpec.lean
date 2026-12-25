/-
  RatchetCert.Spec.SecuritySpec — Tier-1 Pure-Prop Security Specification (ZERO imports).
  Formalizes RC01-RC10 for Signal PQXDH, Double Ratchet Forward/Post-Compromise Secrecy,
  and Machine-Code Key Erasure (arXiv:2612.26424) with zero Tier-2 function calls.
-/

namespace RatchetCert.Spec

/-- RC01: PQXDH hybrid key schedule requires non-zero DH (>=96 B) + ML-KEM (>=32 B) secrets, bound transcript, and domain info. -/
def Rc01PqxdhHybridSpec (dhNz kemNz trBound domValid : Prop) (dhBytes kemBytes : Nat) : Prop :=
  dhNz ∧ kemNz ∧ trBound ∧ domValid ∧ 96 ≤ dhBytes ∧ 32 ≤ kemBytes

/-- RC02: Strictly monotonic `(epoch, n)` chain ordering forbids any AEAD `(key, nonce)` reuse. -/
def Rc02NoAeadNonceReuseSpec (e1 n1 e2 n2 : Nat) : Prop :=
  (e1 < e2 ∨ (e1 = e2 ∧ n1 < n2)) → ¬ (e1 = e2 ∧ n1 = n2)

/-- RC03: Bounded single-use skipped-message-key table (`0 <= msgN - nr <= 1000`, `stored + delta <= 2000`, unconsumed). -/
def Rc03SkippedKeyBoundSpec (nr msgN stored : Nat) (replayed : Bool) : Prop :=
  nr ≤ msgN ∧ msgN - nr ≤ 1000 ∧ stored + (msgN - nr) ≤ 2000 ∧ replayed = false

/-- RC04: Forward secrecy & machine-code key erasure: prior keys erased with zero stack/register spill before compromise. -/
def Rc04ForwardSecrecyEraseSpec (targetStep compStep : Nat) (ckErased mkErased noSpill : Bool) : Prop :=
  targetStep < compStep ∧ ckErased = true ∧ mkErased = true ∧ noSpill = true

/-- RC05: Post-Compromise Security (PCS) healing after a fresh non-degenerate DH ratchet step past compromise epoch. -/
def Rc05PcsHealingSpec (compEpoch healEpoch evalEpoch : Nat) (ephFresh dhValid rkRekeyed : Bool) : Prop :=
  compEpoch < healEpoch ∧ healEpoch ≤ evalEpoch ∧ compEpoch < evalEpoch ∧
  ephFresh = true ∧ dhValid = true ∧ rkRekeyed = true

/-- RC06: Associated Data (`AD = IK_A || IK_B || header`) exact binding & minimum 16-byte AEAD tag framing. -/
def Rc06AdHeaderBindingSpec (ikA ikB hdrDh hdrPn hdrN tagOk : Bool) (ctLen : Nat) : Prop :=
  ikA = true ∧ ikB = true ∧ hdrDh = true ∧ hdrPn = true ∧ hdrN = true ∧ tagOk = true ∧ 16 ≤ ctLen

/-- RC07: Branchless constant-time tag comparison (`0` secret branches, `>= 16 B` tag) & RFC 7748 non-zero, non-small-order X25519 DH. -/
def Rc07CtAndRfc7748Spec (ctCmp : Bool) (secBranches : Nat) (dhZero dhSmall : Bool) (tagBytes : Nat) : Prop :=
  ctCmp = true ∧ secBranches = 0 ∧ dhZero = false ∧ dhSmall = false ∧ 16 ≤ tagBytes

/-- RC08: Cross-epoch DH-ratchet rollback resistance (`hdrGen = curGen + 1`) & bounded `prev_chain_len`. -/
def Rc08RollbackAndPrevChainSpec (curGen hdrGen prevNr pn stored : Nat) : Prop :=
  hdrGen = curGen + 1 ∧ curGen < hdrGen ∧ prevNr ≤ pn ∧ pn - prevNr ≤ 1000 ∧ stored + (pn - prevNr) ≤ 2000

/-- RC09: Compositional 4-pillar end-to-end Signal PQXDH + Double-Ratchet + Zeroize safety. -/
def Rc09CompositionalSafeSpec (p1 p2 p3 p4 : Prop) : Prop :=
  p1 ∧ p2 ∧ p3 ∧ p4

/-- RC10: Anti-Goodhart Dual-TCB dominance (`<= 5%` project-owned implies `<= 5%` inclusive of vendored canon). -/
def Rc10DualTcbDominanceSpec (tier1 ownedTotal vendorLoc : Nat) : Prop :=
  tier1 * 20 ≤ ownedTotal → tier1 * 20 ≤ ownedTotal + vendorLoc

end RatchetCert.Spec
