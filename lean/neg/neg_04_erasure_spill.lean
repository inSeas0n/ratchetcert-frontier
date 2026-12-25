/-
  Negative control neg_04_erasure_spill.lean — MUST FAIL typechecking.
  Attempts to certify forward secrecy when a chain key survives in a stack/register spill (W4 witness).
-/
import RatchetCert.Spec.SkippedKeysAndErasure

open RatchetCert.Spec.SkippedKeysAndErasure

theorem neg_04_must_fail : rc04CheckForwardErasure 5 10 false true false = true := by decide
