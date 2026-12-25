/-
  Negative control neg_03_skip_dos.lean — MUST FAIL typechecking.
  Attempts to certify a skipped-key DoS jump `msgN = 1001 > MAX_SKIP = 1000` (W3 witness).
-/
import RatchetCert.Spec.SkippedKeysAndErasure

open RatchetCert.Spec.SkippedKeysAndErasure

theorem neg_03_must_fail : rc03CheckSkippedKeys 0 1001 0 false = true := by decide
