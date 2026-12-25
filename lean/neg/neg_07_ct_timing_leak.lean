/-
  Negative control neg_07_ct_timing_leak.lean — MUST FAIL typechecking.
  Attempts to certify constant-time verification when a secret-dependent branch occurs (W7 witness).
-/
import RatchetCert.Spec.ConstantTimeAndRollback

open RatchetCert.Spec.ConstantTimeAndRollback

theorem neg_07_must_fail : rc07CheckCtAndDh true 1 false false 16 = true := by decide
