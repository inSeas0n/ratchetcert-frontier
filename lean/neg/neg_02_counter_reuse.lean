/-
  Negative control neg_02_counter_reuse.lean — MUST FAIL typechecking.
  Attempts to certify non-strict counter reuse `(epoch=2, n=7) -> (epoch=2, n=7)` (W2 witness).
-/
import RatchetCert.Spec.PqxdhAndCounters

open RatchetCert.Spec.PqxdhAndCounters

theorem neg_02_must_fail : rc02CheckCounterOrder 2 7 2 7 = true := by decide
