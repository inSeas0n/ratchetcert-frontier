/-
  Negative control neg_01_pqxdh_zero_dh.lean — MUST FAIL typechecking.
  Attempts to certify PQXDH with an all-zero DH shared secret (W1 witness).
-/
import RatchetCert.Spec.PqxdhAndCounters

open RatchetCert.Spec.PqxdhAndCounters

theorem neg_01_must_fail : rc01CheckPqxdh false true true true 128 32 = true := by decide
