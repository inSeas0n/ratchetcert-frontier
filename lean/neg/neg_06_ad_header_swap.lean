/-
  Negative control neg_06_ad_header_swap.lean — MUST FAIL typechecking.
  Attempts to certify AEAD AD binding with an unbound `hdrDh` header field (W6 witness).
-/
import RatchetCert.Spec.PcsAndAdBinding

open RatchetCert.Spec.PcsAndAdBinding

theorem neg_06_must_fail : rc06CheckAdBinding true true false true false true 48 = true := by decide
