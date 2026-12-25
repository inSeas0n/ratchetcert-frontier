/-
  Negative control neg_05_pcs_unhealed.lean — MUST FAIL typechecking.
  Attempts to certify PCS healing on (comp=2, heal=3, eval=5) without fresh ephemeral DH or RK rekey (W5 witness).
-/
import RatchetCert.Spec.PcsAndAdBinding

open RatchetCert.Spec.PcsAndAdBinding

theorem neg_05_must_fail : rc05CheckPcsHealing 2 3 5 false true false = true := by decide
