/-
  Negative control neg_08_dh_rollback.lean — MUST FAIL typechecking.
  Attempts to certify a cross-epoch DH rollback `hdrGen = 4 < curGen = 5` with forged `pn` (W8 witness).
-/
import RatchetCert.Spec.ConstantTimeAndRollback

open RatchetCert.Spec.ConstantTimeAndRollback

theorem neg_08_must_fail : rc08CheckRollbackAndPrevChain 5 4 0 99999 100 = true := by decide
