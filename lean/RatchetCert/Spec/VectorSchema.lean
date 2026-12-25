/-
  RatchetCert.Spec.VectorSchema — 160 Balanced Golden Parity Vectors (80 Accept + 80 Reject,
  20 per Invariant RC01-RC08) with `ConstellationCore.WireJson` Serialization &
  `ConstellationCore.BugCert.ParityRow` Machine-Checked Self-Parity.
  Strictly Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, 0 sorry).
-/
import Vendor.ConstellationCoreSingle
import RatchetCert.Spec.PqxdhAndCounters
import RatchetCert.Spec.SkippedKeysAndErasure
import RatchetCert.Spec.PcsAndAdBinding
import RatchetCert.Spec.ConstantTimeAndRollback

namespace RatchetCert.Spec.VectorSchema

open ConstellationCore.CryptoPrim
open ConstellationCore.WireJson
open ConstellationCore.BugCert
open RatchetCert.Spec.PqxdhAndCounters
open RatchetCert.Spec.SkippedKeysAndErasure
open RatchetCert.Spec.PcsAndAdBinding
open RatchetCert.Spec.ConstantTimeAndRollback

/-- Tagged golden-vector payload across all 8 decidable invariants `RC01`-`RC08`. -/
inductive GoldenCase where
  | rc01 (dhNz kemNz trBound domValid : Bool) (dhBytes kemBytes : Nat)
  | rc02 (e1 n1 e2 n2 : Nat)
  | rc03 (nr msgN stored : Nat) (replayed : Bool)
  | rc04 (targetStep compStep : Nat) (ckErased mkErased noSpill : Bool)
  | rc05 (compEpoch healEpoch evalEpoch : Nat) (ephFresh dhValid rkRekeyed : Bool)
  | rc06 (ikA ikB hdrDh hdrPn hdrN tagOk : Bool) (ctLen : Nat)
  | rc07 (ctCmp : Bool) (secBranches : Nat) (dhZero dhSmall : Bool) (tagBytes : Nat)
  | rc08 (curGen hdrGen prevNr pn stored : Nat)
deriving DecidableEq, Repr

/-- Canonical Golden Vector entry emitted to `artifacts/golden_vectors.json`. -/
structure GoldenVector where
  rowId : Nat
  id : String
  label : String
  invariant : String
  expected : Bool
  payload : GoldenCase
deriving DecidableEq, Repr

/-- Exact Lean reference evaluator for any `GoldenCase`. -/
def evalCase : GoldenCase → Bool
  | .rc01 a b c d db kb => rc01CheckPqxdh a b c d db kb
  | .rc02 e1 n1 e2 n2 => rc02CheckCounterOrder e1 n1 e2 n2
  | .rc03 nr msgN stored rep => rc03CheckSkippedKeys nr msgN stored rep
  | .rc04 ts cs ck mk ns => rc04CheckForwardErasure ts cs ck mk ns
  | .rc05 ce he ee ef dv rk => rc05CheckPcsHealing ce he ee ef dv rk
  | .rc06 a b dh pn n tok ctl => rc06CheckAdBinding a b dh pn n tok ctl
  | .rc07 ct sb dz ds tb => rc07CheckCtAndDh ct sb dz ds tb
  | .rc08 cg hg pnr pn st => rc08CheckRollbackAndPrevChain cg hg pnr pn st

def toParityRow (v : GoldenVector) : ParityRow :=
  ⟨v.rowId, evalCase v.payload, v.expected⟩

def toParityRows (vs : List GoldenVector) : List ParityRow :=
  vs.map toParityRow

def countExpected (target : Bool) : List GoldenVector → Nat
  | [] => 0
  | v :: vs => (if v.expected == target then 1 else 0) + countExpected target vs

/-! ### Bank 1: RC01 PQXDH Hybrid Key Schedule & Transcript Binding (10 unique accept + 10 unique reject) -/
def bankRC01 : List GoldenVector :=
  [ ⟨  1, "RC01-A01", "rc01_3dh_mlkem1024",       "RC01", true,  .rc01 true true true true  96 32⟩,
    ⟨  2, "RC01-A02", "rc01_4dh_opk_mlkem1024",   "RC01", true,  .rc01 true true true true 128 32⟩,
    ⟨  3, "RC01-A03", "rc01_3dh_kem48",           "RC01", true,  .rc01 true true true true  96 48⟩,
    ⟨  4, "RC01-A04", "rc01_4dh_kem48",           "RC01", true,  .rc01 true true true true 128 48⟩,
    ⟨  5, "RC01-A05", "rc01_3dh_kem64",           "RC01", true,  .rc01 true true true true  96 64⟩,
    ⟨  6, "RC01-A06", "rc01_4dh_kem64",           "RC01", true,  .rc01 true true true true 128 64⟩,
    ⟨  7, "RC01-A07", "rc01_5dh_ext_kem32",       "RC01", true,  .rc01 true true true true 160 32⟩,
    ⟨  8, "RC01-A08", "rc01_6dh_ext_kem32",       "RC01", true,  .rc01 true true true true 192 32⟩,
    ⟨  9, "RC01-A09", "rc01_4dh_kem96",           "RC01", true,  .rc01 true true true true 128 96⟩,
    ⟨ 10, "RC01-A10", "rc01_8dh_kem64",           "RC01", true,  .rc01 true true true true 256 64⟩,
    ⟨ 11, "RC01-R01", "rc01_w1_downgrade_both",   "RC01", false, .rc01 true false false true 128 32⟩,
    ⟨ 12, "RC01-R02", "rc01_missing_kem",         "RC01", false, .rc01 true false true true 128 32⟩,
    ⟨ 13, "RC01-R03", "rc01_missing_transcript",  "RC01", false, .rc01 true true false true 128 32⟩,
    ⟨ 14, "RC01-R04", "rc01_zero_dh_secret",      "RC01", false, .rc01 false true true true 128 32⟩,
    ⟨ 15, "RC01-R05", "rc01_bad_hkdf_domain",     "RC01", false, .rc01 true true true false 128 32⟩,
    ⟨ 16, "RC01-R06", "rc01_short_dh_64b",        "RC01", false, .rc01 true true true true  64 32⟩,
    ⟨ 17, "RC01-R07", "rc01_short_kem_16b",       "RC01", false, .rc01 true true true true 128 16⟩,
    ⟨ 18, "RC01-R08", "rc01_zero_dh_and_kem",     "RC01", false, .rc01 false false true true  96 32⟩,
    ⟨ 19, "RC01-R09", "rc01_all_false_zero_len",  "RC01", false, .rc01 false false false false 0  0⟩,
    ⟨ 20, "RC01-R10", "rc01_dh_95b_boundary",     "RC01", false, .rc01 true true true true  95 32⟩ ]

/-! ### Bank 2: RC02 Strict Monotonic Chain Counters & Zero AEAD Reuse (10 accept + 10 reject) -/
def bankRC02 : List GoldenVector :=
  [ ⟨ 21, "RC02-A01", "rc02_same_ep_0_to_1",      "RC02", true,  .rc02 0 0 0 1⟩,
    ⟨ 22, "RC02-A02", "rc02_same_ep_41_to_42",    "RC02", true,  .rc02 0 41 0 42⟩,
    ⟨ 23, "RC02-A03", "rc02_next_ep_reset_0",     "RC02", true,  .rc02 0 100 1 0⟩,
    ⟨ 24, "RC02-A04", "rc02_high_ep_step",        "RC02", true,  .rc02 99 500 99 501⟩,
    ⟨ 25, "RC02-A05", "rc02_max_minus1_to_max",   "RC02", true,  .rc02 0 (MAX_CHAIN_MSG - 1) 0 MAX_CHAIN_MSG⟩,
    ⟨ 26, "RC02-A06", "rc02_ep_jump_1_to_5",      "RC02", true,  .rc02 1 999 5 0⟩,
    ⟨ 27, "RC02-A07", "rc02_ep_max_minus1_next",  "RC02", true,  .rc02 7 (MAX_CHAIN_MSG - 1) 8 0⟩,
    ⟨ 28, "RC02-A08", "rc02_skip_step_10_to_25",  "RC02", true,  .rc02 3 10 3 25⟩,
    ⟨ 29, "RC02-A09", "rc02_large_ep_advance",    "RC02", true,  .rc02 1000 0 1001 1⟩,
    ⟨ 30, "RC02-A10", "rc02_ep_2_n_1000_to_2000", "RC02", true,  .rc02 2 1000 2 2000⟩,
    ⟨ 31, "RC02-R01", "rc02_w2_u32_wrap_to_0",    "RC02", false, .rc02 0 MAX_CHAIN_MSG 0 0⟩,
    ⟨ 32, "RC02-R02", "rc02_exact_duplicate",     "RC02", false, .rc02 0 42 0 42⟩,
    ⟨ 33, "RC02-R03", "rc02_same_ep_backward",    "RC02", false, .rc02 2 50 2 49⟩,
    ⟨ 34, "RC02-R04", "rc02_ep_rollback",         "RC02", false, .rc02 5 10 4 99⟩,
    ⟨ 35, "RC02-R05", "rc02_n1_at_max_next_ep",   "RC02", false, .rc02 1 MAX_CHAIN_MSG 2 0⟩,
    ⟨ 36, "RC02-R06", "rc02_n2_exceeds_max",      "RC02", false, .rc02 0 10 0 POW32⟩,
    ⟨ 37, "RC02-R07", "rc02_n1_exceeds_max",      "RC02", false, .rc02 0 POW32 1 0⟩,
    ⟨ 38, "RC02-R08", "rc02_zero_zero_dup",       "RC02", false, .rc02 0 0 0 0⟩,
    ⟨ 39, "RC02-R09", "rc02_ep_rollback_same_n",  "RC02", false, .rc02 10 5 9 5⟩,
    ⟨ 40, "RC02-R10", "rc02_both_exceed_u32",     "RC02", false, .rc02 0 POW32 0 (POW32 + 1)⟩ ]

/-! ### Bank 3: RC03 Bounded Single-Use Skipped-Message-Key Table (10 accept + 10 reject) -/
def bankRC03 : List GoldenVector :=
  [ ⟨ 41, "RC03-A01", "rc03_in_order_0",          "RC03", true,  .rc03 0 0 0 false⟩,
    ⟨ 42, "RC03-A02", "rc03_small_gap_7",         "RC03", true,  .rc03 5 12 100 false⟩,
    ⟨ 43, "RC03-A03", "rc03_exact_max_skip",      "RC03", true,  .rc03 0 1000 0 false⟩,
    ⟨ 44, "RC03-A04", "rc03_exact_max_stored",    "RC03", true,  .rc03 0 1000 1000 false⟩,
    ⟨ 45, "RC03-A05", "rc03_stored_2000_gap_0",   "RC03", true,  .rc03 50 50 2000 false⟩,
    ⟨ 46, "RC03-A06", "rc03_stored_1999_gap_1",   "RC03", true,  .rc03 10 11 1999 false⟩,
    ⟨ 47, "RC03-A07", "rc03_high_nr_gap_500",     "RC03", true,  .rc03 10000 10500 500 false⟩,
    ⟨ 48, "RC03-A08", "rc03_mid_gap_250",         "RC03", true,  .rc03 200 450 1750 false⟩,
    ⟨ 49, "RC03-A09", "rc03_stored_1500_gap_500", "RC03", true,  .rc03 0 500 1500 false⟩,
    ⟨ 50, "RC03-A10", "rc03_gap_999_stored_1001", "RC03", true,  .rc03 1 1000 1001 false⟩,
    ⟨ 51, "RC03-R01", "rc03_w3_dos_and_replay",   "RC03", false, .rc03 0 50000 1950 true⟩,
    ⟨ 52, "RC03-R02", "rc03_skip_1001_over",      "RC03", false, .rc03 0 1001 0 false⟩,
    ⟨ 53, "RC03-R03", "rc03_m1_stored_overflow",  "RC03", false, .rc03 0 500 1600 false⟩,
    ⟨ 54, "RC03-R04", "rc03_replayed_in_order",   "RC03", false, .rc03 5 5 10 true⟩,
    ⟨ 55, "RC03-R05", "rc03_msg_below_nr",        "RC03", false, .rc03 10 9 0 false⟩,
    ⟨ 56, "RC03-R06", "rc03_stored_2001_gap_0",   "RC03", false, .rc03 0 0 2001 false⟩,
    ⟨ 57, "RC03-R07", "rc03_stored_1999_gap_2",   "RC03", false, .rc03 0 2 1999 false⟩,
    ⟨ 58, "RC03-R08", "rc03_replayed_valid_gap",  "RC03", false, .rc03 0 100 100 true⟩,
    ⟨ 59, "RC03-R09", "rc03_huge_skip_unreplay",  "RC03", false, .rc03 5 5000 0 false⟩,
    ⟨ 60, "RC03-R10", "rc03_stored_1001_gap_1k",  "RC03", false, .rc03 0 1000 1001 false⟩ ]

/-! ### Bank 4: RC04 Forward Secrecy & Machine-Code Key Erasure (10 accept + 10 reject) -/
def bankRC04 : List GoldenVector :=
  [ ⟨ 61, "RC04-A01", "rc04_step_5_lt_10",        "RC04", true,  .rc04 5 10 true true true⟩,
    ⟨ 62, "RC04-A02", "rc04_step_0_lt_1",         "RC04", true,  .rc04 0 1 true true true⟩,
    ⟨ 63, "RC04-A03", "rc04_step_99_lt_100",      "RC04", true,  .rc04 99 100 true true true⟩,
    ⟨ 64, "RC04-A04", "rc04_step_0_lt_500",       "RC04", true,  .rc04 0 500 true true true⟩,
    ⟨ 65, "RC04-A05", "rc04_step_1000_lt_2000",   "RC04", true,  .rc04 1000 2000 true true true⟩,
    ⟨ 66, "RC04-A06", "rc04_step_1_lt_2",         "RC04", true,  .rc04 1 2 true true true⟩,
    ⟨ 67, "RC04-A07", "rc04_step_42_lt_100",      "RC04", true,  .rc04 42 100 true true true⟩,
    ⟨ 68, "RC04-A08", "rc04_step_7_lt_8",         "RC04", true,  .rc04 7 8 true true true⟩,
    ⟨ 69, "RC04-A09", "rc04_step_500_lt_501",     "RC04", true,  .rc04 500 501 true true true⟩,
    ⟨ 70, "RC04-A10", "rc04_step_12345_lt_99999", "RC04", true,  .rc04 12345 99999 true true true⟩,
    ⟨ 71, "RC04-R01", "rc04_w4_dse_mk_and_spill", "RC04", false, .rc04 5 10 true false false⟩,
    ⟨ 72, "RC04-R02", "rc04_mk_not_erased",       "RC04", false, .rc04 5 10 true false true⟩,
    ⟨ 73, "RC04-R03", "rc04_stack_spill_leak",    "RC04", false, .rc04 5 10 true true false⟩,
    ⟨ 74, "RC04-R04", "rc04_ck_not_erased",       "RC04", false, .rc04 5 10 false true true⟩,
    ⟨ 75, "RC04-R05", "rc04_same_step_equal",     "RC04", false, .rc04 10 10 true true true⟩,
    ⟨ 76, "RC04-R06", "rc04_future_step_gt_comp", "RC04", false, .rc04 12 10 true true true⟩,
    ⟨ 77, "RC04-R07", "rc04_zero_eq_zero",        "RC04", false, .rc04 0 0 true true true⟩,
    ⟨ 78, "RC04-R08", "rc04_all_flags_false",     "RC04", false, .rc04 1 5 false false false⟩,
    ⟨ 79, "RC04-R09", "rc04_ck_and_spill_bad",    "RC04", false, .rc04 2 9 false true false⟩,
    ⟨ 80, "RC04-R10", "rc04_ck_and_mk_bad",       "RC04", false, .rc04 3 9 false false true⟩ ]

/-! ### Bank 5: RC05 Post-Compromise Security (PCS) Healing (10 accept + 10 reject) -/
def bankRC05 : List GoldenVector :=
  [ ⟨ 81, "RC05-A01", "rc05_heal_2_3_4",          "RC05", true,  .rc05 2 3 4 true true true⟩,
    ⟨ 82, "RC05-A02", "rc05_heal_0_1_1",          "RC05", true,  .rc05 0 1 1 true true true⟩,
    ⟨ 83, "RC05-A03", "rc05_heal_5_6_10",         "RC05", true,  .rc05 5 6 10 true true true⟩,
    ⟨ 84, "RC05-A04", "rc05_heal_10_15_20",       "RC05", true,  .rc05 10 15 20 true true true⟩,
    ⟨ 85, "RC05-A05", "rc05_heal_1_2_2",          "RC05", true,  .rc05 1 2 2 true true true⟩,
    ⟨ 86, "RC05-A06", "rc05_heal_99_100_100",     "RC05", true,  .rc05 99 100 100 true true true⟩,
    ⟨ 87, "RC05-A07", "rc05_heal_0_5_50",         "RC05", true,  .rc05 0 5 50 true true true⟩,
    ⟨ 88, "RC05-A08", "rc05_heal_3_4_100",        "RC05", true,  .rc05 3 4 100 true true true⟩,
    ⟨ 89, "RC05-A09", "rc05_heal_7_8_9",          "RC05", true,  .rc05 7 8 9 true true true⟩,
    ⟨ 90, "RC05-A10", "rc05_heal_50_51_51",       "RC05", true,  .rc05 50 51 51 true true true⟩,
    ⟨ 91, "RC05-R01", "rc05_w5_stalled_no_dh",    "RC05", false, .rc05 2 2 5 false true false⟩,
    ⟨ 92, "RC05-R02", "rc05_heal_eq_comp",        "RC05", false, .rc05 2 2 5 true true true⟩,
    ⟨ 93, "RC05-R03", "rc05_eval_before_heal",    "RC05", false, .rc05 2 4 3 true true true⟩,
    ⟨ 94, "RC05-R04", "rc05_stale_ephemeral",     "RC05", false, .rc05 2 3 4 false true true⟩,
    ⟨ 95, "RC05-R05", "rc05_degenerate_dh",       "RC05", false, .rc05 2 3 4 true false true⟩,
    ⟨ 96, "RC05-R06", "rc05_rk_not_rekeyed",      "RC05", false, .rc05 2 3 4 true true false⟩,
    ⟨ 97, "RC05-R07", "rc05_heal_before_comp",    "RC05", false, .rc05 5 3 6 true true true⟩,
    ⟨ 98, "RC05-R08", "rc05_all_zero_epochs",     "RC05", false, .rc05 0 0 0 true true true⟩,
    ⟨ 99, "RC05-R09", "rc05_all_flags_false",     "RC05", false, .rc05 1 2 3 false false false⟩,
    ⟨100, "RC05-R10", "rc05_eval_eq_comp",        "RC05", false, .rc05 4 5 4 true true true⟩ ]

/-! ### Bank 6: RC06 Associated Data (`AD = IK_A || IK_B || header`) & Tag Integrity (10 + 10) -/
def bankRC06 : List GoldenVector :=
  [ ⟨101, "RC06-A01", "rc06_exact_16_tag_only",   "RC06", true,  .rc06 true true true true true true 16⟩,
    ⟨102, "RC06-A02", "rc06_typical_48b",         "RC06", true,  .rc06 true true true true true true 48⟩,
    ⟨103, "RC06-A03", "rc06_17b_min_payload",     "RC06", true,  .rc06 true true true true true true 17⟩,
    ⟨104, "RC06-A04", "rc06_64b_frame",           "RC06", true,  .rc06 true true true true true true 64⟩,
    ⟨105, "RC06-A05", "rc06_128b_frame",          "RC06", true,  .rc06 true true true true true true 128⟩,
    ⟨106, "RC06-A06", "rc06_256b_frame",          "RC06", true,  .rc06 true true true true true true 256⟩,
    ⟨107, "RC06-A07", "rc06_512b_frame",          "RC06", true,  .rc06 true true true true true true 512⟩,
    ⟨108, "RC06-A08", "rc06_1024b_frame",         "RC06", true,  .rc06 true true true true true true 1024⟩,
    ⟨109, "RC06-A09", "rc06_4096b_frame",         "RC06", true,  .rc06 true true true true true true 4096⟩,
    ⟨110, "RC06-A10", "rc06_65536b_frame",        "RC06", true,  .rc06 true true true true true true 65536⟩,
    ⟨111, "RC06-R01", "rc06_w6_ikb_and_hdrn",     "RC06", false, .rc06 true false true true false true 48⟩,
    ⟨112, "RC06-R02", "rc06_ik_a_mismatch",       "RC06", false, .rc06 false true true true true true 48⟩,
    ⟨113, "RC06-R03", "rc06_ik_b_mismatch",       "RC06", false, .rc06 true false true true true true 48⟩,
    ⟨114, "RC06-R04", "rc06_hdr_dh_mismatch",     "RC06", false, .rc06 true true false true true true 48⟩,
    ⟨115, "RC06-R05", "rc06_hdr_pn_mismatch",     "RC06", false, .rc06 true true true false true true 48⟩,
    ⟨116, "RC06-R06", "rc06_hdr_n_mismatch",      "RC06", false, .rc06 true true true true false true 48⟩,
    ⟨117, "RC06-R07", "rc06_bad_aead_tag",        "RC06", false, .rc06 true true true true true false 48⟩,
    ⟨118, "RC06-R08", "rc06_truncated_15b",       "RC06", false, .rc06 true true true true true true 15⟩,
    ⟨119, "RC06-R09", "rc06_empty_0b",            "RC06", false, .rc06 true true true true true true 0⟩,
    ⟨120, "RC06-R10", "rc06_all_bad",             "RC06", false, .rc06 false false false false false false 8⟩ ]

/-! ### Bank 7: RC07 Constant-Time Tag Compare & RFC 7748 All-Zero/Small-Order DH (10 unique + 10 unique) -/
def bankRC07 : List GoldenVector :=
  [ ⟨121, "RC07-A01", "rc07_ct_tag_16b",          "RC07", true,  .rc07 true 0 false false  16⟩,
    ⟨122, "RC07-A02", "rc07_ct_tag_20b",          "RC07", true,  .rc07 true 0 false false  20⟩,
    ⟨123, "RC07-A03", "rc07_ct_tag_24b",          "RC07", true,  .rc07 true 0 false false  24⟩,
    ⟨124, "RC07-A04", "rc07_ct_tag_28b",          "RC07", true,  .rc07 true 0 false false  28⟩,
    ⟨125, "RC07-A05", "rc07_ct_tag_32b",          "RC07", true,  .rc07 true 0 false false  32⟩,
    ⟨126, "RC07-A06", "rc07_ct_tag_40b",          "RC07", true,  .rc07 true 0 false false  40⟩,
    ⟨127, "RC07-A07", "rc07_ct_tag_48b",          "RC07", true,  .rc07 true 0 false false  48⟩,
    ⟨128, "RC07-A08", "rc07_ct_tag_56b",          "RC07", true,  .rc07 true 0 false false  56⟩,
    ⟨129, "RC07-A09", "rc07_ct_tag_64b",          "RC07", true,  .rc07 true 0 false false  64⟩,
    ⟨130, "RC07-A10", "rc07_ct_tag_128b",         "RC07", true,  .rc07 true 0 false false 128⟩,
    ⟨131, "RC07-R01", "rc07_w7_one_secret_br",    "RC07", false, .rc07 true 1 false false  16⟩,
    ⟨132, "RC07-R02", "rc07_non_ct_memcmp",       "RC07", false, .rc07 false 0 false false 16⟩,
    ⟨133, "RC07-R03", "rc07_short_tag_15b",       "RC07", false, .rc07 true 0 false false  15⟩,
    ⟨134, "RC07-R04", "rc07_all_zero_dh_secret",  "RC07", false, .rc07 true 0 true false   32⟩,
    ⟨135, "RC07-R05", "rc07_small_order_point",   "RC07", false, .rc07 true 0 false true   32⟩,
    ⟨136, "RC07-R06", "rc07_zero_and_small",      "RC07", false, .rc07 true 0 true true    32⟩,
    ⟨137, "RC07-R07", "rc07_two_secret_branches", "RC07", false, .rc07 true 2 false false  32⟩,
    ⟨138, "RC07-R08", "rc07_non_ct_and_zero_dh",  "RC07", false, .rc07 false 0 true false  16⟩,
    ⟨139, "RC07-R09", "rc07_branch_and_small",    "RC07", false, .rc07 true 4 false true   24⟩,
    ⟨140, "RC07-R10", "rc07_empty_tag_0b",        "RC07", false, .rc07 true 0 false false   0⟩ ]

/-! ### Bank 8: RC08 Cross-Epoch DH-Ratchet Rollback & `prev_chain_len` Bound (10 + 10) -/
def bankRC08 : List GoldenVector :=
  [ ⟨141, "RC08-A01", "rc08_gen_0_to_1_clean",    "RC08", true,  .rc08 0 1 0 0 0⟩,
    ⟨142, "RC08-A02", "rc08_gen_5_to_6_gap_10",   "RC08", true,  .rc08 5 6 0 10 100⟩,
    ⟨143, "RC08-A03", "rc08_exact_max_skip",      "RC08", true,  .rc08 1 2 0 1000 0⟩,
    ⟨144, "RC08-A04", "rc08_exact_max_stored",    "RC08", true,  .rc08 3 4 50 1050 1000⟩,
    ⟨145, "RC08-A05", "rc08_full_table_zero_gap", "RC08", true,  .rc08 10 11 42 42 2000⟩,
    ⟨146, "RC08-A06", "rc08_gen_99_to_100",       "RC08", true,  .rc08 99 100 20 120 1900⟩,
    ⟨147, "RC08-A07", "rc08_high_prev_nr",        "RC08", true,  .rc08 20 21 5000 5500 1500⟩,
    ⟨148, "RC08-A08", "rc08_gap_1_stored_1999",   "RC08", true,  .rc08 7 8 10 11 1999⟩,
    ⟨149, "RC08-A09", "rc08_gen_500_to_501",      "RC08", true,  .rc08 500 501 0 250 1750⟩,
    ⟨150, "RC08-A10", "rc08_gap_999_stored_1001", "RC08", true,  .rc08 2 3 1 1000 1001⟩,
    ⟨151, "RC08-R01", "rc08_w8_rollback_and_dos", "RC08", false, .rc08 5 4 0 99999 100⟩,
    ⟨152, "RC08-R02", "rc08_m2_same_gen_replay",  "RC08", false, .rc08 5 5 0 10 100⟩,
    ⟨153, "RC08-R03", "rc08_gen_skip_by_2",       "RC08", false, .rc08 5 7 0 10 100⟩,
    ⟨154, "RC08-R04", "rc08_pn_below_prev_nr",    "RC08", false, .rc08 5 6 20 19 0⟩,
    ⟨155, "RC08-R05", "rc08_pn_gap_1001",         "RC08", false, .rc08 5 6 0 1001 0⟩,
    ⟨156, "RC08-R06", "rc08_stored_overflow",     "RC08", false, .rc08 5 6 0 500 1600⟩,
    ⟨157, "RC08-R07", "rc08_older_gen_0_vs_5",    "RC08", false, .rc08 5 0 0 0 0⟩,
    ⟨158, "RC08-R08", "rc08_stored_2001_gap_0",   "RC08", false, .rc08 1 2 0 0 2001⟩,
    ⟨159, "RC08-R09", "rc08_gen_10_to_9",         "RC08", false, .rc08 10 9 5 5 10⟩,
    ⟨160, "RC08-R10", "rc08_stored_1999_gap_2",   "RC08", false, .rc08 4 5 0 2 1999⟩ ]

/-- All 160 balanced golden vectors (`80` accept + `80` reject). -/
def allGoldenVectors : List GoldenVector :=
  bankRC01 ++ bankRC02 ++ bankRC03 ++ bankRC04 ++
  bankRC05 ++ bankRC06 ++ bankRC07 ++ bankRC08

/-! ### Zero-Axiom Chunked Length, Balance & Self-Parity Proofs (`[]`, 0 `Classical.choice`) -/
private theorem len_append (xs ys : List GoldenVector) :
    (xs ++ ys).length = xs.length + ys.length := List.length_append

private theorem countExpected_append (t : Bool) (xs ys : List GoldenVector) :
    countExpected t (xs ++ ys) = countExpected t xs + countExpected t ys := by
  induction xs with
  | nil =>
    show countExpected t ys = 0 + countExpected t ys
    rw [Nat.zero_add]
  | cons v vs ih =>
    show (if v.expected == t then 1 else 0) + countExpected t (vs ++ ys) =
         ((if v.expected == t then 1 else 0) + countExpected t vs) + countExpected t ys
    rw [ih, Nat.add_assoc]

private theorem allParityMatch_append (xs ys : List GoldenVector)
    (hx : allParityMatch (toParityRows xs) = true)
    (hy : allParityMatch (toParityRows ys) = true) :
    allParityMatch (toParityRows (xs ++ ys)) = true := by
  induction xs with
  | nil => exact hy
  | cons v vs ih =>
    show (parityRowOk (toParityRow v) && allParityMatch (toParityRows (vs ++ ys))) = true
    rw [ConstellationCore.CertComb.bool_and_left hx, ih (ConstellationCore.CertComb.bool_and_right hx)]
    rfl

private theorem bankRC01_ok : bankRC01.length = 20 ∧ countExpected true bankRC01 = 10 ∧
    countExpected false bankRC01 = 10 ∧ allParityMatch (toParityRows bankRC01) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankRC02_ok : bankRC02.length = 20 ∧ countExpected true bankRC02 = 10 ∧
    countExpected false bankRC02 = 10 ∧ allParityMatch (toParityRows bankRC02) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankRC03_ok : bankRC03.length = 20 ∧ countExpected true bankRC03 = 10 ∧
    countExpected false bankRC03 = 10 ∧ allParityMatch (toParityRows bankRC03) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankRC04_ok : bankRC04.length = 20 ∧ countExpected true bankRC04 = 10 ∧
    countExpected false bankRC04 = 10 ∧ allParityMatch (toParityRows bankRC04) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankRC05_ok : bankRC05.length = 20 ∧ countExpected true bankRC05 = 10 ∧
    countExpected false bankRC05 = 10 ∧ allParityMatch (toParityRows bankRC05) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankRC06_ok : bankRC06.length = 20 ∧ countExpected true bankRC06 = 10 ∧
    countExpected false bankRC06 = 10 ∧ allParityMatch (toParityRows bankRC06) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankRC07_ok : bankRC07.length = 20 ∧ countExpected true bankRC07 = 10 ∧
    countExpected false bankRC07 = 10 ∧ allParityMatch (toParityRows bankRC07) = true := ⟨rfl, rfl, rfl, rfl⟩
private theorem bankRC08_ok : bankRC08.length = 20 ∧ countExpected true bankRC08 = 10 ∧
    countExpected false bankRC08 = 10 ∧ allParityMatch (toParityRows bankRC08) = true := ⟨rfl, rfl, rfl, rfl⟩

theorem golden_vectors_count : allGoldenVectors.length = 160 := by
  unfold allGoldenVectors
  rw [len_append, len_append, len_append, len_append, len_append, len_append, len_append,
      bankRC01_ok.1, bankRC02_ok.1, bankRC03_ok.1, bankRC04_ok.1,
      bankRC05_ok.1, bankRC06_ok.1, bankRC07_ok.1, bankRC08_ok.1]

theorem golden_vectors_balanced :
    countExpected true allGoldenVectors = 80 ∧ countExpected false allGoldenVectors = 80 := by
  unfold allGoldenVectors
  constructor
  · rw [countExpected_append, countExpected_append, countExpected_append, countExpected_append,
        countExpected_append, countExpected_append, countExpected_append,
        bankRC01_ok.2.1, bankRC02_ok.2.1, bankRC03_ok.2.1, bankRC04_ok.2.1,
        bankRC05_ok.2.1, bankRC06_ok.2.1, bankRC07_ok.2.1, bankRC08_ok.2.1]
  · rw [countExpected_append, countExpected_append, countExpected_append, countExpected_append,
        countExpected_append, countExpected_append, countExpected_append,
        bankRC01_ok.2.2.1, bankRC02_ok.2.2.1, bankRC03_ok.2.2.1, bankRC04_ok.2.2.1,
        bankRC05_ok.2.2.1, bankRC06_ok.2.2.1, bankRC07_ok.2.2.1, bankRC08_ok.2.2.1]

theorem golden_vectors_self_parity :
    allParityMatch (toParityRows allGoldenVectors) = true := by
  unfold allGoldenVectors
  exact allParityMatch_append _ _
    (allParityMatch_append _ _
      (allParityMatch_append _ _
        (allParityMatch_append _ _
          (allParityMatch_append _ _
            (allParityMatch_append _ _
              (allParityMatch_append _ _ bankRC01_ok.2.2.2 bankRC02_ok.2.2.2)
              bankRC03_ok.2.2.2)
            bankRC04_ok.2.2.2)
          bankRC05_ok.2.2.2)
        bankRC06_ok.2.2.2)
      bankRC07_ok.2.2.2)
    bankRC08_ok.2.2.2

theorem golden_vectors_parity_count :
    countParityMatches (toParityRows allGoldenVectors) = 160 := by
  rw [countParityMatches_eq_length_of_allMatch _ golden_vectors_self_parity]
  unfold toParityRows
  rw [List.length_map, golden_vectors_count]

/-! ### Deterministic LF-Clean JSON Emitter via `ConstellationCore.WireJson` -/
private def paramsJson : GoldenCase → String
  | .rc01 a b c d db kb =>
    jObj [
      jField "invariant" (jStr "RC01"),
      jField "dh_shared_nonzero" (boolJson a),
      jField "pqkem_ss_nonzero" (boolJson b),
      jField "transcript_hash_bound" (boolJson c),
      jField "info_domain_valid" (boolJson d),
      jField "dh_bytes" (jNat db),
      jField "kem_bytes" (jNat kb)
    ]
  | .rc02 e1 n1 e2 n2 =>
    jObj [
      jField "invariant" (jStr "RC02"),
      jField "e1" (jNat e1), jField "n1" (jNat n1),
      jField "e2" (jNat e2), jField "n2" (jNat n2)
    ]
  | .rc03 nr msgN stored rep =>
    jObj [
      jField "invariant" (jStr "RC03"),
      jField "nr" (jNat nr), jField "msg_n" (jNat msgN),
      jField "stored" (jNat stored), jField "already_consumed" (boolJson rep)
    ]
  | .rc04 ts cs ck mk ns =>
    jObj [
      jField "invariant" (jStr "RC04"),
      jField "target_step" (jNat ts), jField "comp_step" (jNat cs),
      jField "old_ck_erased" (boolJson ck),
      jField "old_mk_erased" (boolJson mk),
      jField "no_stack_spill" (boolJson ns)
    ]
  | .rc05 ce he ee ef dv rk =>
    jObj [
      jField "invariant" (jStr "RC05"),
      jField "comp_epoch" (jNat ce), jField "heal_epoch" (jNat he),
      jField "eval_epoch" (jNat ee), jField "dh_ephemeral_fresh" (boolJson ef),
      jField "dh_non_degenerate" (boolJson dv), jField "rk_rekeyed" (boolJson rk)
    ]
  | .rc06 a b dh pn n tok ctl =>
    jObj [
      jField "invariant" (jStr "RC06"),
      jField "ik_a_match" (boolJson a), jField "ik_b_match" (boolJson b),
      jField "hdr_dh_match" (boolJson dh), jField "hdr_pn_match" (boolJson pn),
      jField "hdr_n_match" (boolJson n), jField "tag_valid" (boolJson tok),
      jField "ct_len" (jNat ctl)
    ]
  | .rc07 ct sb dz ds tb =>
    jObj [
      jField "invariant" (jStr "RC07"),
      jField "ct_tag_cmp" (boolJson ct),
      jField "secret_branch_count" (jNat sb),
      jField "dh_is_all_zero" (boolJson dz),
      jField "dh_small_order" (boolJson ds),
      jField "tag_bytes" (jNat tb)
    ]
  | .rc08 cg hg pnr pn st =>
    jObj [
      jField "invariant" (jStr "RC08"),
      jField "cur_gen" (jNat cg), jField "hdr_gen" (jNat hg),
      jField "prev_nr" (jNat pnr), jField "prev_chain_len" (jNat pn),
      jField "stored" (jNat st)
    ]

def vectorToJson (v : GoldenVector) : String :=
  jRow v.id v.label v.expected (paramsJson v.payload)

def renderAllVectors : String :=
  renderJsonArray (allGoldenVectors.map vectorToJson)

end RatchetCert.Spec.VectorSchema
