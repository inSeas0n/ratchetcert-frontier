# RatchetCert-Frontier (`v1.0.0`): Pure-`Init` Lean 4.37.0 Verification of Signal PQXDH, Double Ratchet & Key Erasure

**Author:** Jordan D. Endres (Independent Researcher, ORCID `0009-0007-1081-324X`, [jordanendres.com](https://jordanendres.com))  
**AI Assistance:** Gemini 4 Neon (XHigh) in Antigravity (all Lean proofs, negative controls, 3-way parity checks, C11 sanitizer runs, and 5-kernel replays were independently machine-verified)  
**Non-Affiliation:** Independent personal research; not affiliated with, endorsed by, or sponsored by Signal Messenger LLC, the authors of `arXiv:2612.26424`, Google LLC, Google DeepMind, Alphabet Inc., Springer Nature / Nature Portfolio, or Kaggle.

---

## 1. Executive Summary

`RatchetCert-Frontier` (`#98`, `v1.0.0`) delivers a self-contained, zero-Mathlib Pure-`Init` Lean `4.37.0` [5] formalization, a stdlib-only Python reference engine, and a zero-dependency C11 constant-time / volatile explicit-zeroize verification kernel covering **Signal PQXDH hybrid key establishment, Double Ratchet Forward Secrecy (FS) and Post-Compromise Security (PCS), Associated-Data (`AD`) header binding, RFC 7748 [2] low-order X25519 rejection, and explicit key-buffer erasure**, motivated by Chaudhuri et al. [1] and prior formal Signal protocol analyses by Cohn-Gordon et al. [4] together with HKDF domain separation per RFC 5869 [3].

This repository is the **first Frontier flagship built on `ConstellationCore v1.8.0`** (commit `c7649d4a`, Concept DOI `10.5281/zenodo.25448872`, `5,169` stripped code LOC, LF SHA-256 `6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9`), consuming **8/13 shared canon pillars** (`BugCert`, `ByteSec`, `CertComb`, `CryptoPrim`, `MemLayout`, `PairwiseWitness`, `Protocol`, `WireJson`; `24` canon references, `0` duplicate candidates, `PIN_VERIFIED`, `matches_latest_core: true`).

Key machine-checked verification metrics (all executed at `0 B` GPU):

- **Pure-`Init` Lean `4.37.0` Proof Tower:** `17` positive modules (`16` project-owned + `1` verbatim vendored `ConstellationCoreSingle.lean`, `51/51` Lake jobs) proving **`66/66` project-owned public theorems** (`34` zero-axiom `[]`, `32` `[propext]`-only; `0` `sorryAx`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `native_decide`).
- **Palomar 5-Kernel Replay:** `lean/Challenge.lean` restates `11` anonymous headline examples and axiom-pins **`42` headline theorems** (`18 []` + `24 [propext]`), replayed across **5/5 independent Lean 4 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`).
- **Constructive `BugCert` Disproofs & Negative Controls:** **`10/10`** guarded universal clean-safety proofs and constructive mutant disproofs (`W1`–`W8` + `M1`–`M2`) plus **`8/8`** lowercase failing kernel controls (`lean/neg/neg_01..08_*.lean`).
- **3-Way Bit-Exact Golden Parity (`160/160` Unique, `r = 1.0`, `max_abs_drift = 0.0`):** `160` strictly unique, balanced Lean-emitted vectors (`80` accept / `80` reject, `20` per invariant `RC01`–`RC08`) verified bit-for-bit across Pure-`Init` Lean `4.37.0`, stdlib Python `3.14` (`python/ratchet_cert.py`), and pure C11 (`csrc/ratchet_ct_kernel.c`, compiled via `clang version 18.1.3 -std=c11 -O2 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer`).
- **Anti-Goodhart Dual-TCB (`0`-LOC Delta vs `rc`):** Tier-1 `SecuritySpec.lean` occupies **`23 / 3,599 = 0.6391%`** of project-owned code LOC (`<= 5.0%` gate, strictly excluding the `5,169` LOC vendored canon; full-repo inclusive `23 / 8,768 = 0.2623%`), with `16/16` AST+C11+Lean scanner self-tests passing.

---

## 2. Architecture & Five-Pillar Formalization (`RC01`–`RC10`)

The verification tower separates a zero-import Tier-1 pure-`Prop` security specification (`lean/RatchetCert/Spec/SecuritySpec.lean`, `23` LOC) from decidable Tier-2 evaluators (`lean/RatchetCert/Spec/*.lean`, `479` LOC) and disjoint Tier-3 proof/harness modules (`974` LOC).

### 2.1 Pillar Summary

1. **Pillar P1 (`PqxdhAndCounters`) — `RC01`, `RC02`:** Certifies that PQXDH hybrid key establishment requires non-zero classical DH and post-quantum ML-KEM shared secrets, a bound transcript hash, and valid HKDF domain info [3] (`rc01_pqxdh_hybrid_transcript_sound`), and that strict lexicographic `(epoch, n)` counter progression bounded by `MAX_CHAIN_MSG = 2^32 - 1` via `ConstellationCore.CryptoPrim.addNoOverflowU32_sound` rules out AEAD `(key, nonce)` reuse (`rc02_u32_chain_increment_no_wrap`, `rc02_monotonic_counter_no_aead_reuse`, `rc02_counter_order_bool_sound`).
2. **Pillar P2 (`SkippedKeysAndErasure`) — `RC03`, `RC04`:** Bounds out-of-order skipped-message-key storage (`0 <= msg_n - nr <= 1000`, `stored + delta <= 2000`, single-use unconsumed flag; `rc03_skipped_keys_bounded_sound`), proves disjointness of adjacent aligned key-buffer memory spans via `ConstellationCore.MemLayout.adjacent_aligned_spans_disjoint` and `ByteSec.sliceInBounds_sound` (`rc04_key_zeroize_span_disjoint_sound`), and certifies forward-secrecy erasure prior to compromise (`rc04_forward_secrecy_zeroize_sound`) [1, 4].
3. **Pillar P3 (`PcsAndAdBinding`) — `RC05`, `RC06`:** Instantiates `ConstellationCore.Protocol.TransSys` (`ratchetPcsSys`) to prove epoch monotonicity (`rc05_ratchet_pcs_sys_epoch_mono`) and inductive Post-Compromise Security healing strictly past a compromise epoch via `Protocol.inv_holds_all_reachable` (`rc05_reachable_past_comp_implies_healed`, `rc05_pcs_healing_sound`) [4], alongside `ByteSec.prefix_suffix_partition_safe` `AD = IK_A || IK_B || header` framing with minimum 16-byte AEAD tag (`rc06_ad_ciphertext_partition_sound`, `rc06_ad_header_binding_sound`).
4. **Pillar P4 (`ConstantTimeAndRollback`) — `RC07`, `RC08`:** Proves constructive zero-choice equivalence of a branchless bytewise equality accumulator (`ctEqBytesAcc_zero_implies_eq`, `ctEqBytesAcc_refl`, `ctBytesEq_iff`), extracts a non-zero byte witness whenever `isAllZeroBytes` returns `false` (`isAllZeroBytes_false_exists_nonzero`) aligned with RFC 7748 contributory all-zero checks [2] (`rc07_ct_verify_and_rfc7748_sound`), and proves cross-epoch DH-ratchet rollback resistance via `Protocol.epoch_no_rollback` and bounded `prev_chain_len` (`rc08_rollback_and_prev_chain_sound`, `rc08_protocol_epoch_no_rollback`).
5. **Pillar P5 (`Compositional`) — `RC09`, `RC10`:** Composes Pillars P1–P4 (`rc09_compositional_4pillar_ratchet_cert`), proves Anti-Goodhart Dual-TCB dominance for `VENDOR_CORE_V180_CODE_LOC = 5169` (`rc10_anti_goodhart_dual_tcb_v180`) plus a concrete gaming witness (`rc10_dual_tcb_gaming_witness`), instantiates `CertComb.checkAllZip_sound` (`p5_certcomb_ct_tag_zip_sound`) and `PairwiseWitness.checkAllNatPairs_sound` on 10 distinct slots (`p5_pairwise_witness_disjoint_slots_10`), and seals all invariants in `p5_ratchet_master_crown`.

---

## 3. Exhaustive Per-Module Axiom Audit (`66/66` Project Public Theorems)

`lean/VerifyAxioms.lean` runs `#guard_msgs in #print axioms` over **100% (66/66)** of public project theorems under `-DwarningAsError=true -Dwarn.sorry=true`. Zero theorems depend on `sorryAx`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, or `Lean.trustCompiler`.

| Lean Module | Public Theorems | Zero Axioms (`[]`) | `[propext]` Only | Challenge Pins |
| :--- | ---: | ---: | ---: | ---: |
| `RatchetCert.Spec.VectorSchema` | 4 | 2 | 2 | 1 |
| `RatchetCert.Proofs.PqxdhAndCounters` | 5 | 1 | 4 | 5 |
| `RatchetCert.Proofs.SkippedKeysAndErasure` | 4 | 0 | 4 | 4 |
| `RatchetCert.Proofs.PcsAndAdBinding` | 6 | 2 | 4 | 6 |
| `RatchetCert.Proofs.ConstantTimeAndRollback` | 8 | 1 | 7 | 8 |
| `RatchetCert.Proofs.Compositional` | 6 | 2 | 4 | 6 |
| `RatchetCert.BugInjection.All` | 33 | 26 | 7 | 12 |
| **Total (`RatchetCert` Project)** | **66** | **34** | **32** | **42** |

Within `lean/Challenge.lean`, the `42` pinned headline theorems split as `18` zero-axiom `[]` and `24` `[propext]`-only, matching `comparator.json` and `comparator/ratchet.json` 1:1.

---

## 4. Constructive `BugCert` Disproofs (`10/10`) & Negative Controls (`8/8`)

Each of the `10` slots (`W1`–`W8` protocol/memory bug witnesses plus `M1`–`M2` structural boundary mutants) in `lean/RatchetCert/BugInjection/All.lean` proves **three** theorems via `ConstellationCore.BugCert`: (i) guarded universal clean-evaluator safety (`∀ x, cleanSafe x = true`) isolating the quantified security invariant without auxiliary short-circuits, (ii) non-vacuous behavioral separation (`cleanSafe ≠ buggySafe`), and (iii) constructive disproof of the weakened mutant (`¬ ∀ x, buggySafe x = true`).

| Slot | Invariant | Weakened Mutant Fault Mode | Concrete Witness | Kernel Status |
| :--- | :--- | :--- | :--- | :--- |
| `W1` | `RC01` | Drops ML-KEM & transcript-hash binding | `(kemNz=false, trBound=false, dhBytes=128, kemBytes=32)` | `w1_clean_forall_safe` + `w1_buggy_disproved` |
| `W2` | `RC02` | Permits `UInt32` wrap (`MAX_CHAIN_MSG -> 0`) | `n1 = 2^32 - 1` | `w2_clean_forall_safe` + `w2_buggy_disproved` |
| `W3` | `RC03` | Drops `MAX_SKIP=1000` bound (isolated, `stored=0, replayed=false`) | `msgN = 50000` | `w3_clean_forall_safe` + `w3_buggy_disproved` |
| `W4` | `RC04` | Drops message-key wipe & spill-free check | `(mkErased=false, noSpill=false)` | `w4_clean_forall_safe` + `w4_buggy_disproved` |
| `W5` | `RC05` | Drops fresh ephemeral DH & RK rekey on valid window `(2 < 3 <= 5)` | `(ephFresh=false, rkRekeyed=false)` | `w5_clean_forall_safe` + `w5_buggy_disproved` |
| `W6` | `RC06` | Drops `hdrDh` & `hdrN` header binding from AEAD AD | `(hdrDh=false, hdrN=false, ctLen=48)` | `w6_clean_forall_safe` + `w6_buggy_disproved` |
| `W7` | `RC07` | Drops `secretBranches = 0` CT discipline (isolated, clean tag/DH) | `secBranches = 1, tagBytes = 16` | `w7_clean_forall_safe` + `w7_buggy_disproved` |
| `W8` | `RC08` | Drops DH rollback & `prev_chain_len` cap | `(curGen=5, hdrGen=4, pn=99999)` | `w8_clean_forall_safe` + `w8_buggy_disproved` |
| `M1` | `RC03` | Structural mutant: omits `MAX_STORED=2000` | `stored = 1600, delta = 500` | `m1_clean_forall_safe` + `m1_buggy_disproved` |
| `M2` | `RC08` | Structural mutant: omits `hdrGen = curGen + 1` | `curGen = 5, hdrGen = 5` | `m2_clean_forall_safe` + `m2_buggy_disproved` |

Complementing these `10/10` positive disproofs, `8/8` standalone lowercase files under `lean/neg/neg_01..08_*.lean` assert unsafe witness acceptance directly against the Tier-2 evaluators and are independently rejected by Lean (`Tactic 'decide' proved that the proposition ... is false`).

---

## 5. Three-Way Golden Parity (`160/160` Unique) & C11 ASan/UBSan Kernel

`lean/EmitGoldenVectors.lean` emits `artifacts/golden_vectors.json` containing `160` strictly unique, balanced test vectors (`80` accept + `80` reject; `20` per invariant `RC01`–`RC08`) serialized via `ConstellationCore.WireJson` and self-checked inside Lean (`golden_vectors_self_parity`, `golden_vectors_parity_count`).

`python/verify_parity.py --strict --require-c11` cross-checks all `160` unique vectors across three independent implementations:

1. **Pure-`Init` Lean `4.37.0`** (`evalCase` in `RatchetCert.Spec.VectorSchema`): `160/160` self-consistent.
2. **Stdlib-only Python `3.14`** (`python/ratchet_cert.py`): `160/160` matched, exact `pearson_r = 1.0`, `max_abs_drift = 0.0`.
3. **Zero-dependency C11 kernel** (`csrc/ratchet_ct_kernel.c`, `276` stripped LOC): compiled in an isolated temporary directory via `clang version 18.1.3 -std=c11 -O2 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer` (`0` heap allocations, `0` `extern "C"`, `0` sanitizer errors). Both `--self-test` (branchless `ct_eq_u8`, volatile `explicit_zeroize` with compiler memory barrier, `UINT64_MAX -> 0` non-wrapping rollback guard, and branchless detection of all `14` canonical 32-byte little-endian RFC 7748 Curve25519 low-order encodings while accepting basepoint `u = 9`) and `--eval-tsv` (`160/160`, `pearson_r = 1.0`, `max_abs_drift = 0.0`) pass cleanly.

---

## 6. Read-Only Channel-1 Audit & Anti-Goodhart Dual-TCB

`scripts/channel1_ratchet_audit.py` executes an end-to-end deterministic multi-epoch protocol transcript using real RFC 5869 [3] HMAC-SHA256 HKDF key derivation (`8/8` checks passing, `0` external writes): PQXDH hybrid root derivation (`RC01`), monotonic chain progression (`RC02`), out-of-order skipped-key eviction and replay/DoS rejection (`RC03`), explicit key-buffer zeroization (`RC04`), Epoch-2 compromise followed by Epoch-3 honest DH-ratchet PCS healing (`RC05`), `AD = IK_A || IK_B || header` tamper rejection (`RC06`), all `14` RFC 7748 low-order X25519 rejections (`RC07`), cross-epoch rollback rejection (`RC08`), and an isolated SQLite `?mode=ro` write-rejection verification gated into `passed` (`ro_write_rejected: true`).

Full Anti-Goodhart Dual-TCB accounting (`23 / 3,599 = 0.6391%` project-owned Tier-1 ratio, `0`-LOC delta vs. `rc trust-audit boundary . --exclude-dir neg`, `16/16` scanner self-tests) and the explicit Lean Functional-Abstraction Boundary are frozen in [`docs/TRUSTED_BASE.md`](TRUSTED_BASE.md).

---

## 7. References

[1] Swarat Chaudhuri, Andrew Ferraiuolo, Anton Kovsharov, Tej Chajed, Samuel Schlesinger, Karn Seth, Jonathan Katz, Charles A. Sutton, and Pushmeet Kohli. "Formally Verifying Signal's Security at the Machine-Code Level." *arXiv preprint arXiv:2612.26424* (2026). https://arxiv.org/abs/2612.26424

[2] Adam Langley, Mike Hamburg, and Sean Turner. "Elliptic Curves for Security." *Internet Engineering Task Force (IETF) RFC 7748* (January 2016). https://doi.org/10.17487/RFC7748

[3] Hugo Krawczyk and Pasi Eronen. "HMAC-based Extract-and-Expand Key Derivation Function (HKDF)." *Internet Engineering Task Force (IETF) RFC 5869* (May 2010). https://doi.org/10.17487/RFC5869

[4] Katriel Cohn-Gordon, Cas Cremers, Benjamin Dowling, Luke Garratt, and Douglas Stebila. "A Formal Security Analysis of the Signal Messaging Protocol." *Journal of Cryptology*, 33(4):1914–1983 (2020). https://doi.org/10.1007/s00145-020-09360-1

[5] Leonardo de Moura and Sebastian Ullrich. "The Lean 4 Theorem Prover and Programming Language." In *Automated Deduction – CADE 28*, Lecture Notes in Computer Science, vol. 12699, pp. 625–635, Springer (2021). https://doi.org/10.1007/978-3-030-79876-5_37
