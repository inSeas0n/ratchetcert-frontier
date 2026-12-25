# Trusted Computing Base & Functional-Abstraction Boundary (`RatchetCert-Frontier v1.0.0`)

This document freezes the exact **Anti-Goodhart Dual-TCB** accounting (`0`-LOC delta vs. `rc trust-audit boundary . --exclude-dir neg`), AST+C11+Lean security scanner guarantees, and the explicit **Lean Functional-Abstraction Boundary** for `#98 RatchetCert-Frontier`.

## 1. Anti-Goodhart Dual-TCB Partition (`0`-LOC Delta vs. `rc`)

Per `RC10` (`RatchetCert.Proofs.Compositional.rc10_anti_goodhart_dual_tcb_v180`), the verbatim vendored `ConstellationCoreSingle.lean` (`v1.8.0`, commit `c7649d4a`, `5,169` stripped code LOC, `6,392` raw lines, `285,720 B`) is placed in **Stratum 5** and **strictly excluded** from the `<= 5.0%` Tier-1 project-owned denominator (`anti_goodhart_vendor_excluded = true`). As proved in `rc10_dual_tcb_gaming_witness`, inflating the denominator with vendored proof canon could mask a `10.0%` project-owned Tier-1 specification (`100 / 1,000`) as `1.62%` (`100 / 6,169`); enforcing `<= 5.0%` on project-owned code alone strictly dominates the inclusive bound.

### Four-Strata Project-Owned Accounting (Normative Gate: `<= 5.0%`)

| Stratum | Scope (`lean/neg/` & `lean/Vendor/` excluded) | Files | Stripped Code LOC | Share of Owned |
| :--- | :--- | ---: | ---: | ---: |
| **Stratum 1 (Tier-1 Spec)** | `lean/RatchetCert/Spec/SecuritySpec.lean` (zero imports, pure `Prop`) | 1 | **23** | **0.6391%** |
| **Stratum 2 (Tier-2 Models)** | `lean/RatchetCert/Spec/{PqxdhAndCounters,SkippedKeysAndErasure,PcsAndAdBinding,ConstantTimeAndRollback,VectorSchema}.lean` | 5 | 479 | 13.3093% |
| **Stratum 3 (Disjoint Proofs & Harness)** | `lean/RatchetCert/{Proofs/*,BugInjection/All}.lean`, `RatchetCert.lean`, `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean` | 10 | 974 | 27.0631% |
| **Stratum 4 (Safe Host Python & C11)** | `python/*.py`, `scripts/*.py`, `tests/test_ratchet.py` (`1,847` LOC) + `csrc/ratchet_ct_kernel.c` (`276` LOC, `0` heap allocs, `0` `extern "C"`) | 9 | 2,123 | 58.9886% |
| **Total Project-Owned** | **4-Strata Disjoint Sum** | **25** | **3,599** | **100.0000%** |

### Five-Strata Full-Repository & `rc trust-audit boundary` Cross-Check

| Metric | `scripts/trust_audit.py` | `rc trust-audit boundary --exclude-dir neg` | Delta |
| :--- | ---: | ---: | ---: |
| **Machine-Verified Lean LOC** (`Strata 1–3 + Stratum 5`) | 6,645 | 6,645 | **0** |
| **Safe Host LOC** (`Stratum 4`: `1,847` Python + `276` C11) | 2,123 | 2,123 | **0** |
| **Stratum 5 Vendored Canon (`ConstellationCore v1.8.0`)** | 5,169 | *(included in 6,645)* | **0** |
| **Full-Repo Total LOC (`26` scanned files: `17` Lean + `8` Python + `1` C11)** | **8,768** | **8,768** | **0** |
| **Unverified Boundary / Hole Items (`sorry`, unsafe calls, C heap/FFI)** | **0** | **0** | **0** |
| **Project-Owned Tier-1 Ratio (Normative Gate)** | **0.6391%** (`23 / 3,599`) | `beta_audit = 0.0000%` | PASS |
| **Full-Repo Tier-1 Ratio (Informational Only)** | 0.2623% (`23 / 8,768`) | — | PASS |

## 2. Per-File Code-LOC Inventory (`artifacts/dual_tcb_audit_receipt.json`)

| File | Stratum | Stripped Code LOC |
| :--- | :--- | ---: |
| `lean/RatchetCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1 Spec) | 23 |
| `lean/RatchetCert/Spec/PqxdhAndCounters.lean` | Stratum 2 (Tier-2 Model) | 22 |
| `lean/RatchetCert/Spec/SkippedKeysAndErasure.lean` | Stratum 2 (Tier-2 Model) | 26 |
| `lean/RatchetCert/Spec/PcsAndAdBinding.lean` | Stratum 2 (Tier-2 Model) | 32 |
| `lean/RatchetCert/Spec/ConstantTimeAndRollback.lean` | Stratum 2 (Tier-2 Model) | 38 |
| `lean/RatchetCert/Spec/VectorSchema.lean` | Stratum 2 (Tier-2 Model) | 361 |
| `lean/RatchetCert/Proofs/PqxdhAndCounters.lean` | Stratum 3 (Disjoint Proof) | 63 |
| `lean/RatchetCert/Proofs/SkippedKeysAndErasure.lean` | Stratum 3 (Disjoint Proof) | 54 |
| `lean/RatchetCert/Proofs/PcsAndAdBinding.lean` | Stratum 3 (Disjoint Proof) | 91 |
| `lean/RatchetCert/Proofs/ConstantTimeAndRollback.lean` | Stratum 3 (Disjoint Proof) | 133 |
| `lean/RatchetCert/Proofs/Compositional.lean` | Stratum 3 (Disjoint Proof) | 128 |
| `lean/RatchetCert/BugInjection/All.lean` | Stratum 3 (Disjoint Proof) | 267 |
| `lean/RatchetCert.lean` | Stratum 3 (Harness) | 13 |
| `lean/EmitGoldenVectors.lean` | Stratum 3 (Harness) | 4 |
| `lean/Challenge.lean` | Stratum 3 (Harness) | 154 |
| `lean/VerifyAxioms.lean` | Stratum 3 (Harness) | 67 |
| `python/__init__.py` | Stratum 4 (Safe Host Python) | 2 |
| `python/ratchet_cert.py` | Stratum 4 (Safe Host Python) | 323 |
| `python/verify_parity.py` | Stratum 4 (Safe Host Python) | 316 |
| `scripts/build_comparator.py` | Stratum 4 (Safe Host Python) | 113 |
| `scripts/channel1_ratchet_audit.py` | Stratum 4 (Safe Host Python) | 225 |
| `scripts/trust_audit.py` | Stratum 4 (Safe Host Python) | 596 |
| `scripts/verify_all.py` | Stratum 4 (Safe Host Python) | 167 |
| `tests/test_ratchet.py` | Stratum 4 (Safe Host Python) | 105 |
| `csrc/ratchet_ct_kernel.c` | Stratum 4 (Safe Host C11) | 276 |
| `lean/Vendor/ConstellationCoreSingle.lean` | Stratum 5 (Vendored Canon) | 5,169 |

## 3. AST+C11+Lean Scanner & `16/16` Hard-Negative Self-Tests

`scripts/trust_audit.py` enforces zero exemptions across all `26` scanned files and self-verifies `16/16` adversarial traps via `scripts/trust_audit.py --self-test --pretty`:

1. **Anti-Goodhart vendor exclusion:** Confirms `5,169` LOC of vendored canon cannot conceal a `> 5%` project-owned Tier-1 breach.
2. **Lean scanner resilience:** Strips nested `/- ... -/` comments, handles primed identifiers (`s'`) without misparsing char literals, masks plain strings while exposing `s!"...{expr}..."` interpolated expressions (including inner string braces such as `s!"{"}"}{sorry}"`), and detects `sorry`, `sorryAx`, `admit`, `native_decide`, `unsafe`, `partial`, `@[implemented_by]`, `@[extern]`, and `protected`/`local`/`@[simp] axiom` declarations.
3. **Zero-exemption Python `ast.parse` scanner:** Resolves import aliases (`import builtins as b; b.eval(...)`), indirect attribute bindings (`fn = os.system; fn(...)`), dynamic `getattr(o, 'system')` lookup, `ctypes`/`cffi`/`marshal`, `eval`/`exec`/`compile`/`__import__`, `os.system`/`os.popen`, `pickle.load(s)`, and `subprocess.*(..., shell=True)`.
4. **C11 comment/string-aware zero-heap & zero-FFI scanner:** Strips `//` and `/* ... */` comments and masks non-linkage string literals while rejecting `extern "C"`, `malloc`, `calloc`, `realloc`, `free`, `system`, `popen`, `dlopen`, and `execve`.

## 4. Lean Functional-Abstraction Boundary

Explicitly separating **kernel-proved properties inside Lean `4.37.0`** from **empirical / deployment-level assumptions**:

- **Kernel-Proved Inside Lean (`66/66` project public theorems, `5/5` Palomar kernels, `<= {propext}`):**
  - Exact protocol-state decision soundness for PQXDH hybrid DH+ML-KEM transcript binding (`RC01`), strict `(epoch, n)` monotonic AEAD nonce/counter ordering and `UInt32` non-wrap via `CryptoPrim.addNoOverflowU32_sound` (`RC02`).
  - Bounded single-use skipped-message-key admission (`MAX_SKIP = 1000`, `MAX_STORED_SKIPPED = 2000`, `RC03`) and disjoint aligned key-buffer span erasure via `MemLayout.adjacent_aligned_spans_disjoint` and `ByteSec.sliceInBounds_sound` (`RC04`).
  - Inductive Post-Compromise Security (PCS) healing strictly past a compromise epoch in `Protocol.TransSys` (`Protocol.inv_holds_all_reachable`, `RC05`), `ByteSec.prefix_suffix_partition_safe` `AD || ciphertext` framing (`RC06`), and epoch non-rollback (`Protocol.epoch_no_rollback`, `RC08`).
  - Constructive zero-choice branchless byte-equality equivalence (`ctBytesEq_iff`), non-zero byte witness extraction (`isAllZeroBytes_false_exists_nonzero`, `RC07`), `CertComb.checkAllZip_sound`, `PairwiseWitness.checkAllNatPairs_sound` on 10 distinct slots, `160/160` golden-vector self-parity, `10/10` guarded universal clean-safety & constructive `BugCert` mutant disproofs (`W1`–`W8`, `M1`–`M2`), and `RC10` Dual-TCB dominance (`5,169` stripped vendor LOC).
- **Assumed / Verified Empirically Outside the Lean Kernel:**
  - Machine-code-level register-allocation and LLVM dead-store-elimination (DSE) absence are **modeled** as explicit boolean predicates (`old_ck_erased`, `old_mk_erased`, `no_stack_spill`) inside Lean and **empirically hardened** in `csrc/ratchet_ct_kernel.c` via volatile byte writes plus a compiler memory barrier (`__asm__ __volatile__("" : : "r"(ptr) : "memory")`), compiled and tested with `clang 18.1.3 -O2 -fsanitize=address,undefined`. Unlike a full ISA-level decompilation proof (e.g., x86-64/ARM64 binary lifting in `arXiv:2612.26424`), Lean does not directly verify the emitted x86-64 machine instructions of `clang`.
  - Cryptographic hardness assumptions for X25519 (Curve25519), ML-KEM-1024, HMAC-SHA256 / HKDF (RFC 5869), and AEAD authenticity are outside the pure-`Init` Lean arithmetic model; our Lean proofs certify the protocol-level structural invariants, boundary checks, and constant-time comparison logic that compose those primitives.
  - Correctness of the host Python 3.14 interpreter, `clang 18.1.3` compiler/sanitizers, and the `5/5` independent Lean 4 kernel verifiers (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`).
