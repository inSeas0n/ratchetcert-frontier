<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="RatchetCert-Frontier v1.0.0: Pure-Init Lean 4.37.0 Verification of Signal PQXDH, Double Ratchet &amp; Machine-Code Key Erasure (arXiv:2612.26424)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`django-codecert`](https://doi.org/10.5281/zenodo.25641137) · [`eclosurecert-frontier`](https://doi.org/10.5281/zenodo.25641149) · [`conformalpidcert-frontier`](https://doi.org/10.5281/zenodo.25641189) · [`cbffiltercert-frontier`](https://doi.org/10.5281/zenodo.25638119) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# RatchetCert-Frontier (`v1.0.0`)

[![Lean 4.37.0 Pure-Init](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![ConstellationCore v1.8.0](https://img.shields.io/badge/ConstellationCore-v1.8.0%20(8%2F13%20Pillars)-0D7A44)](https://doi.org/10.5281/zenodo.25448872)
[![Palomar 5-Kernel](https://img.shields.io/badge/Palomar-5%2F5%20KERNEL__PARANOID-6D28D9)](comparator.json)
[![3-Way Parity 160/160](https://img.shields.io/badge/3--Way%20Parity-160%2F160%20(r%3D1.0)-0D7A44)](artifacts/parity_receipt.json)
[![Dual-TCB 0.6391%](https://img.shields.io/badge/Tier--1%20TCB-0.6391%25%20ex--vendor-C5221F)](docs/TRUSTED_BASE.md)
[![License: MIT / CC0 / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%7C%20CC0--1.0%20%7C%20CC--BY--4.0-465366)](LICENSE)

`RatchetCert-Frontier` (`#96`) is a Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 Classical.choice`, `0 Quot.sound`) formal verification, stdlib-only Python reference engine, and zero-dependency C11 constant-time / volatile explicit-zeroize kernel for **Signal PQXDH, Double Ratchet Forward/Post-Compromise Secrecy, and Machine-Code Key Erasure**, grounded in Chaudhuri et al. ([`arXiv:2612.26424`](https://arxiv.org/abs/2612.26424), Dec 2026), RFC 7748, and RFC 5869.

It is the **first Constellation Frontier flagship** built on verbatim vendored [`ConstellationCore v1.8.0`](https://doi.org/10.5281/zenodo.25448872) (commit `c7649d4a`), consuming **8/13 shared canon pillars** (`BugCert`, `ByteSec`, `CertComb`, `CryptoPrim`, `MemLayout`, `PairwiseWitness`, `Protocol`, `WireJson`; `24` canon refs, `0` duplicate candidates, `PIN_VERIFIED`, `matches_latest_core: true` — see [`artifacts/rc_reuse_audit_receipt.json`](artifacts/rc_reuse_audit_receipt.json)).

## Verified Highlights

| Verification Surface | Machine-Checked Metric | Evidence Artifact |
| :--- | :--- | :--- |
| **Pure-`Init` Lean `4.37.0` Tower** | `66/66` project public theorems (`34 []` + `32 [propext]`, `0` `Classical.choice`/`Quot.sound`/`sorryAx`) | [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar 5-Kernel Replay** | `42` headline pins (`18 []` + `24 [propext]`) across `con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin` | [`comparator.json`](comparator.json) |
| **Constructive `BugCert` Disproofs** | `10/10` guarded universal clean-safety & mutant disproofs (`W1`–`W8`, `M1`–`M2`) + `8/8` lowercase failing negative controls | [`lean/RatchetCert/BugInjection/All.lean`](lean/RatchetCert/BugInjection/All.lean) |
| **3-Way Bit-Exact Parity** | `160/160` unique balanced vectors (`80` accept / `80` reject, `20`/invariant `RC01`–`RC08`, `r = 1.0`, `0.0` drift): Lean ↔ Python ↔ C11 (`clang 18.1.3` ASan+UBSan) | [`artifacts/parity_receipt.json`](artifacts/parity_receipt.json) |
| **Read-Only Channel-1 Audit** | `8/8` end-to-end HKDF/PQXDH/Double-Ratchet/PCS/zeroize checks + 14-point RFC 7748 rejection + `?mode=ro` SQLite enforcement (`0` writes) | [`artifacts/channel1_ratchet_audit_receipt.json`](artifacts/channel1_ratchet_audit_receipt.json) |
| **Anti-Goodhart Dual-TCB** | `0.6391%` Tier-1 (`23 / 3,599` project LOC, `5,169` LOC vendor excluded; `0.2623%` full `8,768` LOC; `0`-LOC delta vs `rc`; `16/16` self-tests) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) |

## Five-Pillar Architecture (`RC01`–`RC10`)

- **Pillar P1 (`PqxdhAndCounters`) — `RC01`, `RC02`:** PQXDH hybrid X25519 + ML-KEM shared-secret and transcript-bound HKDF domain enforcement plus `CryptoPrim.addNoOverflowU32_sound` monotonic `(epoch, n)` chain ordering ruling out AEAD `(key, nonce)` reuse (`W1`, `W2`).
- **Pillar P2 (`SkippedKeysAndErasure`) — `RC03`, `RC04`:** Single-use bounded skipped-message-key table (`MAX_SKIP = 1000`, `MAX_STORED_SKIPPED = 2000`) plus `MemLayout.adjacent_aligned_spans_disjoint` and `ByteSec.sliceInBounds_sound` forward-secrecy key-buffer erasure (`W3`, `W4`, `M1`).
- **Pillar P3 (`PcsAndAdBinding`) — `RC05`, `RC06`:** `Protocol.TransSys` inductive Post-Compromise Security (PCS) healing strictly past a compromise epoch (`Protocol.inv_holds_all_reachable`) and `ByteSec.prefix_suffix_partition_safe` `AD = IK_A || IK_B || header` framing with minimum 16-byte AEAD tag (`W5`, `W6`).
- **Pillar P4 (`ConstantTimeAndRollback`) — `RC07`, `RC08`:** Constructive zero-choice branchless constant-time byte-equality equivalence (`ctBytesEq_iff`), RFC 7748 all-zero/low-order rejection, and `Protocol.epoch_no_rollback` DH-ratchet rollback resistance with bounded `prev_chain_len` (`W7`, `W8`, `M2`).
- **Pillar P5 (`Compositional`) — `RC09`, `RC10`:** 4-pillar end-to-end ratchet certificate, Anti-Goodhart Dual-TCB dominance (`5,169` stripped LOC vendored `ConstellationCore v1.8.0` excluded from denominator), `CertComb.checkAllZip_sound` AEAD tag verification, `PairwiseWitness.checkAllNatPairs_sound` 10-slot disjointness, and master crown theorem.

## Quickstart Verification (`0 B` GPU)

```bash
# 1. Build Pure-Init Lean 4.37.0 proof tower, VerifyAxioms, Challenge, and vector emitter
cd lean && ELAN_NO_UPDATE=1 lake build && cd ..

# 2. Run 3-way Lean <-> Python <-> C11 ASan/UBSan parity, AST+C11 Dual-TCB, verifier & pytest
CUDA_VISIBLE_DEVICES=-1 PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1 \
  python -B python/verify_parity.py --strict --require-c11
python -B scripts/trust_audit.py --self-test --pretty
python -B scripts/verify_all.py --strict --skip-lean-build --require-c11
pytest tests/ -v -p no:cacheprovider
```

## Documentation & Receipts

- **[`docs/REPORT.md`](docs/REPORT.md):** Full formalization report, exact per-module axiom splits, `10/10` mutant disproof table (`W1`–`W8`, `M1`–`M2`), C11 ASan/UBSan kernel details, and verified scholarly bibliography.
- **[`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md):** Anti-Goodhart Dual-TCB 4-strata / 5-strata breakdown (`0`-LOC delta vs `rc`), `16/16` AST+C11+Lean scanner tests, and Lean Functional-Abstraction Boundary.
- **[`formalization.yaml`](formalization.yaml) & [`comparator.json`](comparator.json):** Palomar `v0.4` metadata and 5-kernel `KERNEL_PARANOID` contract.

## Attribution, Licensing & Non-Affiliation

Independent personal research by **Jordan D. Endres** (ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X), [jordanendres.com](https://jordanendres.com)) with AI assistance from **Gemini 4 Neon (XHigh)** in Antigravity; all Lean 4.37.0 proofs, negative controls, 3-way parity checks, C11 sanitizer executions, and 5-kernel replays were independently machine-verified.

Not affiliated with, endorsed by, or sponsored by Signal Messenger LLC, the authors of `arXiv:2612.26424`, Google LLC, Google DeepMind, Alphabet Inc., Springer Nature / Nature Portfolio, or Kaggle. Source code is dual-governed under [`MIT`](LICENSE), data/receipts under [`CC0-1.0`](LICENSE-DATA-CC0), and documentation under [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
