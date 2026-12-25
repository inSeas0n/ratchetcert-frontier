# Independent Adversarial Deep Review Report — `#98 RatchetCert-Frontier` (`v1.0.0`)

**Repository:** `ratchetcert-frontier` (`v1.0.0`)  
**Reviewer:** Independent fresh-context read-only `research` subagent (`Model="inherit"`, Gemini 4 Neon XHigh)  
**Review Protocol:** 3-round adversarial audit (Round 1 -> 8 findings remediated -> Round 2 -> 2 zero-LOC comment/help nits remediated -> Round 3 final verification on disk)

---

## Round-1 & Round-2 Remediations Verified on Disk (10/10 Resolved)

| Finding | Severity | Resolution Verified on Disk |
| :--- | :--- | :--- |
| `B1` | BLOCKER | Fixed `.github/workflows/ci.yml`: removed unsupported `--no-write`, unused `RATCHET_C11_BIN`, ignored `--stdout`; enabled `--strict --require-c11`; added explicit `8/8` `lean/neg/neg_*.lean` CI verification loop. |
| `M1` | MAJOR | Fixed `csrc/ratchet_ct_kernel.c` `rc08_check` unsigned wraparound (`(hdr_gen > cur_gen) && (hdr_gen - cur_gen == 1u)`) and added `!rc08_check(UINT64_MAX, 0u, 0u, 0u, 0u)` regression assertion in `run_self_test()`. |
| `M2` | MAJOR | Parameterized `RC01` (`dhBytes >= 96, kemBytes >= 32`) and `RC07` (`tagBytes >= 16`) across Lean/Python/C11; `artifacts/golden_vectors.json` now contains **`160/160` strictly unique payloads** (`80` accept + `80` reject), enforced in `python/verify_parity.py` and `tests/test_ratchet.py`. |
| `M3` | MAJOR | Removed auxiliary short-circuits in `lean/RatchetCert/BugInjection/All.lean` for `W3` (`0 msgN 0 false`), `W5` (`2 3 5 p.1 true p.2`), and `W7` (`true secBranches false false 16`). |
| `M4` | MAJOR | Synchronized `W1`–`W8` / `M1`–`M2` witnesses 1:1 across `BugInjection/All.lean`, `lean/neg/neg_*.lean`, `tests/test_ratchet.py`, and `docs/REPORT.md`, and synchronized all numeric tables across docs/metadata/SVGs (`23 / 3,599 = 0.6391%` owned, `23 / 8,768 = 0.2623%` full, `66: 34 [] + 32 [propext]`, `42: 18 [] + 24 [propext]`, `16/16` self-tests). |
| `m1` | MINOR | Gated `scripts/channel1_ratchet_audit.py` `passed` on `sqlite_probe["ro_write_rejected"] is True` and asserted it in `tests/test_ratchet.py`. |
| `m2` | MINOR | Hardened `scripts/trust_audit.py` for indirect `ast.Attribute` bindings (`fn = os.system`) and inner string braces inside Lean `s!"{...}"` (`16/16` self-tests); generalized theorem/lemma regex in `scripts/verify_all.py`. |
| `m3` | MINOR | Strengthened `Rc08RollbackAndPrevChainSpec` (`SecuritySpec.lean`) to include `hdrGen = curGen + 1 ∧ curGen < hdrGen`; regenerated and staged `SHA256SUMS.txt`. |
| `m4` | MINOR | Updated stale `14` / `14/14` docstring and CLI help text to `16` / `16/16` in `scripts/trust_audit.py` (`0`-LOC delta). |
| `m5` | MINOR | Updated header comment in `lean/neg/neg_05_pcs_unhealed.lean` to match `(comp=2, heal=3, eval=5)` missing fresh ephemeral DH / RK rekey (`W5`). |

---

## Final Verification Summary

- **Pure-`Init` Lean `4.37.0` Proof Tower:** `66/66` project public theorems audited (`34 []` + `32 [propext]`, `0` `sorryAx`/`Classical.choice`/`Quot.sound`/`native_decide`), `42/42` `Challenge.lean` pins (`18 []` + `24 [propext]`) 1:1 with `comparator.json` & `comparator/ratchet.json`, `10/10` guarded universal clean-safety & mutant disproofs, `8/8` lowercase `lean/neg/neg_*.lean` failures on `decide`.
- **3-Way Bit-Exact Parity (`160/160` Unique):** `Lean 4.37.0 <-> Python 3.14 <-> C11 clang 18.1.3 ASan+UBSan` (`r = 1.0`, `max_abs_drift = 0.0`, `0` heap allocs, `0` `extern "C"`, `UINT64_MAX -> 0` guard, 14 RFC 7748 low-order X25519 points, volatile `explicit_zeroize` + memory barrier).
- **Dual-TCB, Citations, CI & Hygiene:** `23 / 3,599 = 0.6391%` project-owned Tier-1 TCB excluding `5,169` LOC vendored `ConstellationCore v1.8.0` (`8/13` pillars, `24` refs, `0` duplicates, `0`-LOC delta vs `rc`), `16/16` scanner self-tests, `5/5` citations `CORRECT` (`0` contradicted), `7/7` pytest, `0` ruff/ty diagnostics, `0` host-path/username leaks, 100% UTF-8 LF.

## Open Findings

- **BLOCKER:** `0`
- **MAJOR:** `0`
- **MINOR:** `0`

Verdict: PASS
