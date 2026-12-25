# Security Policy

## Scope

`RatchetCert-Frontier` (`#98`) is a defensive formal verification artifact and standalone reference verifier grounded in `arXiv:2612.26424` (*"Formally Verifying Signal's Security at the Machine-Code Level"*), Signal PQXDH, Signal Double Ratchet, RFC 7748, and RFC 5869. All counterexample witnesses (`W1`–`W8`, `M1`–`M2`) operate solely against synthetic weakened specification mutants inside this repository and target zero live external services.

## Reporting a Vulnerability

If you discover a soundness gap, proof-boundary issue, or constant-time defect in `csrc/ratchet_ct_kernel.c`, `python/ratchet_cert.py`, or `lean/RatchetCert/`, please email **Jordan D. Endres** at `jdendres93@gmail.com` with reproduction steps and a minimal witness.

- **Non-Affiliation:** Independent personal research; not affiliated with or endorsed by Signal Messenger LLC, Google DeepMind, Google LLC, Alphabet Inc., or the authors of `arXiv:2612.26424`.
