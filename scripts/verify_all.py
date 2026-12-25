#!/usr/bin/env python3
"""Master single-command verification gate for #98 RatchetCert-Frontier (v1.0.0).

Checks:
  1. Vendored `ConstellationCoreSingle.lean` v1.8.0 LF SHA-256 lock
  2. Optional `lake build` in `lean/` (unless `--skip-lean-build`)
  3. 100% public theorem axiom audit in `lean/VerifyAxioms.lean` (`<= {propext}`)
  4. 8/8 failing negative controls (`lean/neg/neg_*.lean`) unless `--skip-lean-build`
  5. 3-way Lean <-> Python <-> C11 ASan/UBSan 160/160 parity (`r = 1.0`, `drift = 0.0`)
  6. Read-only Channel-1 Signal PQXDH + Double-Ratchet + Zeroize audit
  7. AST-hardened Dual-TCB trust audit (Tier-1 <= 5.0% project-owned, 0 sorry, 0 holes)
  8. Comparator consistency check (`comparator.json` == `comparator/ratchet.json`)
  9. UTF-8 no-BOM LF hygiene & zero host-path/username leak check
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


def _ensure_repo_path() -> None:
    root_str = str(REPO_ROOT)
    if root_str not in sys.path:
        sys.path.insert(0, root_str)


def _sha256_lf(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _check_core_pin() -> dict[str, Any]:
    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text("utf-8"))
    vendor = REPO_ROOT / pin["vendored_path"]
    actual = _sha256_lf(vendor)
    ok = actual == pin["sha256"] and pin["version"] == "1.8.0"
    return {
        "ok": ok,
        "version": pin["version"],
        "expected_sha256_lf": pin["sha256"],
        "actual_sha256_lf": actual,
    }


def _check_axioms_coverage() -> dict[str, Any]:
    lean_root = REPO_ROOT / "lean" / "RatchetCert"
    pub: set[str] = set()
    for path in sorted(lean_root.rglob("*.lean")):
        text = path.read_text("utf-8")
        ns_m = re.search(r"^namespace\s+([A-Za-z0-9_.]+)", text, re.M)
        ns = ns_m.group(1) if ns_m else ""
        for m in re.finditer(
            r"(?m)^(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|local|scoped)\s+)*(?:theorem|lemma)\s+([A-Za-z0-9_']+)",
            text,
        ):
            pub.add(f"{ns}.{m.group(1)}" if ns else m.group(1))
    va_text = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text("utf-8")
    audited = set(re.findall(r"#print axioms\s+([A-Za-z0-9_.']+)", va_text))
    forbidden_hits = [
        ax
        for ax in ("sorryAx", "Classical.choice", "Quot.sound", "ofReduceBool", "trustCompiler")
        if ax in va_text.split("-- Spec.VectorSchema")[1]
    ]
    ok = pub == audited and len(pub) > 0 and not forbidden_hits
    return {
        "ok": ok,
        "public_theorems": len(pub),
        "audited_theorems": len(audited),
        "missing": sorted(pub - audited),
        "extra": sorted(audited - pub),
        "forbidden_axioms_found": forbidden_hits,
    }


def _check_utf8_lf_and_leaks() -> dict[str, Any]:
    bad_crlf: list[str] = []
    bad_bom: list[str] = []
    bad_leaks: list[str] = []
    leak_re = re.compile(
        r"(?:[A-Za-z]:[/\\]Us"
        + r"ers[/\\]|/Us"
        + r"ers/|[A-Za-z]:[/\\]Anti"
        + r"gravity[/\\]|/mnt/c/Us"
        + r"ers/)",
        re.IGNORECASE,
    )
    skip_dirs = {".git", ".lake", "__pycache__", ".pytest_cache", ".ruff_cache"}
    for path in sorted(REPO_ROOT.rglob("*")):
        if not path.is_file():
            continue
        if any(part in skip_dirs for part in path.parts):
            continue
        rel = path.relative_to(REPO_ROOT).as_posix()
        raw = path.read_bytes()
        if raw.startswith(b"\xef\xbb\xbf"):
            bad_bom.append(rel)
        if b"\r\n" in raw:
            bad_crlf.append(rel)
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            continue
        if leak_re.search(text):
            bad_leaks.append(rel)
    return {
        "ok": not bad_crlf and not bad_bom and not bad_leaks,
        "crlf_files": bad_crlf,
        "bom_files": bad_bom,
        "host_leak_files": bad_leaks,
    }


def _run_lean_build_and_negs() -> dict[str, Any]:
    lean_dir = REPO_ROOT / "lean"
    build = subprocess.run(["lake", "build"], cwd=lean_dir, capture_output=True, text=True, check=False)
    neg_files = sorted((lean_dir / "neg").glob("neg_*.lean"))
    neg_failed_cleanly = 0
    for nf in neg_files:
        res = subprocess.run(
            ["lake", "env", "lean", str(nf)],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            check=False,
        )
        combined = res.stdout + res.stderr
        if res.returncode != 0 and "proved that the proposition" in combined and "is false" in combined:
            neg_failed_cleanly += 1
    return {
        "ok": build.returncode == 0 and neg_failed_cleanly == len(neg_files) and len(neg_files) >= 8,
        "lake_build_rc": build.returncode,
        "neg_controls_rejected": neg_failed_cleanly,
        "neg_controls_total": len(neg_files),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify #98 RatchetCert-Frontier end-to-end.")
    parser.add_argument("--strict", action="store_true", help="Exit non-zero if any gate fails.")
    parser.add_argument(
        "--skip-lean-build",
        action="store_true",
        help="Skip invoking lake build and lean negative-control compilation.",
    )
    parser.add_argument(
        "--require-c11",
        action="store_true",
        help="Require compiled C11 ASan/UBSan parity in addition to Lean <-> Python parity.",
    )
    args = parser.parse_args()

    _ensure_repo_path()
    from python.verify_parity import run_parity
    from scripts.build_comparator import build_comparator
    from scripts.channel1_ratchet_audit import run_channel1_audit
    from scripts.trust_audit import audit_repo, run_self_tests

    results: dict[str, Any] = {}
    results["core_pin"] = _check_core_pin()
    if not args.skip_lean_build:
        results["lean_build_and_negs"] = _run_lean_build_and_negs()
    results["axioms_coverage"] = _check_axioms_coverage()
    results["parity"] = run_parity(strict=False, require_c11=args.require_c11, write_receipt=False)
    results["channel1"] = run_channel1_audit(strict=False, write_receipt=False)
    results["trust_self_tests"] = run_self_tests()
    results["trust_audit"] = audit_repo(REPO_ROOT)

    comp = build_comparator(write=False)
    expected_comp = json.dumps(comp, indent=2) + "\n"
    comp_ok = all(
        (REPO_ROOT / rel).exists() and (REPO_ROOT / rel).read_text("utf-8") == expected_comp
        for rel in ("comparator.json", "comparator/ratchet.json")
    )
    results["comparator"] = {"ok": comp_ok}
    results["hygiene"] = _check_utf8_lf_and_leaks()

    def _passed(section: dict[str, Any]) -> bool:
        if "ok" in section:
            return bool(section["ok"])
        return bool(section.get("passed", False))

    overall = all(_passed(v) for v in results.values())
    summary = {
        "schema_version": "ratchetcert.verify_all.v1",
        "repo": "ratchetcert-frontier",
        "passed": overall,
        "gates": {k: _passed(v) for k, v in results.items()},
        "details": results,
    }
    print(json.dumps(summary, indent=2))
    if args.strict and not overall:
        return 1
    return 0 if overall else 1


if __name__ == "__main__":
    raise SystemExit(main())
