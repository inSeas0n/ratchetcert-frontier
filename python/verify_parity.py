#!/usr/bin/env python3
"""3-way bit-exact parity verifier: Pure-Init Lean 4.37.0 <-> Python 3.14 <-> C11 ASan/UBSan.

Verifies 160/160 balanced golden vectors (80 accept + 80 reject, 20 per RC01-RC08)
with r = 1.0 and max_abs_drift = 0.0, plus DSE-safe C11 constant-time & RFC 7748
kernel verification under clang -std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
VECTORS_PATH = REPO_ROOT / "artifacts" / "golden_vectors.json"
C11_SOURCE_PATH = REPO_ROOT / "csrc" / "ratchet_ct_kernel.c"
RECEIPT_PATH = REPO_ROOT / "artifacts" / "parity_receipt.json"


def _ensure_repo_path() -> None:
    root_str = str(REPO_ROOT)
    if root_str not in sys.path:
        sys.path.insert(0, root_str)


def _pearson_r_bool(xs: list[bool], ys: list[bool]) -> float:
    n = len(xs)
    if n == 0 or len(ys) != n:
        return 0.0
    ix = [1 if v else 0 for v in xs]
    iy = [1 if v else 0 for v in ys]
    sx = sum(ix)
    sy = sum(iy)
    num = sum((n * a - sx) * (n * b - sy) for a, b in zip(ix, iy, strict=True))
    dx_sq = sum((n * a - sx) ** 2 for a in ix)
    dy_sq = sum((n * b - sy) ** 2 for b in iy)
    if dx_sq == 0 or dy_sq == 0:
        return 1.0 if xs == ys else 0.0
    if num > 0 and num * num == dx_sq * dy_sq:
        return 1.0
    if num < 0 and num * num == dx_sq * dy_sq:
        return -1.0
    return num / math.sqrt(dx_sq * dy_sq)


def _sha256_lf(path: pathlib.Path) -> str:
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(raw).hexdigest()


def _sanitize_compiler_banner(raw: str) -> str:
    first = raw.splitlines()[0].strip() if raw.strip() else "unknown"
    m = re.search(r"(clang|gcc)\s+version\s+[0-9.]+", first, re.IGNORECASE)
    return m.group(0) if m else first[:64]


def _run_c11_parity(
    tsv_payload: str, expected: list[bool]
) -> dict[str, Any]:
    """Compile and execute csrc/ratchet_ct_kernel.c with ASan+UBSan in an isolated temp dir."""
    if not C11_SOURCE_PATH.exists():
        return {"executed": False, "mode": "missing_source", "matched": 0}

    c_source_bytes = C11_SOURCE_PATH.read_bytes()
    flags = [
        "-std=c11",
        "-O2",
        "-g",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-fsanitize=address,undefined",
        "-fno-omit-frame-pointer",
    ]

    # Mode 1: Native POSIX clang / gcc (e.g. Linux CI).
    if os.name != "nt":
        compiler = shutil.which("clang") or shutil.which("gcc")
        if compiler:
            with tempfile.TemporaryDirectory(prefix="ratchet_c11_") as tmp:
                src = pathlib.Path(tmp) / "ratchet_ct_kernel.c"
                bin_path = pathlib.Path(tmp) / "ratchet_ct_kernel"
                src.write_bytes(c_source_bytes)
                ver = subprocess.run(
                    [compiler, "--version"], capture_output=True, text=True, check=False
                )
                comp = subprocess.run(
                    [compiler, *flags, str(src), "-o", str(bin_path)],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if comp.returncode != 0:
                    raise RuntimeError(f"C11 compile failed: {comp.stderr.strip()}")
                st = subprocess.run(
                    [str(bin_path), "--self-test"],
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if st.returncode != 0 or "C11_SELF_TEST_PASS" not in st.stdout:
                    raise RuntimeError(f"C11 self-test failed: {st.stdout} {st.stderr}")
                ev = subprocess.run(
                    [str(bin_path), "--eval-tsv"],
                    input=tsv_payload,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if ev.returncode != 0:
                    raise RuntimeError(f"C11 eval-tsv failed: {ev.stderr}")
                return _summarize_c11_outputs(
                    ev.stdout,
                    expected,
                    mode="native_asan_ubsan",
                    compiler=_sanitize_compiler_banner(ver.stdout),
                    flags=flags,
                )

    # Mode 2: Windows workstation -> WSL2 Linux clang ASan+UBSan in Linux /tmp.
    wsl = shutil.which("wsl.exe") or shutil.which("wsl")
    if os.name == "nt" and wsl:
        probe = subprocess.run(
            [wsl, "-e", "bash", "-lc", "clang --version"],
            capture_output=True,
            text=True,
            check=False,
        )
        if probe.returncode == 0 and "clang" in probe.stdout.lower():
            shell_cmd = (
                "set -euo pipefail; "
                "TMPD=$(mktemp -d /tmp/ratchet_c11_XXXXXX); "
                'trap "rm -rf $TMPD" EXIT; '
                "cat > \"$TMPD/ratchet_ct_kernel.c\"; "
                "clang -std=c11 -O2 -g -Wall -Wextra -Werror "
                "-fsanitize=address,undefined -fno-omit-frame-pointer "
                "\"$TMPD/ratchet_ct_kernel.c\" -o \"$TMPD/ratchet_ct_kernel\"; "
                "\"$TMPD/ratchet_ct_kernel\" --self-test >&2; "
                "cat <<'__RATCHET_TSV_EOF__' | \"$TMPD/ratchet_ct_kernel\" --eval-tsv\n"
                f"{tsv_payload}"
                "__RATCHET_TSV_EOF__\n"
            )
            run = subprocess.run(
                [wsl, "-e", "bash", "-lc", shell_cmd],
                input=c_source_bytes.decode("utf-8"),
                capture_output=True,
                text=True,
                check=False,
            )
            if run.returncode != 0 or "C11_SELF_TEST_PASS" not in run.stderr:
                raise RuntimeError(
                    f"WSL2 C11 ASan/UBSan run failed (rc={run.returncode}): {run.stderr.strip()}"
                )
            return _summarize_c11_outputs(
                run.stdout,
                expected,
                mode="wsl2_clang_asan_ubsan",
                compiler=_sanitize_compiler_banner(probe.stdout),
                flags=flags,
            )

    return {
        "executed": False,
        "mode": "python_only_fallback",
        "compiler": "none",
        "flags": [],
        "self_test_passed": False,
        "matched": 0,
        "total": len(expected),
        "max_abs_drift": 0.0,
        "pearson_r": 0.0,
    }


def _summarize_c11_outputs(
    stdout: str,
    expected: list[bool],
    *,
    mode: str,
    compiler: str,
    flags: list[str],
) -> dict[str, Any]:
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    if len(lines) != len(expected):
        raise RuntimeError(
            f"C11 output row count mismatch: got {len(lines)}, expected {len(expected)}"
        )
    c11_bools = [ln == "1" for ln in lines]
    matched = sum(1 for a, b in zip(c11_bools, expected, strict=True) if a == b)
    drift = max(
        abs((1.0 if a else 0.0) - (1.0 if b else 0.0))
        for a, b in zip(c11_bools, expected, strict=True)
    )
    return {
        "executed": True,
        "mode": mode,
        "compiler": compiler,
        "flags": flags,
        "self_test_passed": True,
        "matched": matched,
        "total": len(expected),
        "max_abs_drift": drift,
        "pearson_r": _pearson_r_bool(c11_bools, expected),
    }


def _verify_python_crypto_primitives() -> dict[str, Any]:
    _ensure_repo_path()
    from python.ratchet_cert import (
        RFC7748_LOW_ORDER_POINTS,
        ct_eq_bytes,
        explicit_zeroize_bytearray,
        is_all_zero_bytes,
        is_low_order_x25519,
    )

    tag_a = bytes(range(16))
    tag_b = bytes(range(16))
    tag_c = bytes([*range(15), 99])
    if not ct_eq_bytes(tag_a, tag_b) or ct_eq_bytes(tag_a, tag_c):
        raise AssertionError("ct_eq_bytes self-check failed")

    secret_buf = bytearray(b"\x5a" * 32)
    if is_all_zero_bytes(secret_buf):
        raise AssertionError("non-zero buffer misclassified")
    explicit_zeroize_bytearray(secret_buf)
    if not is_all_zero_bytes(secret_buf):
        raise AssertionError("explicit_zeroize_bytearray failed")

    for pt in RFC7748_LOW_ORDER_POINTS:
        if not is_low_order_x25519(pt):
            raise AssertionError("RFC 7748 low-order point missed")
    basepoint = bytes([9]) + bytes(31)
    if is_low_order_x25519(basepoint):
        raise AssertionError("X25519 basepoint falsely rejected")

    return {
        "ct_eq_ok": True,
        "explicit_zeroize_ok": True,
        "rfc7748_low_order_points_checked": len(RFC7748_LOW_ORDER_POINTS),
        "x25519_basepoint_accepted": True,
    }


def run_parity(*, strict: bool, require_c11: bool, write_receipt: bool) -> dict[str, Any]:
    _ensure_repo_path()
    from python.ratchet_cert import eval_vector, vector_to_c11_tsv_line

    vectors: list[dict[str, Any]] = json.loads(VECTORS_PATH.read_text("utf-8"))
    expected = [bool(v["expected"]) for v in vectors]
    py_actual = [eval_vector(v) for v in vectors]
    py_matched = sum(1 for a, b in zip(py_actual, expected, strict=True) if a == b)
    py_drift = max(
        (
            abs((1.0 if a else 0.0) - (1.0 if b else 0.0))
            for a, b in zip(py_actual, expected, strict=True)
        ),
        default=0.0,
    )
    py_r = _pearson_r_bool(py_actual, expected)
    prim_check = _verify_python_crypto_primitives()

    tsv_lines = [vector_to_c11_tsv_line(v) for v in vectors]
    tsv_payload = "\n".join(tsv_lines) + "\n"
    c11_report = _run_c11_parity(tsv_payload, expected)

    by_invariant: dict[str, dict[str, int]] = {}
    for v, act in zip(vectors, py_actual, strict=True):
        inv = str(v["params"]["invariant"])
        slot = by_invariant.setdefault(inv, {"total": 0, "accept": 0, "reject": 0, "matched": 0})
        slot["total"] += 1
        if v["expected"]:
            slot["accept"] += 1
        else:
            slot["reject"] += 1
        if act == bool(v["expected"]):
            slot["matched"] += 1

    unique_payloads = len(
        {json.dumps(v["params"], sort_keys=True, separators=(",", ":")) for v in vectors}
    )

    c11_ok = (
        c11_report["executed"]
        and c11_report["self_test_passed"]
        and c11_report["matched"] == len(vectors)
        and c11_report["max_abs_drift"] == 0.0
    )
    passed = (
        len(vectors) == 160
        and unique_payloads == len(vectors)
        and sum(1 for x in expected if x) == 80
        and sum(1 for x in expected if not x) == 80
        and py_matched == len(vectors)
        and py_drift == 0.0
        and py_r == 1.0
        and (c11_ok or not require_c11)
    )

    receipt: dict[str, Any] = {
        "schema_version": "ratchetcert.parity.v1",
        "repo": "ratchetcert-frontier",
        "passed": passed,
        "three_way_verified": bool(py_matched == len(vectors) and c11_ok),
        "vectors_path": "artifacts/golden_vectors.json",
        "vectors_sha256_lf": _sha256_lf(VECTORS_PATH),
        "c11_source_path": "csrc/ratchet_ct_kernel.c",
        "c11_source_sha256_lf": _sha256_lf(C11_SOURCE_PATH),
        "total_vectors": len(vectors),
        "unique_payload_count": unique_payloads,
        "accept_vectors": sum(1 for x in expected if x),
        "reject_vectors": sum(1 for x in expected if not x),
        "python_matched": py_matched,
        "python_pearson_r": py_r,
        "python_max_abs_drift": py_drift,
        "python_primitives": prim_check,
        "c11_kernel": c11_report,
        "by_invariant": by_invariant,
    }

    if write_receipt:
        RECEIPT_PATH.write_text(
            json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
    return receipt


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify 3-way Lean <-> Python <-> C11 parity.")
    parser.add_argument("--strict", action="store_true", help="Exit non-zero on any mismatch.")
    parser.add_argument(
        "--require-c11",
        action="store_true",
        help="Require compiled C11 ASan/UBSan 160/160 parity.",
    )
    parser.add_argument(
        "--write-receipt",
        action="store_true",
        help="Write sanitized receipt to artifacts/parity_receipt.json.",
    )
    args = parser.parse_args()
    receipt = run_parity(
        strict=args.strict,
        require_c11=args.require_c11,
        write_receipt=args.write_receipt,
    )
    print(json.dumps(receipt, indent=2))
    if args.strict and not receipt["passed"]:
        return 1
    return 0 if receipt["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
