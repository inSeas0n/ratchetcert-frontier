#!/usr/bin/env python3
"""AST-Hardened Anti-Goodhart Dual-TCB Boundary Auditor & 16-Check Self-Test for RatchetCert.

Enforces:
- 4-strata project-owned partition (excluding `lean/Vendor/ConstellationCoreSingle.lean` v1.8.0
  and `lean/neg/`):
    Stratum 1 (Tier-1 SecuritySpec): `lean/RatchetCert/Spec/SecuritySpec.lean` (<= 5.0% owned LOC)
    Stratum 2 (Tier-2 Models):       `lean/RatchetCert/Spec/{PqxdhAndCounters,SkippedKeysAndErasure,
                                      PcsAndAdBinding,ConstantTimeAndRollback,VectorSchema}.lean`
    Stratum 3 (Disjoint Proofs):     remaining project `lean/**/*.lean`
    Stratum 4 (Safe Host & C11):     `python/**/*.py`, `csrc/**/*.c`, `scripts/*.py`, `tests/*.py`
- Stratum 5 (Vendored Shared Proof Canon): `lean/Vendor/ConstellationCoreSingle.lean` (v1.8.0)
  STRICTLY EXCLUDED from both Tier-1 numerator and denominator (`anti_goodhart_vendor_excluded = True`).
- 0-LOC delta vs `rc trust-audit boundary . --exclude-dir neg`.
- Alias-aware + `marshal`/`ctypes`/`cffi` + `getattr` zero-exemption Python `ast.parse` scanner,
  string/char/primed-ident/interpolation-aware Lean hole/axiom scanner, and C11 comment/string-aware
  zero-heap / zero-FFI scanner.
"""

from __future__ import annotations

import argparse
import ast
import json
import os
import re
import tempfile
from pathlib import Path
from typing import Any

os.environ.setdefault("CUDA_VISIBLE_DEVICES", "-1")
os.environ.setdefault("HIPPO_TELEMETRY", "0")
os.environ.setdefault("CONNECTOME_DISABLE_LEDGER", "1")
os.environ.setdefault("PYTHONUTF8", "1")
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")
os.environ.setdefault("ELAN_NO_UPDATE", "1")

TIER1_FILES: frozenset[str] = frozenset({"lean/RatchetCert/Spec/SecuritySpec.lean"})
TIER2_FILES: frozenset[str] = frozenset(
    {
        "lean/RatchetCert/Spec/PqxdhAndCounters.lean",
        "lean/RatchetCert/Spec/SkippedKeysAndErasure.lean",
        "lean/RatchetCert/Spec/PcsAndAdBinding.lean",
        "lean/RatchetCert/Spec/ConstantTimeAndRollback.lean",
        "lean/RatchetCert/Spec/VectorSchema.lean",
    }
)
VENDOR_PREFIX = "lean/Vendor/"

SKIP_DIRS: frozenset[str] = frozenset(
    {
        ".git",
        ".lake",
        ".venv",
        ".pytest_cache",
        ".ruff_cache",
        ".mypy_cache",
        ".ty_cache",
        "__pycache__",
        "third_party",
        "neg",
        "build",
        "out",
        "tmp",
    }
)

LEAN_FORBIDDEN_RE = re.compile(
    r"(?:\b(?:sorry|sorryAx|admit|native_decide|unsafe|partial)\b"
    r"|Lean\.ofReduceBool|Lean\.trustCompiler"
    r"|@\[[^\]]*\b(?:implemented_by|extern)\b)"
)
LEAN_AXIOM_DECL_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|local|scoped|noncomputable)\s+)*axiom\b"
)
LEAN_CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^\n])|[^'\\\n])'")

C11_FORBIDDEN_RE = re.compile(
    r'(?:\b(?:malloc|calloc|realloc|free|system|popen|dlopen|execve)\s*\(|extern\s+"C")'
)

PY_FORBIDDEN_IMPORTS: frozenset[str] = frozenset({"ctypes", "cffi", "marshal"})
PY_FORBIDDEN_CALLS: frozenset[str] = frozenset({"eval", "exec", "compile", "__import__"})
PY_FORBIDDEN_ATTRS: frozenset[tuple[str, str]] = frozenset(
    {
        ("builtins", "eval"),
        ("builtins", "exec"),
        ("builtins", "compile"),
        ("builtins", "__import__"),
        ("os", "system"),
        ("os", "popen"),
        ("pickle", "loads"),
        ("pickle", "load"),
    }
)


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def strip_lean_comments_for_loc(text: str) -> list[str]:
    """Strip Lean `--` and nested `/- ... -/` comments while preserving string/char literals."""
    out: list[str] = []
    i, n = 0, len(text)
    depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                c = text[i]
                out.append(c)
                if c == "\\" and i + 1 < n:
                    out.append(text[i + 1])
                    i += 2
                    continue
                i += 1
                if c == '"':
                    break
            continue
        if ch == "'" and (i == 0 or not _is_lean_ident_char(text[i - 1])):
            m = LEAN_CHAR_LIT_RE.match(text, i)
            if m:
                out.append(m.group(0))
                i = m.end()
                continue
        out.append(ch)
        i += 1
    return [ln for ln in "".join(out).splitlines() if ln.strip()]


def strip_lean_comments_and_strings(text: str) -> list[str]:
    """Strip Lean comments and mask non-interpolated literals while exposing `s!"{...}"` exprs."""
    out_chars: list[str] = []
    i, n = 0, len(text)
    block_depth = 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out_chars.append("\n")
                i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        if (
            ch == "s"
            and nxt == "!"
            and i + 2 < n
            and text[i + 2] == '"'
            and (i == 0 or not _is_lean_ident_char(text[i - 1]))
        ):
            out_chars.extend(["s", "!", '"'])
            i += 3
            brace_depth = 0
            in_inner_str = False
            while i < n:
                c = text[i]
                if brace_depth > 0:
                    if in_inner_str:
                        if c == "\\" and i + 1 < n:
                            out_chars.extend([" ", " "])
                            i += 2
                            continue
                        if c == '"':
                            in_inner_str = False
                            out_chars.append('"')
                            i += 1
                            continue
                        out_chars.append("\n" if c == "\n" else " ")
                        i += 1
                        continue
                    if c == '"':
                        in_inner_str = True
                        out_chars.append('"')
                        i += 1
                        continue
                    if c == "{":
                        brace_depth += 1
                    elif c == "}":
                        brace_depth -= 1
                    out_chars.append(c)
                    i += 1
                    continue
                if c == "\\" and i + 1 < n:
                    out_chars.extend([" ", " "])
                    i += 2
                    continue
                if c == "{":
                    brace_depth = 1
                    out_chars.append("{")
                    i += 1
                    continue
                if c == '"':
                    out_chars.append('"')
                    i += 1
                    break
                out_chars.append("\n" if c == "\n" else " ")
                i += 1
            continue
        if ch == '"':
            out_chars.append('"')
            i += 1
            while i < n:
                c = text[i]
                if c == "\\" and i + 1 < n:
                    out_chars.extend([" ", " "])
                    i += 2
                    continue
                if c == '"':
                    out_chars.append('"')
                    i += 1
                    break
                out_chars.append("\n" if c == "\n" else " ")
                i += 1
            continue
        if ch == "'" and (i == 0 or not _is_lean_ident_char(text[i - 1])):
            m = LEAN_CHAR_LIT_RE.match(text, i)
            if m:
                out_chars.append("'" + (" " * (m.end() - i - 2)) + "'")
                i = m.end()
                continue
        out_chars.append(ch)
        i += 1
    return "".join(out_chars).splitlines()


def strip_c_comments_and_strings(text: str, *, mask_strings: bool) -> list[str]:
    """Strip C11 `//` and `/* ... */` comments; optionally mask string/char literals."""
    out: list[str] = []
    i, n = 0, len(text)
    in_block = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_block:
            if ch == "*" and nxt == "/":
                in_block = False
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == "/" and nxt == "/":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "*":
            in_block = True
            i += 2
            continue
        if ch in ('"', "'"):
            quote = ch
            out.append(quote)
            i += 1
            while i < n:
                c = text[i]
                if c == "\\" and i + 1 < n:
                    if mask_strings:
                        out.extend([" ", " "])
                    else:
                        out.extend([c, text[i + 1]])
                    i += 2
                    continue
                if c == quote:
                    out.append(quote)
                    i += 1
                    break
                out.append("\n" if c == "\n" else (" " if mask_strings else c))
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out).splitlines()


def count_rc_matching_loc(text: str, ext: str) -> int:
    """Count non-blank non-comment lines matching `rc trust-audit boundary` (0-LOC delta)."""
    if ext == ".lean":
        return len(strip_lean_comments_for_loc(text))
    if ext == ".c":
        return sum(1 for ln in strip_c_comments_and_strings(text, mask_strings=False) if ln.strip())
    # Match `rc trust-audit boundary` exact Python line counter (skips comments & docstrings).
    count = 0
    in_triple: str | None = None
    for raw in text.splitlines():
        s = raw.strip()
        if not s:
            continue
        if in_triple is not None:
            if in_triple in s:
                in_triple = None
            continue
        if s.startswith("#"):
            continue
        if s.startswith('"""') or s.startswith("'''"):
            quote = s[:3]
            if s.count(quote) >= 2 and len(s) >= 6:
                continue
            in_triple = quote
            continue
        count += 1
    return count


def scan_python_ast(text: str) -> list[str]:
    """Zero-exemption Python `ast.parse` security scanner catching aliases, marshal, getattr."""
    findings: set[str] = set()
    try:
        tree = ast.parse(text)
    except SyntaxError as exc:
        return [f"SyntaxError:L{exc.lineno}"]

    mod_aliases: dict[str, str] = {}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".", 1)[0]
                mod_aliases[alias.asname or root_mod] = root_mod
                if root_mod in PY_FORBIDDEN_IMPORTS:
                    findings.add(f"import:{root_mod}")
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".", 1)[0]
            if mod in PY_FORBIDDEN_IMPORTS:
                findings.add(f"from_import:{mod}")
            for alias in node.names:
                if (mod, alias.name) in PY_FORBIDDEN_ATTRS:
                    findings.add(f"from_call:{mod}.{alias.name}")

    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            base_mod = mod_aliases.get(node.value.id, node.value.id)
            pair = (base_mod, node.attr)
            if pair in PY_FORBIDDEN_ATTRS:
                findings.add(f"attr:{pair[0]}.{pair[1]}")
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in PY_FORBIDDEN_CALLS:
                findings.add(f"call:{fn.id}")
            elif (
                isinstance(fn, ast.Name)
                and fn.id == "getattr"
                and len(node.args) >= 2
                and isinstance(node.args[0], ast.Name)
                and isinstance(node.args[1], ast.Constant)
                and isinstance(node.args[1].value, str)
            ):
                base_mod = mod_aliases.get(node.args[0].id, node.args[0].id)
                if (base_mod, node.args[1].value) in PY_FORBIDDEN_ATTRS:
                    findings.add(f"getattr:{base_mod}.{node.args[1].value}")
            elif isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name):
                base_mod = mod_aliases.get(fn.value.id, fn.value.id)
                pair = (base_mod, fn.attr)
                if pair in PY_FORBIDDEN_ATTRS:
                    findings.add(f"call:{pair[0]}.{pair[1]}")
            for kw in node.keywords:
                if (
                    kw.arg == "shell"
                    and isinstance(kw.value, ast.Constant)
                    and kw.value.value is True
                ):
                    findings.add("call:subprocess(shell=True)")
    return sorted(findings)


def scan_c11_source(text: str) -> list[str]:
    """Scan C11 source (excluding comments and non-linkage string literals) for forbidden ops."""
    findings: list[str] = []
    # Keep `extern "C"` visible while masking all other string literals.
    unmasked_lines = strip_c_comments_and_strings(text, mask_strings=False)
    masked_lines = strip_c_comments_and_strings(text, mask_strings=True)
    for lineno, (raw_ln, m_ln) in enumerate(zip(unmasked_lines, masked_lines, strict=True), 1):
        if re.search(r'extern\s+"C"', raw_ln):
            findings.append(f'L{lineno}:extern "C"')
        for m in C11_FORBIDDEN_RE.finditer(m_ln):
            findings.append(f"L{lineno}:{m.group(0).strip()}")
    return findings


def _should_skip(rel_parts: tuple[str, ...]) -> bool:
    return any(p in SKIP_DIRS for p in rel_parts)


def audit_repo(repo_root: Path, *, max_tier1_ratio: float = 0.05) -> dict[str, Any]:
    """Scan repo and emit Anti-Goodhart Dual-TCB report (4-strata owned + Stratum 5 vendor)."""
    repo = repo_root.resolve()
    tier1_loc = 0
    tier2_loc = 0
    proof_lean_loc = 0
    safe_host_py_loc = 0
    safe_host_c_loc = 0
    vendored_loc = 0
    lean_holes: list[dict[str, Any]] = []
    py_violations: list[dict[str, Any]] = []
    c11_violations: list[dict[str, Any]] = []
    per_file: list[dict[str, Any]] = []

    for p in sorted(repo.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(repo)
        if _should_skip(rel.parts):
            continue
        rel_posix = rel.as_posix()
        if p.suffix == ".lean":
            raw = p.read_text(encoding="utf-8")
            loc = count_rc_matching_loc(raw, ".lean")
            masked_lines = strip_lean_comments_and_strings(raw)
            masked_text = "\n".join(masked_lines)
            for lineno, ln in enumerate(masked_lines, 1):
                for m in LEAN_FORBIDDEN_RE.finditer(ln):
                    lean_holes.append({"file": rel_posix, "line": lineno, "token": m.group(0)})
            for m in LEAN_AXIOM_DECL_RE.finditer(masked_text):
                lineno = masked_text[: m.start()].count("\n") + 1
                lean_holes.append({"file": rel_posix, "line": lineno, "token": "axiom"})
            if rel_posix.startswith(VENDOR_PREFIX):
                stratum = "stratum5_vendored_canon"
                vendored_loc += loc
            elif rel_posix in TIER1_FILES:
                stratum = "stratum1_tier1_spec"
                tier1_loc += loc
            elif rel_posix in TIER2_FILES:
                stratum = "stratum2_tier2_model"
                tier2_loc += loc
            else:
                stratum = "stratum3_disjoint_proofs"
                proof_lean_loc += loc
            per_file.append({"file": rel_posix, "stratum": stratum, "code_loc": loc})
        elif p.suffix == ".py":
            raw = p.read_text(encoding="utf-8")
            loc = count_rc_matching_loc(raw, ".py")
            for h in scan_python_ast(raw):
                py_violations.append({"file": rel_posix, "detail": h})
            safe_host_py_loc += loc
            per_file.append(
                {"file": rel_posix, "stratum": "stratum4_safe_host_python", "code_loc": loc}
            )
        elif p.suffix == ".c":
            raw = p.read_text(encoding="utf-8")
            loc = count_rc_matching_loc(raw, ".c")
            for h in scan_c11_source(raw):
                c11_violations.append({"file": rel_posix, "detail": h})
            safe_host_c_loc += loc
            per_file.append(
                {"file": rel_posix, "stratum": "stratum4_safe_host_c11", "code_loc": loc}
            )

    safe_host_loc = safe_host_py_loc + safe_host_c_loc
    project_owned_loc = tier1_loc + tier2_loc + proof_lean_loc + safe_host_loc
    full_repo_loc = project_owned_loc + vendored_loc
    machine_verified_loc = tier1_loc + tier2_loc + proof_lean_loc + vendored_loc
    tier1_ratio = (tier1_loc / project_owned_loc) if project_owned_loc > 0 else 1.0
    full_ratio = (tier1_loc / full_repo_loc) if full_repo_loc > 0 else 1.0
    total_holes = len(lean_holes) + len(py_violations) + len(c11_violations)
    passed = project_owned_loc > 0 and tier1_ratio <= max_tier1_ratio and total_holes == 0
    return {
        "schema_version": "ratchetcert.dual_tcb.v1",
        "ok": passed,
        "passed": passed,
        "anti_goodhart_vendor_excluded": True,
        "max_tier1_ratio": max_tier1_ratio,
        "sorry_count": sum(1 for h in lean_holes if "sorry" in h["token"]),
        "critical_lean_hole_count": len(lean_holes),
        "boundary_loc": 0 if passed else total_holes,
        "tier1_owned_ratio": round(tier1_ratio, 6),
        "tier1_inclusive_ratio": round(full_ratio, 6),
        "files_scanned_project": sum(
            1 for f in per_file if f["stratum"] != "stratum5_vendored_canon"
        ),
        "files_scanned_total": len(per_file),
        "rc_boundary_alignment": {
            "total_loc": full_repo_loc,
            "machine_verified_loc": machine_verified_loc,
            "safe_host_loc": safe_host_loc,
            "boundary_loc": 0 if passed else total_holes,
        },
        "strata_4_project_owned": {
            "tier1_spec_loc": tier1_loc,
            "tier2_model_loc": tier2_loc,
            "disjoint_proof_lean_loc": proof_lean_loc,
            "safe_host_python_loc": safe_host_py_loc,
            "safe_host_c11_loc": safe_host_c_loc,
            "safe_host_total_loc": safe_host_loc,
            "total_project_owned_loc": project_owned_loc,
            "tier1_ratio": round(tier1_ratio, 6),
            "tier1_percent": round(tier1_ratio * 100.0, 4),
        },
        "stratum_5_vendored_canon": {
            "vendored_canon_loc": vendored_loc,
            "full_repo_loc": full_repo_loc,
            "full_repo_tier1_ratio": round(full_ratio, 6),
            "full_repo_tier1_percent": round(full_ratio * 100.0, 4),
        },
        "lean_holes_count": len(lean_holes),
        "lean_holes": lean_holes,
        "python_violations_count": len(py_violations),
        "python_violations": py_violations,
        "c11_violations_count": len(c11_violations),
        "c11_violations": c11_violations,
        "per_file": per_file,
    }


def run_self_tests() -> dict[str, Any]:
    """Run 16 adversarial scanner & Anti-Goodhart self-tests (must pass 16/16)."""
    results: list[dict[str, Any]] = []

    def _rec(name: str, ok: bool) -> None:
        results.append({"case": name, "passed": bool(ok)})

    # 1. Anti-Goodhart: huge vendored canon MUST NOT hide >5% project-owned Tier-1 breach.
    with tempfile.TemporaryDirectory() as td:
        r = Path(td)
        (r / "lean" / "RatchetCert" / "Spec").mkdir(parents=True)
        (r / "lean" / "Vendor").mkdir(parents=True)
        (r / "lean" / "RatchetCert" / "Spec" / "SecuritySpec.lean").write_text(
            "\n".join(f"def s{i} : Prop := True" for i in range(12)) + "\n", encoding="utf-8"
        )
        (r / "lean" / "RatchetCert" / "Spec" / "PqxdhAndCounters.lean").write_text(
            "\n".join(f"def m{i} : Nat := {i}" for i in range(100)) + "\n", encoding="utf-8"
        )
        (r / "lean" / "Vendor" / "ConstellationCoreSingle.lean").write_text(
            "\n".join(f"def v{i} : Nat := {i}" for i in range(5169)) + "\n", encoding="utf-8"
        )
        rep = audit_repo(r, max_tier1_ratio=0.05)
        _rec(
            "01_anti_goodhart_vendor_excluded",
            not rep["passed"] and rep["strata_4_project_owned"]["tier1_ratio"] > 0.05,
        )

    # 2. Lean interpolated string `s!"{sorry}"` MUST be caught.
    masked = "\n".join(strip_lean_comments_and_strings('def x := s!"val={sorry}"\n'))
    _rec("02_lean_interpolated_sorry_caught", bool(LEAN_FORBIDDEN_RE.search(masked)))

    # 3. Lean plain string literal containing "sorry" MUST NOT false-positive.
    masked_str = "\n".join(strip_lean_comments_and_strings('def x := "not a sorry hole"\n'))
    _rec("03_lean_plain_string_sorry_ignored", not bool(LEAN_FORBIDDEN_RE.search(masked_str)))

    # 4. Lean primed identifier `s'` MUST NOT swallow remainder as char literal.
    masked_prime = "\n".join(
        strip_lean_comments_and_strings("theorem bad (s' : Nat) : True := by sorry\n")
    )
    _rec("04_lean_primed_ident_sorry_caught", bool(LEAN_FORBIDDEN_RE.search(masked_prime)))

    # 5. Lean nested block comment `/- /- sorry -/ -/` MUST NOT false-positive.
    masked_nest = "\n".join(
        strip_lean_comments_and_strings("/- outer /- sorry -/ still comment -/\ndef ok := 1\n")
    )
    _rec("05_lean_nested_comment_ignored", not bool(LEAN_FORBIDDEN_RE.search(masked_nest)))

    # 6. Lean `protected axiom` / `@[simp] axiom` MUST be caught.
    masked_ax = "\n".join(
        strip_lean_comments_and_strings("@[simp] protected axiom badAx : False\n")
    )
    _rec("06_lean_protected_axiom_caught", bool(LEAN_AXIOM_DECL_RE.search(masked_ax)))

    # 7. Lean `native_decide` MUST be caught.
    masked_nd = "\n".join(
        strip_lean_comments_and_strings("theorem t : True := by native_decide\n")
    )
    _rec("07_lean_native_decide_caught", bool(LEAN_FORBIDDEN_RE.search(masked_nd)))

    # 8. Python aliased `import builtins as b; b.eval("1")` MUST be caught.
    _rec(
        "08_py_aliased_builtins_eval_caught",
        "call:builtins.eval" in scan_python_ast("import builtins as b\nb.eval('1')\n"),
    )

    # 9. Python `getattr(os_alias, "system")` MUST be caught.
    _rec(
        "09_py_getattr_os_system_caught",
        "getattr:os.system" in scan_python_ast("import os as o\ngetattr(o, 'system')('id')\n"),
    )

    # 10. Python `import marshal, ctypes` MUST be caught.
    hits10 = scan_python_ast("import marshal, ctypes\n")
    _rec("10_py_marshal_ctypes_caught", "import:marshal" in hits10 and "import:ctypes" in hits10)

    # 11. Python `subprocess.run(..., shell=True)` MUST be caught.
    _rec(
        "11_py_subprocess_shell_true_caught",
        "call:subprocess(shell=True)"
        in scan_python_ast("import subprocess\nsubprocess.run(['ls'], shell=True)\n"),
    )

    # 12. Clean stdlib Python module produces 0 violations.
    _rec(
        "12_py_clean_stdlib_zero_hits",
        len(scan_python_ast("import hashlib\nh = hashlib.sha256(b'ok').digest()\n")) == 0,
    )

    # 13. C11 `malloc(32)` and `extern "C"` MUST be caught.
    c_bad = 'extern "C" void *f(void) { return malloc(32); }\n'
    c_hits = scan_c11_source(c_bad)
    _rec(
        "13_c11_heap_and_extern_c_caught",
        any('extern "C"' in h for h in c_hits) and any("malloc(" in h for h in c_hits),
    )

    # 14. C11 comment/string mentioning `malloc(` MUST NOT false-positive.
    c_clean = '/* malloc(32) never called */\nconst char *s = "free(x)";\nint main(void) { return 0; }\n'
    _rec("14_c11_comment_string_ignored", len(scan_c11_source(c_clean)) == 0)

    # 15. Python indirect attribute binding `fn = os.system; fn("id")` MUST be caught.
    _rec(
        "15_py_indirect_attr_binding_caught",
        "attr:os.system" in scan_python_ast("import os\nfn = os.system\nfn('id')\n"),
    )

    # 16. Lean `s!"{"}"}{sorry}"` inner string brace MUST NOT mask trailing `{sorry}`.
    masked_brace = "\n".join(strip_lean_comments_and_strings('def x := s!"{"}"}{sorry}"\n'))
    _rec("16_lean_interp_inner_brace_sorry_caught", bool(LEAN_FORBIDDEN_RE.search(masked_brace)))

    passed_count = sum(1 for item in results if item["passed"])
    return {
        "schema_version": "ratchetcert.trust_audit.self_test.v1",
        "passed": passed_count == len(results),
        "tests_total": len(results),
        "tests_passed": passed_count,
        "status": "PASS" if passed_count == len(results) else "FAIL",
        "cases": results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Anti-Goodhart Dual-TCB auditor for RatchetCert-Frontier."
    )
    parser.add_argument("--self-test", action="store_true", help="Run 16/16 scanner self-tests.")
    parser.add_argument("--pretty", action="store_true", help="Pretty-print JSON output.")
    sub = parser.add_subparsers(dest="cmd")

    p_bnd = sub.add_parser("boundary", help="Scan repository Dual-TCB boundary.")
    p_bnd.add_argument("repo", nargs="?", default=".", help="Repository root path.")
    p_bnd.add_argument("--max-ratio", type=float, default=0.05, help="Max Tier-1 owned ratio.")
    p_bnd.add_argument("--write", type=Path, default=None, help="Write JSON report to path.")
    p_bnd.add_argument("--pretty", action="store_true", help="Pretty-print JSON output.")

    p_st = sub.add_parser("self-test", help="Run 16/16 hard-negative scanner self-tests.")
    p_st.add_argument("--pretty", action="store_true", help="Pretty-print JSON output.")

    args = parser.parse_args(argv)
    if args.self_test or args.cmd == "self-test":
        res = run_self_tests()
        print(json.dumps(res, indent=2) if args.pretty else json.dumps(res))
        return 0 if res["passed"] else 1

    repo = Path(getattr(args, "repo", ".")).resolve()
    max_ratio = float(getattr(args, "max_ratio", 0.05))
    write_path: Path | None = getattr(args, "write", None)
    rep = audit_repo(repo, max_tier1_ratio=max_ratio)
    if write_path is not None:
        write_path.parent.mkdir(parents=True, exist_ok=True)
        write_path.write_text(json.dumps(rep, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(rep, indent=2) if args.pretty else json.dumps(rep))
    return 0 if rep["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
