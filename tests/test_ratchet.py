#!/usr/bin/env python3
"""Stdlib-only test suite for #96 RatchetCert-Frontier (runs cleanly under pytest & ty)."""

from __future__ import annotations

import json
import pathlib

from python.ratchet_cert import (
    MAX_CHAIN_MSG,
    MAX_SKIP,
    MAX_STORED_SKIPPED,
    MIN_AEAD_TAG_BYTES,
    RFC7748_LOW_ORDER_POINTS,
    ct_eq_bytes,
    eval_vector,
    explicit_zeroize_bytearray,
    is_all_zero_bytes,
    is_low_order_x25519,
    rc01_check_pqxdh,
    rc02_check_counter_order,
    rc03_check_skipped_keys,
    rc04_check_forward_erasure,
    rc05_check_pcs_healing,
    rc06_check_ad_binding,
    rc07_check_ct_and_dh,
    rc08_check_rollback_and_prev_chain,
)
from python.verify_parity import run_parity
from scripts.channel1_ratchet_audit import run_channel1_audit
from scripts.trust_audit import audit_repo, run_self_tests

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


def _assert_raises(exc_type: type[BaseException], fn: object, *args: object) -> None:
    assert callable(fn)
    try:
        fn(*args)
    except exc_type:
        return
    raise AssertionError(f"Expected {exc_type.__name__} to be raised")


def test_golden_vectors_balance_and_parity() -> None:
    receipt = run_parity(strict=False, require_c11=False, write_receipt=False)
    assert receipt["passed"] is True
    assert receipt["total_vectors"] == 160
    assert receipt["unique_payload_count"] == 160
    assert receipt["accept_vectors"] == 80
    assert receipt["reject_vectors"] == 80
    assert receipt["python_matched"] == 160
    assert receipt["python_pearson_r"] == 1.0
    assert receipt["python_max_abs_drift"] == 0.0
    if receipt["c11_kernel"]["executed"]:
        assert receipt["three_way_verified"] is True
        assert receipt["c11_kernel"]["matched"] == 160
        assert receipt["c11_kernel"]["max_abs_drift"] == 0.0


def test_ten_witness_slots_rejected() -> None:
    # W1..W8 + M1..M2 exact bug witnesses (1:1 with BugInjection/All.lean & docs/REPORT.md).
    assert rc01_check_pqxdh(True, False, False, True, 128, 32) is False  # W1
    assert rc02_check_counter_order(0, MAX_CHAIN_MSG, 0, 0) is False  # W2
    assert rc03_check_skipped_keys(0, 50000, 0, False) is False  # W3
    assert rc04_check_forward_erasure(5, 10, True, False, False) is False  # W4
    assert rc05_check_pcs_healing(2, 3, 5, False, True, False) is False  # W5
    assert rc06_check_ad_binding(True, True, False, True, False, True, 48) is False  # W6
    assert rc07_check_ct_and_dh(True, 1, False, False, 16) is False  # W7
    assert rc08_check_rollback_and_prev_chain(5, 4, 0, 99999, 100) is False  # W8
    assert rc03_check_skipped_keys(0, 500, 1600, False) is False  # M1
    assert rc08_check_rollback_and_prev_chain(5, 5, 0, 10, 100) is False  # M2


def test_rfc7748_low_order_and_zeroize() -> None:
    assert len(RFC7748_LOW_ORDER_POINTS) == 14
    for pt in RFC7748_LOW_ORDER_POINTS:
        assert is_low_order_x25519(pt) is True
    assert is_low_order_x25519(bytes([9]) + bytes(31)) is False
    assert is_low_order_x25519(b"short") is True

    buf = bytearray(b"\xab" * 32)
    assert is_all_zero_bytes(buf) is False
    explicit_zeroize_bytearray(buf)
    assert is_all_zero_bytes(buf) is True
    assert ct_eq_bytes(b"\x01\x02", b"\x01\x02") is True
    assert ct_eq_bytes(b"\x01\x02", b"\x01\x03") is False
    assert ct_eq_bytes(b"\x01", b"\x01\x02") is False


def test_boundary_edges() -> None:
    assert rc03_check_skipped_keys(0, MAX_SKIP, 0, False) is True
    assert rc03_check_skipped_keys(0, MAX_SKIP + 1, 0, False) is False
    assert rc03_check_skipped_keys(0, 0, MAX_STORED_SKIPPED, False) is True
    assert rc03_check_skipped_keys(0, 0, MAX_STORED_SKIPPED + 1, False) is False
    assert rc06_check_ad_binding(True, True, True, True, True, True, MIN_AEAD_TAG_BYTES) is True
    assert (
        rc06_check_ad_binding(True, True, True, True, True, True, MIN_AEAD_TAG_BYTES - 1) is False
    )
    _assert_raises(ValueError, eval_vector, {"params": {"invariant": "RC99"}})


def test_channel1_audit_readonly() -> None:
    receipt = run_channel1_audit(strict=False, write_receipt=False)
    assert receipt["passed"] is True
    assert receipt["read_only"] is True
    assert receipt["external_writes"] == 0
    assert receipt["sqlite_ro_probe"]["ro_write_rejected"] is True
    assert receipt["checks_passed"] == receipt["checks_total"] == 8


def test_trust_audit_self_tests_and_repo() -> None:
    st = run_self_tests()
    assert st["passed"] is True
    assert st["tests_passed"] == st["tests_total"] >= 16
    rep = audit_repo(REPO_ROOT)
    assert rep["passed"] is True
    assert rep["sorry_count"] == 0
    assert rep["critical_lean_hole_count"] == 0
    assert rep["boundary_loc"] == 0
    assert rep["tier1_owned_ratio"] <= 0.05
    assert rep["tier1_inclusive_ratio"] <= rep["tier1_owned_ratio"]


def test_constellation_core_v180_pin() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text("utf-8"))
    assert pin["version"] == "1.8.0"
    assert pin["anti_goodhart_vendor_excluded"] is True
    assert pin["sha256"] == "6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9"
