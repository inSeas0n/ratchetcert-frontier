#!/usr/bin/env python3
"""Stdlib-only exact reference engine for #98 RatchetCert-Frontier (RC01-RC08).

Mirrors `lean/RatchetCert/Spec/*.lean` and `csrc/ratchet_ct_kernel.c` bit-for-bit
using Python standard library primitives only (zero third-party dependencies).
"""

from __future__ import annotations

from typing import Any

MIN_PQXDH_DH_BYTES: int = 96
MIN_PQKEM_SS_BYTES: int = 32
MAX_CHAIN_MSG: int = (1 << 32) - 1
POW32: int = 1 << 32
MAX_SKIP: int = 1000
MAX_STORED_SKIPPED: int = 2000
MIN_AEAD_TAG_BYTES: int = 16
KEY_BYTES: int = 32

# All 14 canonical 32-byte little-endian RFC 7748 / Curve25519 low-order u-coordinates
# (the 5 field elements of order dividing 8 mod p = 2^255 - 19, including non-canonical
# p, p+1 and MSB bit-255=1 variants).
RFC7748_LOW_ORDER_HEX: tuple[str, ...] = (
    "0000000000000000000000000000000000000000000000000000000000000000",
    "0000000000000000000000000000000000000000000000000000000000000080",
    "0100000000000000000000000000000000000000000000000000000000000000",
    "0100000000000000000000000000000000000000000000000000000000000080",
    "e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800",
    "e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b880",
    "5f9c95bca3508c24b1d0b1559c83ef5b04445cc4581c8e86d8224eddd09f1157",
    "5f9c95bca3508c24b1d0b1559c83ef5b04445cc4581c8e86d8224eddd09f11d7",
    "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
    "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
    "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
    "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
)
RFC7748_LOW_ORDER_POINTS: tuple[bytes, ...] = tuple(
    bytes.fromhex(h) for h in RFC7748_LOW_ORDER_HEX
)


def ct_eq_bytes(a: bytes | bytearray, b: bytes | bytearray) -> bool:
    """Branchless bytewise equality accumulator matching Lean `ctBytesEq`."""
    if len(a) != len(b):
        return False
    acc = 0
    for x, y in zip(a, b, strict=True):
        acc |= x ^ y
    return acc == 0


def is_all_zero_bytes(buf: bytes | bytearray) -> bool:
    """Constant-scan all-zero detector matching Lean `isAllZeroBytes`."""
    acc = 0
    for byte in buf:
        acc |= byte
    return acc == 0


def is_low_order_x25519(point: bytes | bytearray) -> bool:
    """Detect all 14 canonical RFC 7748 Curve25519 low-order 32-byte points."""
    if len(point) != KEY_BYTES:
        return True
    matched = 0
    for bad in RFC7748_LOW_ORDER_POINTS:
        diff = 0
        for x, y in zip(point, bad, strict=True):
            diff |= x ^ y
        matched |= 1 if diff == 0 else 0
    return matched != 0


def explicit_zeroize_bytearray(buf: bytearray) -> None:
    """Overwrite every byte of a mutable key buffer with 0x00."""
    for idx in range(len(buf)):
        buf[idx] = 0


def rc01_check_pqxdh(
    dh_shared_nonzero: bool,
    pqkem_ss_nonzero: bool,
    transcript_hash_bound: bool,
    info_domain_valid: bool,
    dh_bytes: int = 128,
    kem_bytes: int = 32,
) -> bool:
    """RC01: PQXDH hybrid DH (>=96 B) + ML-KEM (>=32 B) key schedule & transcript binding."""
    return (
        dh_shared_nonzero
        and pqkem_ss_nonzero
        and transcript_hash_bound
        and info_domain_valid
        and dh_bytes >= MIN_PQXDH_DH_BYTES
        and kem_bytes >= MIN_PQKEM_SS_BYTES
    )


def rc02_check_counter_order(e1: int, n1: int, e2: int, n2: int) -> bool:
    """RC02: Strict monotonic `(epoch, n)` chain ordering with u32 cap."""
    if e1 < 0 or n1 < 0 or e2 < 0 or n2 < 0:
        return False
    if not (n1 < MAX_CHAIN_MSG and n2 <= MAX_CHAIN_MSG):
        return False
    return (e1 < e2) or (e1 == e2 and n1 < n2)


def rc03_check_skipped_keys(
    nr: int, msg_n: int, stored: int, already_consumed: bool
) -> bool:
    """RC03: Bounded single-use skipped-message-key table."""
    if nr < 0 or msg_n < 0 or stored < 0:
        return False
    if msg_n < nr:
        return False
    delta = msg_n - nr
    return (
        delta <= MAX_SKIP
        and stored + delta <= MAX_STORED_SKIPPED
        and not already_consumed
    )


def rc04_check_forward_erasure(
    target_step: int,
    comp_step: int,
    old_ck_erased: bool,
    old_mk_erased: bool,
    no_stack_spill: bool,
) -> bool:
    """RC04: Forward secrecy & machine-code zeroization before compromise."""
    if target_step < 0 or comp_step < 0:
        return False
    return (
        target_step < comp_step
        and old_ck_erased
        and old_mk_erased
        and no_stack_spill
    )


def rc05_check_pcs_healing(
    comp_epoch: int,
    heal_epoch: int,
    eval_epoch: int,
    dh_ephemeral_fresh: bool,
    dh_non_degenerate: bool,
    rk_rekeyed: bool,
) -> bool:
    """RC05: Post-Compromise Security (PCS) healing past compromise epoch."""
    if comp_epoch < 0 or heal_epoch < 0 or eval_epoch < 0:
        return False
    return (
        comp_epoch < heal_epoch
        and heal_epoch <= eval_epoch
        and dh_ephemeral_fresh
        and dh_non_degenerate
        and rk_rekeyed
    )


def rc06_check_ad_binding(
    ik_a_match: bool,
    ik_b_match: bool,
    hdr_dh_match: bool,
    hdr_pn_match: bool,
    hdr_n_match: bool,
    tag_valid: bool,
    ct_len: int,
) -> bool:
    """RC06: Associated Data (`AD = IK_A || IK_B || header`) & tag length >= 16."""
    return (
        ik_a_match
        and ik_b_match
        and hdr_dh_match
        and hdr_pn_match
        and hdr_n_match
        and tag_valid
        and ct_len >= MIN_AEAD_TAG_BYTES
    )


def rc07_check_ct_and_dh(
    ct_tag_cmp: bool,
    secret_branch_count: int,
    dh_is_all_zero: bool,
    dh_small_order: bool,
    tag_bytes: int = 16,
) -> bool:
    """RC07: Branchless constant-time tag verify (>=16 B) & RFC 7748 non-degenerate DH."""
    return (
        ct_tag_cmp
        and secret_branch_count == 0
        and not dh_is_all_zero
        and not dh_small_order
        and tag_bytes >= MIN_AEAD_TAG_BYTES
    )


def rc08_check_rollback_and_prev_chain(
    cur_gen: int, hdr_gen: int, prev_nr: int, prev_chain_len: int, stored: int
) -> bool:
    """RC08: Cross-epoch DH-ratchet rollback resistance & bounded `prev_chain_len`."""
    if cur_gen < 0 or hdr_gen < 0 or prev_nr < 0 or prev_chain_len < 0 or stored < 0:
        return False
    if prev_chain_len < prev_nr:
        return False
    delta = prev_chain_len - prev_nr
    return (
        hdr_gen == cur_gen + 1
        and delta <= MAX_SKIP
        and stored + delta <= MAX_STORED_SKIPPED
    )


def eval_vector(vector: dict[str, Any]) -> bool:
    """Evaluate a single GoldenVector JSON record from `artifacts/golden_vectors.json`."""
    params = vector["params"]
    inv = str(params["invariant"])
    if inv == "RC01":
        return rc01_check_pqxdh(
            bool(params["dh_shared_nonzero"]),
            bool(params["pqkem_ss_nonzero"]),
            bool(params["transcript_hash_bound"]),
            bool(params["info_domain_valid"]),
            int(params["dh_bytes"]),
            int(params["kem_bytes"]),
        )
    if inv == "RC02":
        return rc02_check_counter_order(
            int(params["e1"]),
            int(params["n1"]),
            int(params["e2"]),
            int(params["n2"]),
        )
    if inv == "RC03":
        return rc03_check_skipped_keys(
            int(params["nr"]),
            int(params["msg_n"]),
            int(params["stored"]),
            bool(params["already_consumed"]),
        )
    if inv == "RC04":
        return rc04_check_forward_erasure(
            int(params["target_step"]),
            int(params["comp_step"]),
            bool(params["old_ck_erased"]),
            bool(params["old_mk_erased"]),
            bool(params["no_stack_spill"]),
        )
    if inv == "RC05":
        return rc05_check_pcs_healing(
            int(params["comp_epoch"]),
            int(params["heal_epoch"]),
            int(params["eval_epoch"]),
            bool(params["dh_ephemeral_fresh"]),
            bool(params["dh_non_degenerate"]),
            bool(params["rk_rekeyed"]),
        )
    if inv == "RC06":
        return rc06_check_ad_binding(
            bool(params["ik_a_match"]),
            bool(params["ik_b_match"]),
            bool(params["hdr_dh_match"]),
            bool(params["hdr_pn_match"]),
            bool(params["hdr_n_match"]),
            bool(params["tag_valid"]),
            int(params["ct_len"]),
        )
    if inv == "RC07":
        return rc07_check_ct_and_dh(
            bool(params["ct_tag_cmp"]),
            int(params["secret_branch_count"]),
            bool(params["dh_is_all_zero"]),
            bool(params["dh_small_order"]),
            int(params["tag_bytes"]),
        )
    if inv == "RC08":
        return rc08_check_rollback_and_prev_chain(
            int(params["cur_gen"]),
            int(params["hdr_gen"]),
            int(params["prev_nr"]),
            int(params["prev_chain_len"]),
            int(params["stored"]),
        )
    raise ValueError(f"Unknown invariant: {inv}")


def vector_to_c11_tsv_line(vector: dict[str, Any]) -> str:
    """Encode a golden vector as a fixed-width integer TSV line for `ratchet_ct_kernel`."""
    p = vector["params"]
    inv = str(p["invariant"])

    def bi(key: str) -> int:
        return 1 if bool(p[key]) else 0

    if inv == "RC01":
        fields = [
            "RC01",
            bi("dh_shared_nonzero"),
            bi("pqkem_ss_nonzero"),
            bi("transcript_hash_bound"),
            bi("info_domain_valid"),
            int(p["dh_bytes"]),
            int(p["kem_bytes"]),
            0,
        ]
    elif inv == "RC02":
        fields = ["RC02", int(p["e1"]), int(p["n1"]), int(p["e2"]), int(p["n2"]), 0, 0, 0]
    elif inv == "RC03":
        fields = [
            "RC03",
            int(p["nr"]),
            int(p["msg_n"]),
            int(p["stored"]),
            bi("already_consumed"),
            0,
            0,
            0,
        ]
    elif inv == "RC04":
        fields = [
            "RC04",
            int(p["target_step"]),
            int(p["comp_step"]),
            bi("old_ck_erased"),
            bi("old_mk_erased"),
            bi("no_stack_spill"),
            0,
            0,
        ]
    elif inv == "RC05":
        fields = [
            "RC05",
            int(p["comp_epoch"]),
            int(p["heal_epoch"]),
            int(p["eval_epoch"]),
            bi("dh_ephemeral_fresh"),
            bi("dh_non_degenerate"),
            bi("rk_rekeyed"),
            0,
        ]
    elif inv == "RC06":
        fields = [
            "RC06",
            bi("ik_a_match"),
            bi("ik_b_match"),
            bi("hdr_dh_match"),
            bi("hdr_pn_match"),
            bi("hdr_n_match"),
            bi("tag_valid"),
            int(p["ct_len"]),
        ]
    elif inv == "RC07":
        fields = [
            "RC07",
            bi("ct_tag_cmp"),
            int(p["secret_branch_count"]),
            bi("dh_is_all_zero"),
            bi("dh_small_order"),
            int(p["tag_bytes"]),
            0,
            0,
        ]
    elif inv == "RC08":
        fields = [
            "RC08",
            int(p["cur_gen"]),
            int(p["hdr_gen"]),
            int(p["prev_nr"]),
            int(p["prev_chain_len"]),
            int(p["stored"]),
            0,
            0,
        ]
    else:
        raise ValueError(f"Unknown invariant: {inv}")
    return "\t".join(str(x) for x in fields)
