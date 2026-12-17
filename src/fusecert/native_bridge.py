"""Zero-copy ctypes bridge to the compiled C++20/AVX-512 native DLL (fusecert_avx512).

Follows Windows native ABI performance invariants:
- Module-level cached handle `_DEFAULT_LIB` checked BEFORE any `Path.resolve()` call.
- Zero-copy `array.array` buffer pointer marshaling via `buffer_info()[0]` (no Python
  per-element tuple/list expansion into `ctypes` array constructors).
"""

from __future__ import annotations

import array
import ctypes
import os
import sys
from collections.abc import Sequence
from pathlib import Path
from typing import Any

from fusecert.ir import CertificateIntegrityError, PipelineSpec

_DEFAULT_LIB: ctypes.CDLL | None = None
_DEFAULT_LIB_PATH: Path | None = None
_LIB_CACHE: dict[str, ctypes.CDLL] = {}

_U8_P = ctypes.POINTER(ctypes.c_uint8)
_I8_P = ctypes.POINTER(ctypes.c_int8)
_U16_P = ctypes.POINTER(ctypes.c_uint16)
_I32_P = ctypes.POINTER(ctypes.c_int32)
_U32_P = ctypes.POINTER(ctypes.c_uint32)
_I64_P = ctypes.POINTER(ctypes.c_int64)
_U64_P = ctypes.POINTER(ctypes.c_uint64)


def _default_dll_filename() -> str:
    if sys.platform == "win32":
        return "fusecert_avx512.dll"
    if sys.platform == "darwin":
        return "libfusecert_avx512.dylib"
    return "libfusecert_avx512.so"


def _discover_dll_path(explicit: Path | str | None = None) -> Path:
    if explicit is not None:
        return Path(explicit)
    env_path = os.environ.get("FUSECERT_DLL_PATH")
    if env_path:
        return Path(env_path)
    repo_root = Path(__file__).resolve().parents[2]
    return repo_root / "artifacts" / "build" / _default_dll_filename()


def _configure_signatures(lib: ctypes.CDLL) -> None:
    lib.fc_has_avx512f.argtypes = []
    lib.fc_has_avx512f.restype = ctypes.c_int32

    lib.fc_version.argtypes = []
    lib.fc_version.restype = ctypes.c_char_p

    lib.fc_eval_traversal_fused_vs_seq.argtypes = [
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.c_int32,
        _U8_P,
        _U8_P,
        _U8_P,
        ctypes.c_size_t,
        ctypes.c_int32,
        _U8_P,
        _U8_P,
        _I32_P,
        _I32_P,
        _I64_P,
    ]
    lib.fc_eval_traversal_fused_vs_seq.restype = ctypes.c_int32

    lib.fc_eval_disjoint_golden.argtypes = [
        ctypes.c_uint8,
        ctypes.c_uint8,
        _U8_P,
        ctypes.c_size_t,
        ctypes.c_int32,
        _U8_P,
        _U8_P,
        _U8_P,
        _U8_P,
        _U8_P,
        _U8_P,
        _I64_P,
    ]
    lib.fc_eval_disjoint_golden.restype = ctypes.c_int32

    lib.fc_retractable_group_fold_avx512.argtypes = [
        _I32_P,
        _I8_P,
        ctypes.c_size_t,
        ctypes.c_int32,
        _I64_P,
        _I64_P,
        _I64_P,
    ]
    lib.fc_retractable_group_fold_avx512.restype = ctypes.c_int32

    lib.fc_pack_unpack_adt64_avx512.argtypes = [
        _U16_P,
        _U8_P,
        _U32_P,
        ctypes.c_size_t,
        ctypes.c_int32,
        _U64_P,
        _U16_P,
        _U8_P,
        _U32_P,
        _U64_P,
    ]
    lib.fc_pack_unpack_adt64_avx512.restype = ctypes.c_int32

    lib.fc_pack_unpack_adt64_generic.argtypes = [
        ctypes.c_int32,
        _U8_P,
        _U8_P,
        _U64_P,
        ctypes.c_size_t,
        ctypes.c_int32,
        _U64_P,
        _U64_P,
    ]
    lib.fc_pack_unpack_adt64_generic.restype = ctypes.c_int32

    lib.fc_eval_rw_batch_avx512.argtypes = [
        _U64_P,
        ctypes.c_size_t,
        ctypes.c_int32,
        ctypes.c_int32,
        ctypes.c_int32,
        _U64_P,
        _U64_P,
    ]
    lib.fc_eval_rw_batch_avx512.restype = ctypes.c_int32

    lib.fc_sha256_canonical.argtypes = [
        _U8_P,
        ctypes.c_size_t,
        _U8_P,
        ctypes.c_char_p,
    ]
    lib.fc_sha256_canonical.restype = ctypes.c_int32


def load_native_lib(dll_path: Path | str | None = None) -> ctypes.CDLL:
    """Return cached handle to fusecert_avx512 native library (no per-call Path.resolve)."""
    global _DEFAULT_LIB, _DEFAULT_LIB_PATH
    if dll_path is None and _DEFAULT_LIB is not None:
        return _DEFAULT_LIB

    target = _discover_dll_path(dll_path)
    key = str(target)
    if key in _LIB_CACHE:
        return _LIB_CACHE[key]

    if not target.is_file():
        raise CertificateIntegrityError(
            f"Native DLL not found at {target}. Build it with csrc/build_dll.ps1 or CMake."
        )

    lib = ctypes.CDLL(str(target))
    _configure_signatures(lib)
    _LIB_CACHE[key] = lib
    if dll_path is None:
        _DEFAULT_LIB = lib
        _DEFAULT_LIB_PATH = target
    return lib


def native_available(dll_path: Path | str | None = None) -> bool:
    try:
        load_native_lib(dll_path)
        return True
    except (CertificateIntegrityError, OSError):
        return False


def native_info(dll_path: Path | str | None = None) -> dict[str, Any]:
    lib = load_native_lib(dll_path)
    ver_bytes = lib.fc_version()
    return {
        "available": True,
        "abi_version": ver_bytes.decode("ascii") if ver_bytes else "unknown",
        "avx512f_supported": bool(lib.fc_has_avx512f()),
        "dll_name": _discover_dll_path(dll_path).name,
    }


def _ptr_or_null(arr: array.array[Any] | None, ptr_type: Any) -> Any:
    if arr is None or len(arr) == 0:
        return ctypes.cast(0, ptr_type)
    return ctypes.cast(arr.buffer_info()[0], ptr_type)


def _as_array(data: Sequence[int] | array.array[Any], typecode: str) -> array.array[Any]:
    if isinstance(data, array.array) and data.typecode == typecode:
        return data
    return array.array(typecode, data)


def native_sha256_hex(data: bytes | bytearray, dll_path: Path | str | None = None) -> str:
    """Compute FIPS 180-4 SHA-256 lowercase hex digest via native C++20 kernel."""
    lib = load_native_lib(dll_path)
    n = len(data)
    buf = (ctypes.c_uint8 * max(1, n)).from_buffer_copy(data) if n > 0 else (ctypes.c_uint8 * 1)(0)
    hex_out = ctypes.create_string_buffer(65)
    rc = lib.fc_sha256_canonical(
        ctypes.cast(buf, _U8_P) if n > 0 else ctypes.cast(0, _U8_P),
        ctypes.c_size_t(n),
        ctypes.cast(0, _U8_P),
        hex_out,
    )
    if rc != 0:
        raise CertificateIntegrityError(f"fc_sha256_canonical failed with rc={rc}")
    return hex_out.value.decode("ascii")


def native_eval_disjoint_golden(
    sa0: int,
    sb0: int,
    inputs: Sequence[int] | array.array[Any],
    mode: int = 0,
    dll_path: Path | str | None = None,
) -> dict[str, Any]:
    """Evaluate Lean golden disjoint 2-stage traversal in C++20 native kernel."""
    lib = load_native_lib(dll_path)
    in_arr = _as_array(inputs, "B")
    n = len(in_arr)
    seq_buf = array.array("B", [0]) * n if mode in (0, 1) and n > 0 else None
    fus_buf = array.array("B", [0]) * n if mode in (0, 2) and n > 0 else None
    seq_sa = ctypes.c_uint8(0)
    seq_sb = ctypes.c_uint8(0)
    fus_sa = ctypes.c_uint8(0)
    fus_sb = ctypes.c_uint8(0)
    first_mis = ctypes.c_int64(-1)
    rc = lib.fc_eval_disjoint_golden(
        ctypes.c_uint8(sa0),
        ctypes.c_uint8(sb0),
        _ptr_or_null(in_arr, _U8_P),
        ctypes.c_size_t(n),
        ctypes.c_int32(mode),
        _ptr_or_null(seq_buf, _U8_P),
        _ptr_or_null(fus_buf, _U8_P),
        ctypes.byref(seq_sa),
        ctypes.byref(seq_sb),
        ctypes.byref(fus_sa),
        ctypes.byref(fus_sb),
        ctypes.byref(first_mis),
    )
    if rc < 0:
        raise CertificateIntegrityError(f"fc_eval_disjoint_golden failed with rc={rc}")
    return {
        "parity": rc == 1,
        "seq_sa": int(seq_sa.value),
        "seq_sb": int(seq_sb.value),
        "fused_sa": int(fus_sa.value),
        "fused_sb": int(fus_sb.value),
        "seq_out": list(seq_buf) if seq_buf is not None else [],
        "fused_out": list(fus_buf) if fus_buf is not None else [],
        "first_mismatch_idx": int(first_mis.value),
    }


def native_eval_traversal_fused_vs_seq(
    pipeline: PipelineSpec,
    s0: int,
    inputs: Sequence[int] | array.array[Any],
    mode: int = 0,
    dll_path: Path | str | None = None,
) -> dict[str, Any]:
    """Evaluate arbitrary multi-stage finite-state traversal sequential vs. fused natively."""
    pipeline.validate()
    lib = load_native_lib(dll_path)
    r = len(pipeline.stages)
    m = pipeline.stages[0].num_states
    a = pipeline.stages[0].alpha_size

    ns_flat = array.array("B")
    os_flat = array.array("B")
    for st in pipeline.stages:
        for s in range(m):
            ns_flat.extend(st.next_state[s])
            os_flat.extend(st.out_sym[s])

    in_arr = _as_array(inputs, "B")
    n = len(in_arr)
    seq_buf = array.array("B", [0]) * n if mode in (0, 1) and n > 0 else None
    fus_buf = array.array("B", [0]) * n if mode in (0, 2) and n > 0 else None
    seq_st = ctypes.c_int32(0)
    fus_st = ctypes.c_int32(0)
    first_mis = ctypes.c_int64(-1)

    rc = lib.fc_eval_traversal_fused_vs_seq(
        ctypes.c_int32(r),
        ctypes.c_int32(m),
        ctypes.c_int32(a),
        ctypes.c_int32(s0),
        _ptr_or_null(ns_flat, _U8_P),
        _ptr_or_null(os_flat, _U8_P),
        _ptr_or_null(in_arr, _U8_P),
        ctypes.c_size_t(n),
        ctypes.c_int32(mode),
        _ptr_or_null(seq_buf, _U8_P),
        _ptr_or_null(fus_buf, _U8_P),
        ctypes.byref(seq_st),
        ctypes.byref(fus_st),
        ctypes.byref(first_mis),
    )
    if rc < 0:
        raise CertificateIntegrityError(f"fc_eval_traversal_fused_vs_seq failed with rc={rc}")
    return {
        "parity": rc == 1,
        "seq_state": int(seq_st.value),
        "fused_state": int(fus_st.value),
        "seq_out": list(seq_buf) if seq_buf is not None else [],
        "fused_out": list(fus_buf) if fus_buf is not None else [],
        "first_mismatch_idx": int(first_mis.value),
    }


def native_retractable_group_fold(
    vals: Sequence[int] | array.array[Any],
    ops: Sequence[int] | array.array[Any],
    force_scalar: bool = False,
    dll_path: Path | str | None = None,
) -> tuple[int, int, int]:
    """Run AVX-512F (or scalar reference) exact integer (sum, count, sum_sq) group fold."""
    lib = load_native_lib(dll_path)
    v_arr = _as_array(vals, "i")
    o_arr = _as_array(ops, "b")
    if len(v_arr) != len(o_arr):
        raise CertificateIntegrityError("vals and ops length mismatch")
    out_sum = ctypes.c_int64(0)
    out_cnt = ctypes.c_int64(0)
    out_sq = ctypes.c_int64(0)
    rc = lib.fc_retractable_group_fold_avx512(
        _ptr_or_null(v_arr, _I32_P),
        _ptr_or_null(o_arr, _I8_P),
        ctypes.c_size_t(len(v_arr)),
        ctypes.c_int32(1 if force_scalar else 0),
        ctypes.byref(out_sum),
        ctypes.byref(out_cnt),
        ctypes.byref(out_sq),
    )
    if rc != 0:
        raise CertificateIntegrityError(f"fc_retractable_group_fold_avx512 failed with rc={rc}")
    return int(out_sum.value), int(out_cnt.value), int(out_sq.value)


def native_pack_unpack_adt64(
    rel: Sequence[int] | array.array[Any],
    col: Sequence[int] | array.array[Any],
    cid: Sequence[int] | array.array[Any],
    force_scalar: bool = False,
    return_buffers: bool = True,
    dll_path: Path | str | None = None,
) -> dict[str, Any]:
    """Run 512-bit AVX-512F (or scalar) dred-egglog packRelColKey pack/unpack kernel."""
    lib = load_native_lib(dll_path)
    rel_arr = _as_array(rel, "H")
    col_arr = _as_array(col, "B")
    cid_arr = _as_array(cid, "I")
    n = len(rel_arr)
    if len(col_arr) != n or len(cid_arr) != n:
        raise CertificateIntegrityError("rel/col/cid array length mismatch")

    packed_arr = array.array("Q", [0]) * n if return_buffers and n > 0 else None
    u_rel_arr = array.array("H", [0]) * n if return_buffers and n > 0 else None
    u_col_arr = array.array("B", [0]) * n if return_buffers and n > 0 else None
    u_cid_arr = array.array("I", [0]) * n if return_buffers and n > 0 else None
    mismatches = ctypes.c_uint64(0)

    rc = lib.fc_pack_unpack_adt64_avx512(
        _ptr_or_null(rel_arr, _U16_P),
        _ptr_or_null(col_arr, _U8_P),
        _ptr_or_null(cid_arr, _U32_P),
        ctypes.c_size_t(n),
        ctypes.c_int32(1 if force_scalar else 0),
        _ptr_or_null(packed_arr, _U64_P),
        _ptr_or_null(u_rel_arr, _U16_P),
        _ptr_or_null(u_col_arr, _U8_P),
        _ptr_or_null(u_cid_arr, _U32_P),
        ctypes.byref(mismatches),
    )
    if rc < 0:
        raise CertificateIntegrityError(f"fc_pack_unpack_adt64_avx512 failed with rc={rc}")
    res: dict[str, Any] = {
        "bijection_ok": rc == 1,
        "mismatches": int(mismatches.value),
        "n": n,
    }
    if return_buffers:
        res["packed"] = list(packed_arr) if packed_arr is not None else []
        res["unpacked_rel"] = list(u_rel_arr) if u_rel_arr is not None else []
        res["unpacked_col"] = list(u_col_arr) if u_col_arr is not None else []
        res["unpacked_cid"] = list(u_cid_arr) if u_cid_arr is not None else []
    return res


def native_pack_unpack_adt64_generic(
    offsets: Sequence[int],
    widths: Sequence[int],
    field_columns: Sequence[Sequence[int]],
    force_scalar: bool = False,
    dll_path: Path | str | None = None,
) -> dict[str, Any]:
    """Run generic k-field (k <= 8) 64-bit ADT pack/unpack verifier in native C++20."""
    lib = load_native_lib(dll_path)
    k = len(offsets)
    if k == 0 or k != len(widths) or k != len(field_columns):
        raise CertificateIntegrityError("generic ADT field specification mismatch")
    n = len(field_columns[0])
    off_arr = _as_array(offsets, "B")
    wid_arr = _as_array(widths, "B")
    vals_soa = array.array("Q")
    for col in field_columns:
        if len(col) != n:
            raise CertificateIntegrityError("generic ADT column length mismatch")
        vals_soa.extend(col)
    packed_arr = array.array("Q", [0]) * n if n > 0 else None
    mismatches = ctypes.c_uint64(0)

    rc = lib.fc_pack_unpack_adt64_generic(
        ctypes.c_int32(k),
        _ptr_or_null(off_arr, _U8_P),
        _ptr_or_null(wid_arr, _U8_P),
        _ptr_or_null(vals_soa, _U64_P),
        ctypes.c_size_t(n),
        ctypes.c_int32(1 if force_scalar else 0),
        _ptr_or_null(packed_arr, _U64_P),
        ctypes.byref(mismatches),
    )
    if rc < 0:
        raise CertificateIntegrityError(f"fc_pack_unpack_adt64_generic failed with rc={rc}")
    return {
        "bijection_ok": rc == 1,
        "mismatches": int(mismatches.value),
        "packed": list(packed_arr) if packed_arr is not None else [],
    }


def native_eval_rw_batch(
    init_states: Sequence[int] | array.array[Any],
    m_vars: int,
    bug4_fault_mode: bool = False,
    force_scalar: bool = False,
    dll_path: Path | str | None = None,
) -> dict[str, Any]:
    """Run AVX-512F (or scalar) batch RW-law checker over packed 64-bit states."""
    lib = load_native_lib(dll_path)
    st_arr = _as_array(init_states, "Q")
    total_checks = ctypes.c_uint64(0)
    violations = ctypes.c_uint64(0)
    rc = lib.fc_eval_rw_batch_avx512(
        _ptr_or_null(st_arr, _U64_P),
        ctypes.c_size_t(len(st_arr)),
        ctypes.c_int32(m_vars),
        ctypes.c_int32(1 if bug4_fault_mode else 0),
        ctypes.c_int32(1 if force_scalar else 0),
        ctypes.byref(total_checks),
        ctypes.byref(violations),
    )
    if rc < 0:
        raise CertificateIntegrityError(f"fc_eval_rw_batch_avx512 failed with rc={rc}")
    return {
        "passed": rc == 1,
        "total_checks": int(total_checks.value),
        "violations": int(violations.value),
        "n": len(st_arr),
        "m_vars": m_vars,
    }
