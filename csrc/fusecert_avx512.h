#ifndef FUSECERT_AVX512_H
#define FUSECERT_AVX512_H

#include <stddef.h>
#include <stdint.h>

#if defined(_MSC_VER)
#pragma float_control(precise, on, push)
#pragma fp_contract(off)
#elif defined(__clang__)
#pragma float_control(precise, on, push)
#pragma STDC FP_CONTRACT OFF
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif

#if defined(_WIN32)
#if defined(FUSECERT_BUILDING_DLL)
#define FC_API __declspec(dllexport)
#else
#define FC_API __declspec(dllimport)
#endif
#else
#define FC_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

/** Returns 1 if host CPU + OS support AVX-512F (cached via CPUID/XGETBV), else 0. */
FC_API int32_t fc_has_avx512f(void);

/** Returns library ABI version string ("1.0.0"). */
FC_API const char* fc_version(void);

/**
 * Evaluate multi-stage stateful traversal sequential vs. fused single-pass.
 *
 * next_state[r * m * alpha + s * alpha + x] -> next state in [0, m)
 * out_sym[r * m * alpha + s * alpha + x]    -> output symbol in [0, alpha)
 * mode: 0 = run both & compare, 1 = sequential only, 2 = fused only.
 *
 * Always populates out_seq_state, out_fused_state, out_first_mismatch_idx (-1 if none),
 * and returns 1 if parity holds (or single mode succeeded), 0 if mismatch detected,
 * or -1 on invalid arguments.
 */
FC_API int32_t fc_eval_traversal_fused_vs_seq(
    int32_t num_stages,
    int32_t num_states,
    int32_t alpha_size,
    int32_t init_state,
    const uint8_t* next_state_tables,
    const uint8_t* out_sym_tables,
    const uint8_t* inputs,
    size_t n_inputs,
    int32_t mode,
    uint8_t* out_seq_buf,
    uint8_t* out_fused_buf,
    int32_t* out_seq_state,
    int32_t* out_fused_state,
    int64_t* out_first_mismatch_idx
);

/**
 * Evaluate the Lean golden disjoint 2-stage traversal:
 *   Stage A: sa' = (sa + x) & 15, y = (x + sa) & 15
 *   Stage B: sb' = (sb ^ y) & 15, z = (y + sb) & 15
 * mode: 0 = both + compare, 1 = sequential, 2 = fused.
 * Returns 1 on match/success, 0 on mismatch, -1 on error.
 */
FC_API int32_t fc_eval_disjoint_golden(
    uint8_t sa0,
    uint8_t sb0,
    const uint8_t* inputs,
    size_t n_inputs,
    int32_t mode,
    uint8_t* out_seq_buf,
    uint8_t* out_fused_buf,
    uint8_t* out_seq_sa,
    uint8_t* out_seq_sb,
    uint8_t* out_fused_sa,
    uint8_t* out_fused_sb,
    int64_t* out_first_mismatch_idx
);

/**
 * Vectorized AVX-512F exact integer retractable group fold (sum, count, sum_sq).
 *
 * ops[i] must be +1 (add) or -1 (retract).
 * force_scalar != 0 executes the non-vectorized scalar reference path.
 * Returns 0 on success, -1 on invalid argument (e.g., invalid op code).
 */
FC_API int32_t fc_retractable_group_fold_avx512(
    const int32_t* vals,
    const int8_t* ops,
    size_t n,
    int32_t force_scalar,
    int64_t* out_sum,
    int64_t* out_count,
    int64_t* out_sum_sq
);

/**
 * 512-bit AVX-512F bit-packed ADT64 key packer & unpacker for dred-egglog packRelColKey:
 *   packed = (uint64(rel) << 40) | (uint64(col) << 32) | uint64(cid)
 *
 * Writes packed[i], u_rel[i], u_col[i], u_cid[i] (null outputs skipped),
 * writes total round-trip mismatch count to out_mismatches, and returns 1 if 0 mismatches else 0.
 */
FC_API int32_t fc_pack_unpack_adt64_avx512(
    const uint16_t* rel,
    const uint8_t* col,
    const uint32_t* cid,
    size_t n,
    int32_t force_scalar,
    uint64_t* out_packed,
    uint16_t* out_rel,
    uint8_t* out_col,
    uint32_t* out_cid,
    uint64_t* out_mismatches
);

/**
 * General arbitrary disjoint k-field (k <= 8) 64-bit ADT pack/unpack verifier.
 * vals_soa[f * n + i] is the i-th element's value for field f.
 * Returns 1 if 0 round-trip mismatches, 0 if mismatches found, -1 on invalid args.
 */
FC_API int32_t fc_pack_unpack_adt64_generic(
    int32_t num_fields,
    const uint8_t* offsets,
    const uint8_t* widths,
    const uint64_t* vals_soa,
    size_t n,
    int32_t force_scalar,
    uint64_t* out_packed,
    uint64_t* out_mismatches
);

/**
 * Vectorized AVX-512F batch Read-After-Write / Non-Interference / Visible-Idempotence /
 * Distinct-Write-Commutativity checker over packed 64-bit state vectors.
 *
 * m_vars: number of visible binary variables (2 <= m_vars <= 32) in low m_vars bits;
 *         upper bits represent hidden state perturbed by a deterministic bijection on writes.
 * bug4_fault_mode: 0 = sound record quotient; 1 = inject BUG4 (read0 = b0 ^ (b0 & b1)).
 * Returns 1 if 0 law violations across all n states, 0 if violations > 0, -1 on invalid args.
 */
FC_API int32_t fc_eval_rw_batch_avx512(
    const uint64_t* init_states,
    size_t n,
    int32_t m_vars,
    int32_t bug4_fault_mode,
    int32_t force_scalar,
    uint64_t* out_total_checks,
    uint64_t* out_violations
);

/**
 * Deterministic FIPS 180-4 SHA-256 digest (matches Lean EmitGoldenVectors & Python hashlib).
 * out_digest (optional, 32 bytes) and out_hex (optional, >= 65 bytes null-terminated lowercase).
 * Returns 0 on success, -1 on invalid args.
 */
FC_API int32_t fc_sha256_canonical(
    const uint8_t* data,
    size_t len,
    uint8_t* out_digest,
    char* out_hex
);

#ifdef __cplusplus
}
#endif

#if defined(_MSC_VER)
#pragma float_control(pop)
#elif defined(__clang__)
#pragma float_control(pop)
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif

#endif /* FUSECERT_AVX512_H */
