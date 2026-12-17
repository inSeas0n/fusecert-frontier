#define FUSECERT_BUILDING_DLL
#include "fusecert_avx512.h"

#include <cstring>
#include <vector>

#if defined(_MSC_VER)
#include <immintrin.h>
#include <intrin.h>
#pragma float_control(precise, on, push)
#pragma fp_contract(off)
#else
#if defined(__x86_64__) || defined(_M_X64)
#include <cpuid.h>
#include <immintrin.h>
#endif
#if defined(__clang__)
#pragma float_control(precise, on, push)
#pragma STDC FP_CONTRACT OFF
#elif defined(__GNUC__)
#pragma GCC push_options
#pragma GCC optimize("fp-contract=off")
#endif
#endif

namespace {

bool detect_avx512f_once() noexcept {
#if defined(_MSC_VER) && (defined(_M_X64) || defined(_M_IX86))
    int regs[4] = {0, 0, 0, 0};
    __cpuid(regs, 0);
    if (regs[0] < 7) {
        return false;
    }
    __cpuid(regs, 1);
    const bool osxsave = (regs[2] & (1 << 27)) != 0;
    if (!osxsave) {
        return false;
    }
    const unsigned long long xcr0 = _xgetbv(0);
    // Require XMM(1), YMM(2), opmask(5), ZMM_Hi256(6), Hi16_ZMM(7) -> 0xE6
    if ((xcr0 & 0xE6ULL) != 0xE6ULL) {
        return false;
    }
    __cpuidex(regs, 7, 0);
    return (regs[1] & (1 << 16)) != 0;
#elif (defined(__GNUC__) || defined(__clang__)) && (defined(__x86_64__) || defined(__i386__))
    return __builtin_cpu_supports("avx512f") != 0;
#else
    return false;
#endif
}

static const bool kHasAvx512F = detect_avx512f_once();

[[maybe_unused]] inline bool use_avx512f(int32_t force_scalar) noexcept {
#if defined(__AVX512F__)
    return (force_scalar == 0) && kHasAvx512F;
#else
    (void)force_scalar;
    return false;
#endif
}

inline uint32_t rotr32(uint32_t x, uint32_t n) noexcept {
    return (x >> n) | (x << (32U - n));
}

constexpr uint32_t kSha256K[64] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U,
    0xab1c5ed5U, 0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU,
    0x9bdc06a7U, 0xc19bf174U, 0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU,
    0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU, 0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U,
    0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U, 0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU,
    0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U, 0xa2bfe8a1U, 0xa81a664bU,
    0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U, 0x19a4c116U,
    0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
    0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U,
    0xc67178f2U
};

void sha256_compress(uint32_t state[8], const uint8_t block[64]) noexcept {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = (static_cast<uint32_t>(block[i * 4 + 0]) << 24) |
               (static_cast<uint32_t>(block[i * 4 + 1]) << 16) |
               (static_cast<uint32_t>(block[i * 4 + 2]) << 8) |
               static_cast<uint32_t>(block[i * 4 + 3]);
    }
    for (int i = 16; i < 64; ++i) {
        const uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        const uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = state[0];
    uint32_t b = state[1];
    uint32_t c = state[2];
    uint32_t d = state[3];
    uint32_t e = state[4];
    uint32_t f = state[5];
    uint32_t g = state[6];
    uint32_t h = state[7];
    for (int i = 0; i < 64; ++i) {
        const uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        const uint32_t ch = (e & f) ^ ((~e) & g);
        const uint32_t t1 = h + s1 + ch + kSha256K[i] + w[i];
        const uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        const uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        const uint32_t t2 = s0 + maj;
        h = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }
    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
    state[4] += e;
    state[5] += f;
    state[6] += g;
    state[7] += h;
}

inline uint64_t rw_write_scalar(uint64_t s, uint32_t idx, uint64_t bit, uint64_t vis_mask) noexcept {
    const uint64_t vis = (s & vis_mask & ~(1ULL << idx)) | (bit << idx);
    // Deterministic hidden-state evolution in high bits (non-tautological quotient)
    const uint64_t hid = s >> 32;
    const uint64_t next_hid = ((hid ^ (static_cast<uint64_t>(idx) * 0x9E3779B1ULL + bit + 1ULL)) *
                               0x27D4EB2DULL) &
                              0xFFFFFFFFULL;
    return vis | (next_hid << 32);
}

inline uint64_t rw_read_scalar(uint64_t s, uint32_t idx, int32_t bug4_fault_mode) noexcept {
    if (bug4_fault_mode != 0 && idx == 0U) {
        const uint64_t b0 = s & 1ULL;
        const uint64_t b1 = (s >> 1) & 1ULL;
        return b0 ^ (b0 & b1);
    }
    return (s >> idx) & 1ULL;
}

}  // namespace

extern "C" {

FC_API int32_t fc_has_avx512f(void) {
    return kHasAvx512F ? 1 : 0;
}

FC_API const char* fc_version(void) {
    return "1.0.0";
}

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
) {
    if (num_stages <= 0 || num_states <= 0 || alpha_size <= 0 || init_state < 0 ||
        init_state >= num_states || !next_state_tables || !out_sym_tables ||
        (n_inputs > 0 && !inputs) || mode < 0 || mode > 2) {
        return -1;
    }

    const size_t stage_stride = static_cast<size_t>(num_states) * static_cast<size_t>(alpha_size);

    std::vector<uint8_t> seq_a;
    std::vector<uint8_t> seq_b;
    int32_t seq_state = init_state;
    int32_t fus_state = init_state;

    if (mode == 0 || mode == 1) {
        seq_a.assign(inputs, inputs + n_inputs);
        seq_b.resize(n_inputs);
        uint8_t* cur_in = seq_a.data();
        uint8_t* cur_out = seq_b.data();
        int32_t st = init_state;
        for (int32_t r = 0; r < num_stages; ++r) {
            const uint8_t* ns_tbl = next_state_tables + static_cast<size_t>(r) * stage_stride;
            const uint8_t* os_tbl = out_sym_tables + static_cast<size_t>(r) * stage_stride;
            for (size_t i = 0; i < n_inputs; ++i) {
                const uint8_t sym = cur_in[i];
                if (static_cast<int32_t>(sym) >= alpha_size) {
                    return -1;
                }
                const size_t idx =
                    static_cast<size_t>(st) * static_cast<size_t>(alpha_size) + sym;
                st = static_cast<int32_t>(ns_tbl[idx]);
                cur_out[i] = os_tbl[idx];
            }
            std::swap(cur_in, cur_out);
        }
        seq_state = st;
        if (out_seq_buf && n_inputs > 0) {
            std::memcpy(out_seq_buf, cur_in, n_inputs);
        }
        // Keep final sequential output in seq_a for comparison if mode == 0
        if (mode == 0 && cur_in != seq_a.data()) {
            seq_a.swap(seq_b);
        }
    }

    std::vector<uint8_t> fus_local;
    if (mode == 0 || mode == 2) {
        uint8_t* fus_dst = out_fused_buf;
        if (!fus_dst && mode == 0 && n_inputs > 0) {
            fus_local.resize(n_inputs);
            fus_dst = fus_local.data();
        }
        // Precompute fused single-stage Kleisli transition table for O(1) per-element pass
        std::vector<uint8_t> fused_ns(stage_stride);
        std::vector<uint8_t> fused_os(stage_stride);
        for (int32_t s = 0; s < num_states; ++s) {
            for (int32_t x = 0; x < alpha_size; ++x) {
                int32_t st = s;
                uint8_t sym = static_cast<uint8_t>(x);
                for (int32_t r = 0; r < num_stages; ++r) {
                    const size_t off = static_cast<size_t>(r) * stage_stride +
                                       static_cast<size_t>(st) * static_cast<size_t>(alpha_size) +
                                       sym;
                    st = static_cast<int32_t>(next_state_tables[off]);
                    sym = out_sym_tables[off];
                }
                const size_t flat =
                    static_cast<size_t>(s) * static_cast<size_t>(alpha_size) +
                    static_cast<size_t>(x);
                fused_ns[flat] = static_cast<uint8_t>(st);
                fused_os[flat] = sym;
            }
        }
        int32_t st = init_state;
        for (size_t i = 0; i < n_inputs; ++i) {
            const uint8_t sym = inputs[i];
            if (static_cast<int32_t>(sym) >= alpha_size) {
                return -1;
            }
            const size_t flat =
                static_cast<size_t>(st) * static_cast<size_t>(alpha_size) + sym;
            st = static_cast<int32_t>(fused_ns[flat]);
            if (fus_dst) {
                fus_dst[i] = fused_os[flat];
            }
        }
        fus_state = st;
        if (mode == 0) {
            int64_t mismatch = -1;
            for (size_t i = 0; i < n_inputs; ++i) {
                if (seq_a[i] != fus_dst[i]) {
                    mismatch = static_cast<int64_t>(i);
                    break;
                }
            }
            if (out_seq_state) {
                *out_seq_state = seq_state;
            }
            if (out_fused_state) {
                *out_fused_state = fus_state;
            }
            if (out_first_mismatch_idx) {
                *out_first_mismatch_idx = mismatch;
            }
            return (mismatch == -1 && seq_state == fus_state) ? 1 : 0;
        }
    }

    if (out_seq_state) {
        *out_seq_state = seq_state;
    }
    if (out_fused_state) {
        *out_fused_state = fus_state;
    }
    if (out_first_mismatch_idx) {
        *out_first_mismatch_idx = -1;
    }
    return 1;
}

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
) {
    if ((n_inputs > 0 && !inputs) || mode < 0 || mode > 2) {
        return -1;
    }

    uint8_t seq_sa = sa0 & 15U;
    uint8_t seq_sb = sb0 & 15U;
    uint8_t fus_sa = sa0 & 15U;
    uint8_t fus_sb = sb0 & 15U;

    std::vector<uint8_t> mid_buf;
    std::vector<uint8_t> seq_local;
    std::vector<uint8_t> fus_local;

    if (mode == 0 || mode == 1) {
        mid_buf.resize(n_inputs);
        uint8_t* seq_dst = out_seq_buf;
        if (!seq_dst && mode == 0 && n_inputs > 0) {
            seq_local.resize(n_inputs);
            seq_dst = seq_local.data();
        }
        uint8_t sa = sa0;
        for (size_t i = 0; i < n_inputs; ++i) {
            const uint8_t x = inputs[i];
            const uint8_t y = static_cast<uint8_t>((x + sa) & 15U);
            sa = static_cast<uint8_t>((sa + x) & 15U);
            mid_buf[i] = y;
        }
        uint8_t sb = sb0;
        for (size_t i = 0; i < n_inputs; ++i) {
            const uint8_t y = mid_buf[i];
            const uint8_t z = static_cast<uint8_t>((y + sb) & 15U);
            sb = static_cast<uint8_t>((sb ^ y) & 15U);
            if (seq_dst) {
                seq_dst[i] = z;
            }
        }
        seq_sa = sa;
        seq_sb = sb;
    }

    if (mode == 0 || mode == 2) {
        uint8_t* fus_dst = out_fused_buf;
        if (!fus_dst && mode == 0 && n_inputs > 0) {
            fus_local.resize(n_inputs);
            fus_dst = fus_local.data();
        }
        uint8_t sa = sa0;
        uint8_t sb = sb0;
        for (size_t i = 0; i < n_inputs; ++i) {
            const uint8_t x = inputs[i];
            const uint8_t y = static_cast<uint8_t>((x + sa) & 15U);
            sa = static_cast<uint8_t>((sa + x) & 15U);
            const uint8_t z = static_cast<uint8_t>((y + sb) & 15U);
            sb = static_cast<uint8_t>((sb ^ y) & 15U);
            if (fus_dst) {
                fus_dst[i] = z;
            }
        }
        fus_sa = sa;
        fus_sb = sb;
    }

    int64_t mismatch = -1;
    if (mode == 0) {
        const uint8_t* s_ptr = out_seq_buf ? out_seq_buf : seq_local.data();
        const uint8_t* f_ptr = out_fused_buf ? out_fused_buf : fus_local.data();
        for (size_t i = 0; i < n_inputs; ++i) {
            if (s_ptr[i] != f_ptr[i]) {
                mismatch = static_cast<int64_t>(i);
                break;
            }
        }
    }

    if (out_seq_sa) *out_seq_sa = seq_sa;
    if (out_seq_sb) *out_seq_sb = seq_sb;
    if (out_fused_sa) *out_fused_sa = fus_sa;
    if (out_fused_sb) *out_fused_sb = fus_sb;
    if (out_first_mismatch_idx) *out_first_mismatch_idx = mismatch;

    if (mode == 0) {
        return (mismatch == -1 && seq_sa == fus_sa && seq_sb == fus_sb) ? 1 : 0;
    }
    return 1;
}

FC_API int32_t fc_retractable_group_fold_avx512(
    const int32_t* vals,
    const int8_t* ops,
    size_t n,
    int32_t force_scalar,
    int64_t* out_sum,
    int64_t* out_count,
    int64_t* out_sum_sq
) {
    if ((n > 0 && (!vals || !ops)) || !out_sum || !out_count || !out_sum_sq) {
        return -1;
    }

    int64_t total_sum = 0;
    int64_t total_count = 0;
    int64_t total_sum_sq = 0;

    size_t i = 0;
#if defined(__AVX512F__)
    if (use_avx512f(force_scalar) && n >= 8) {
        __m512i v_sum = _mm512_setzero_si512();
        __m512i v_cnt = _mm512_setzero_si512();
        __m512i v_sq = _mm512_setzero_si512();
        const __m512i v_one = _mm512_set1_epi64(1);
        const __m512i v_neg1 = _mm512_set1_epi64(-1);

        for (; i + 8 <= n; i += 8) {
            const __m128i v_op8 = _mm_loadl_epi64(reinterpret_cast<const __m128i*>(ops + i));
            const __m512i v_op = _mm512_cvtepi8_epi64(v_op8);
            const __mmask8 pos_mask = _mm512_cmpeq_epi64_mask(v_op, v_one);
            const __mmask8 neg_mask = _mm512_cmpeq_epi64_mask(v_op, v_neg1);
            if (static_cast<uint32_t>(pos_mask | neg_mask) != 0xFFU) {
                return -1;
            }

            const __m256i v_x32 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(vals + i));
            const __m512i v_x64 = _mm512_cvtepi32_epi64(v_x32);
            // Pure AVX-512F exact squared magnitude: VPABSQ + VPMULUDQ (0 AVX-512DQ)
            const __m512i v_abs = _mm512_abs_epi64(v_x64);
            const __m512i v_xsq = _mm512_mul_epu32(v_abs, v_abs);

            // Signed add/retract using masks
            v_sum = _mm512_mask_add_epi64(v_sum, pos_mask, v_sum, v_x64);
            v_sum = _mm512_mask_sub_epi64(v_sum, neg_mask, v_sum, v_x64);
            v_cnt = _mm512_mask_add_epi64(v_cnt, pos_mask, v_cnt, v_one);
            v_cnt = _mm512_mask_sub_epi64(v_cnt, neg_mask, v_cnt, v_one);
            v_sq = _mm512_mask_add_epi64(v_sq, pos_mask, v_sq, v_xsq);
            v_sq = _mm512_mask_sub_epi64(v_sq, neg_mask, v_sq, v_xsq);
        }
        alignas(64) int64_t lane_sum[8];
        alignas(64) int64_t lane_cnt[8];
        alignas(64) int64_t lane_sq[8];
        _mm512_store_si512(lane_sum, v_sum);
        _mm512_store_si512(lane_cnt, v_cnt);
        _mm512_store_si512(lane_sq, v_sq);
        for (int k = 0; k < 8; ++k) {
            total_sum += lane_sum[k];
            total_count += lane_cnt[k];
            total_sum_sq += lane_sq[k];
        }
    }
#else
    (void)force_scalar;
#endif

    // Honest non-vectorized scalar reference / tail
#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (; i < n; ++i) {
        const int8_t op = ops[i];
        if (op != 1 && op != -1) {
            return -1;
        }
        const int64_t x = static_cast<int64_t>(vals[i]);
        const int64_t sq = x * x;
        if (op == 1) {
            total_sum += x;
            total_count += 1;
            total_sum_sq += sq;
        } else {
            total_sum -= x;
            total_count -= 1;
            total_sum_sq -= sq;
        }
    }

    *out_sum = total_sum;
    *out_count = total_count;
    *out_sum_sq = total_sum_sq;
    return 0;
}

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
) {
    if (n > 0 && (!rel || !col || !cid)) {
        return -1;
    }

    uint64_t mismatches = 0;
    size_t i = 0;

#if defined(__AVX512F__)
    if (use_avx512f(force_scalar) && n >= 8) {
        const __m512i mask16 = _mm512_set1_epi64(0xFFFFULL);
        const __m512i mask8 = _mm512_set1_epi64(0xFFULL);
        const __m512i mask32 = _mm512_set1_epi64(0xFFFFFFFFULL);

        for (; i + 8 <= n; i += 8) {
            // Load 8 u16 rel -> 8 u64, 8 u8 col -> 8 u64, 8 u32 cid -> 8 u64 (pure AVX-512F)
            const __m128i r16 = _mm_loadu_si128(reinterpret_cast<const __m128i*>(rel + i));
            const __m512i v_rel = _mm512_cvtepu16_epi64(r16);

            const __m128i c8 = _mm_loadl_epi64(reinterpret_cast<const __m128i*>(col + i));
            const __m512i v_col = _mm512_cvtepu8_epi64(c8);

            const __m256i d32 = _mm256_loadu_si256(reinterpret_cast<const __m256i*>(cid + i));
            const __m512i v_cid = _mm512_cvtepu32_epi64(d32);

            const __m512i packed = _mm512_or_si512(
                _mm512_or_si512(_mm512_slli_epi64(v_rel, 40), _mm512_slli_epi64(v_col, 32)),
                v_cid
            );

            if (out_packed) {
                _mm512_storeu_si512(out_packed + i, packed);
            }

            const __m512i u_rel = _mm512_and_si512(_mm512_srli_epi64(packed, 40), mask16);
            const __m512i u_col = _mm512_and_si512(_mm512_srli_epi64(packed, 32), mask8);
            const __m512i u_cid = _mm512_and_si512(packed, mask32);

            const __mmask8 bad_r = _mm512_cmpneq_epi64_mask(u_rel, v_rel);
            const __mmask8 bad_c = _mm512_cmpneq_epi64_mask(u_col, v_col);
            const __mmask8 bad_d = _mm512_cmpneq_epi64_mask(u_cid, v_cid);
            const uint32_t bad_any = static_cast<uint32_t>(bad_r | bad_c | bad_d);
            if (bad_any != 0U) {
                uint32_t m = bad_any;
                while (m != 0U) {
                    mismatches += (m & 1U);
                    m >>= 1;
                }
            }

            if (out_rel) {
                const __m128i ur16 = _mm512_cvtepi64_epi16(u_rel);
                _mm_storeu_si128(reinterpret_cast<__m128i*>(out_rel + i), ur16);
            }
            if (out_col) {
                const __m128i uc8 = _mm512_cvtepi64_epi8(u_col);
                _mm_storel_epi64(reinterpret_cast<__m128i*>(out_col + i), uc8);
            }
            if (out_cid) {
                const __m256i ud32 = _mm512_cvtepi64_epi32(u_cid);
                _mm256_storeu_si256(reinterpret_cast<__m256i*>(out_cid + i), ud32);
            }
        }
    }
#else
    (void)force_scalar;
#endif

#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (; i < n; ++i) {
        const uint64_t r = static_cast<uint64_t>(rel[i]);
        const uint64_t c = static_cast<uint64_t>(col[i]);
        const uint64_t d = static_cast<uint64_t>(cid[i]);
        const uint64_t w = (r << 40) | (c << 32) | d;
        if (out_packed) {
            out_packed[i] = w;
        }
        const uint16_t ur = static_cast<uint16_t>((w >> 40) & 0xFFFFULL);
        const uint8_t uc = static_cast<uint8_t>((w >> 32) & 0xFFULL);
        const uint32_t ud = static_cast<uint32_t>(w & 0xFFFFFFFFULL);
        if (ur != rel[i] || uc != col[i] || ud != cid[i]) {
            mismatches += 1;
        }
        if (out_rel) out_rel[i] = ur;
        if (out_col) out_col[i] = uc;
        if (out_cid) out_cid[i] = ud;
    }

    if (out_mismatches) {
        *out_mismatches = mismatches;
    }
    return (mismatches == 0) ? 1 : 0;
}

FC_API int32_t fc_pack_unpack_adt64_generic(
    int32_t num_fields,
    const uint8_t* offsets,
    const uint8_t* widths,
    const uint64_t* vals_soa,
    size_t n,
    int32_t force_scalar,
    uint64_t* out_packed,
    uint64_t* out_mismatches
) {
    if (num_fields <= 0 || num_fields > 8 || !offsets || !widths || (n > 0 && !vals_soa)) {
        return -1;
    }
    uint64_t masks[8];
    for (int32_t f = 0; f < num_fields; ++f) {
        if (widths[f] == 0 || widths[f] > 64 || offsets[f] + widths[f] > 64) {
            return -1;
        }
        masks[f] = (widths[f] == 64) ? ~0ULL : ((1ULL << widths[f]) - 1ULL);
    }

    uint64_t mismatches = 0;
    size_t i = 0;

#if defined(__AVX512F__)
    if (use_avx512f(force_scalar) && n >= 8) {
        for (; i + 8 <= n; i += 8) {
            __m512i acc = _mm512_setzero_si512();
            for (int32_t f = 0; f < num_fields; ++f) {
                const __m512i vf = _mm512_loadu_si512(vals_soa + static_cast<size_t>(f) * n + i);
                const __m512i mf = _mm512_set1_epi64(static_cast<long long>(masks[f]));
                const __m512i clipped = _mm512_and_si512(vf, mf);
                const __m512i shifted = _mm512_slli_epi64(clipped, offsets[f]);
                acc = _mm512_or_si512(acc, shifted);
            }
            if (out_packed) {
                _mm512_storeu_si512(out_packed + i, acc);
            }
            __mmask8 bad = 0;
            for (int32_t f = 0; f < num_fields; ++f) {
                const __m512i vf = _mm512_loadu_si512(vals_soa + static_cast<size_t>(f) * n + i);
                const __m512i mf = _mm512_set1_epi64(static_cast<long long>(masks[f]));
                const __m512i dec = _mm512_and_si512(_mm512_srli_epi64(acc, offsets[f]), mf);
                bad = static_cast<__mmask8>(bad | _mm512_cmpneq_epi64_mask(dec, vf));
            }
            uint32_t m = static_cast<uint32_t>(bad);
            while (m != 0U) {
                mismatches += (m & 1U);
                m >>= 1;
            }
        }
    }
#else
    (void)force_scalar;
#endif

#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (; i < n; ++i) {
        uint64_t acc = 0;
        for (int32_t f = 0; f < num_fields; ++f) {
            const uint64_t v = vals_soa[static_cast<size_t>(f) * n + i];
            acc |= (v & masks[f]) << offsets[f];
        }
        if (out_packed) {
            out_packed[i] = acc;
        }
        bool bad = false;
        for (int32_t f = 0; f < num_fields; ++f) {
            const uint64_t v = vals_soa[static_cast<size_t>(f) * n + i];
            const uint64_t dec = (acc >> offsets[f]) & masks[f];
            if (dec != v) {
                bad = true;
            }
        }
        if (bad) {
            mismatches += 1;
        }
    }

    if (out_mismatches) {
        *out_mismatches = mismatches;
    }
    return (mismatches == 0) ? 1 : 0;
}

FC_API int32_t fc_eval_rw_batch_avx512(
    const uint64_t* init_states,
    size_t n,
    int32_t m_vars,
    int32_t bug4_fault_mode,
    int32_t force_scalar,
    uint64_t* out_total_checks,
    uint64_t* out_violations
) {
    if ((n > 0 && !init_states) || m_vars < 2 || m_vars > 32) {
        return -1;
    }
    const uint64_t vis_mask = (m_vars == 32) ? 0xFFFFFFFFULL : ((1ULL << m_vars) - 1ULL);
    uint64_t total_checks = 0;
    uint64_t violations = 0;
    size_t i = 0;

#if defined(__AVX512F__)
    if (use_avx512f(force_scalar) && n >= 8) {
        const __m512i v_one = _mm512_set1_epi64(1);
        const __m512i v_zero = _mm512_setzero_si512();
        const __m512i v_vis_mask = _mm512_set1_epi64(static_cast<long long>(vis_mask));
        const __m512i v_hid_mask = _mm512_set1_epi64(0xFFFFFFFFULL);

        auto v_write = [&](__m512i st, uint32_t idx, uint64_t bit) -> __m512i {
            const __m512i clr = _mm512_set1_epi64(static_cast<long long>(~(1ULL << idx)));
            const __m512i setb = _mm512_set1_epi64(static_cast<long long>(bit << idx));
            const __m512i vis = _mm512_or_si512(_mm512_and_si512(_mm512_and_si512(st, v_vis_mask), clr), setb);
            const __m512i hid = _mm512_srli_epi64(st, 32);
            const __m512i salt = _mm512_set1_epi64(
                static_cast<long long>(static_cast<uint64_t>(idx) * 0x9E3779B1ULL + bit + 1ULL)
            );
            const __m512i mixed = _mm512_xor_si512(hid, salt);
            const __m512i next_hid = _mm512_and_si512(
                _mm512_mul_epu32(mixed, _mm512_set1_epi64(0x27D4EB2DULL)), v_hid_mask
            );
            return _mm512_or_si512(vis, _mm512_slli_epi64(next_hid, 32));
        };

        auto v_read = [&](__m512i st, uint32_t idx) -> __m512i {
            if (bug4_fault_mode != 0 && idx == 0U) {
                const __m512i b0 = _mm512_and_si512(st, v_one);
                const __m512i b1 = _mm512_and_si512(_mm512_srli_epi64(st, 1), v_one);
                return _mm512_xor_si512(b0, _mm512_and_si512(b0, b1));
            }
            return _mm512_and_si512(_mm512_srli_epi64(st, idx), v_one);
        };

        auto popcnt8 = [](__mmask8 m) -> uint64_t {
            uint64_t c = 0;
            uint32_t u = static_cast<uint32_t>(m);
            while (u != 0U) {
                c += (u & 1U);
                u >>= 1;
            }
            return c;
        };

        for (; i + 8 <= n; i += 8) {
            const __m512i st = _mm512_loadu_si512(init_states + i);
            // Check RAW on var 0 & 1, NI between 0 & 1, Visible Idempotence, Visible Commutativity
            for (uint64_t b = 0; b <= 1; ++b) {
                const __m512i vb = (b == 1) ? v_one : v_zero;
                const __m512i s_w0 = v_write(st, 0, b);
                const __m512i s_w1 = v_write(st, 1, b);
                // RAW
                violations += popcnt8(_mm512_cmpneq_epi64_mask(v_read(s_w0, 0), vb));
                violations += popcnt8(_mm512_cmpneq_epi64_mask(v_read(s_w1, 1), vb));
                // NI
                violations += popcnt8(_mm512_cmpneq_epi64_mask(v_read(s_w0, 1), v_read(st, 1)));
                violations += popcnt8(_mm512_cmpneq_epi64_mask(v_read(s_w1, 0), v_read(st, 0)));
                // Visible Idempotence on var 0
                const __m512i s_w00 = v_write(s_w0, 0, b);
                violations += popcnt8(_mm512_cmpneq_epi64_mask(v_read(s_w00, 0), v_read(s_w0, 0)));
                total_checks += 40;  // 5 laws * 8 lanes
            }
            // Visible Commutativity on (0, 1) with (1, 1)
            const __m512i s01 = v_write(v_write(st, 0, 1), 1, 1);
            const __m512i s10 = v_write(v_write(st, 1, 1), 0, 1);
            violations += popcnt8(_mm512_cmpneq_epi64_mask(v_read(s01, 0), v_read(s10, 0)));
            violations += popcnt8(_mm512_cmpneq_epi64_mask(v_read(s01, 1), v_read(s10, 1)));
            // Also explicit depth-2 RAW on s10 (reaches (1, 1) -> triggers BUG4!)
            violations += popcnt8(_mm512_cmpneq_epi64_mask(v_read(s10, 0), v_one));
            total_checks += 24;
        }
    }
#else
    (void)force_scalar;
#endif

#if defined(_MSC_VER)
#pragma loop(no_vector)
#endif
    for (; i < n; ++i) {
        const uint64_t st = init_states[i];
        for (uint64_t b = 0; b <= 1; ++b) {
            const uint64_t s_w0 = rw_write_scalar(st, 0, b, vis_mask);
            const uint64_t s_w1 = rw_write_scalar(st, 1, b, vis_mask);
            if (rw_read_scalar(s_w0, 0, bug4_fault_mode) != b) violations += 1;
            if (rw_read_scalar(s_w1, 1, bug4_fault_mode) != b) violations += 1;
            if (rw_read_scalar(s_w0, 1, bug4_fault_mode) != rw_read_scalar(st, 1, bug4_fault_mode))
                violations += 1;
            if (rw_read_scalar(s_w1, 0, bug4_fault_mode) != rw_read_scalar(st, 0, bug4_fault_mode))
                violations += 1;
            const uint64_t s_w00 = rw_write_scalar(s_w0, 0, b, vis_mask);
            if (rw_read_scalar(s_w00, 0, bug4_fault_mode) !=
                rw_read_scalar(s_w0, 0, bug4_fault_mode))
                violations += 1;
            total_checks += 5;
        }
        const uint64_t s01 = rw_write_scalar(rw_write_scalar(st, 0, 1, vis_mask), 1, 1, vis_mask);
        const uint64_t s10 = rw_write_scalar(rw_write_scalar(st, 1, 1, vis_mask), 0, 1, vis_mask);
        if (rw_read_scalar(s01, 0, bug4_fault_mode) != rw_read_scalar(s10, 0, bug4_fault_mode))
            violations += 1;
        if (rw_read_scalar(s01, 1, bug4_fault_mode) != rw_read_scalar(s10, 1, bug4_fault_mode))
            violations += 1;
        if (rw_read_scalar(s10, 0, bug4_fault_mode) != 1ULL) violations += 1;
        total_checks += 3;
    }

    if (out_total_checks) *out_total_checks = total_checks;
    if (out_violations) *out_violations = violations;
    return (violations == 0) ? 1 : 0;
}

FC_API int32_t fc_sha256_canonical(
    const uint8_t* data,
    size_t len,
    uint8_t* out_digest,
    char* out_hex
) {
    if (len > 0 && !data) {
        return -1;
    }
    uint32_t state[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
    };

    size_t pos = 0;
    while (pos + 64 <= len) {
        sha256_compress(state, data + pos);
        pos += 64;
    }
    uint8_t tail[128];
    std::memset(tail, 0, sizeof(tail));
    const size_t rem = len - pos;
    if (rem > 0) {
        std::memcpy(tail, data + pos, rem);
    }
    tail[rem] = 0x80U;
    const size_t pad_blocks = (rem < 56) ? 1 : 2;
    const uint64_t bit_len = static_cast<uint64_t>(len) * 8ULL;
    const size_t len_off = pad_blocks * 64 - 8;
    for (int k = 0; k < 8; ++k) {
        tail[len_off + k] = static_cast<uint8_t>((bit_len >> ((7 - k) * 8)) & 0xFFULL);
    }
    sha256_compress(state, tail);
    if (pad_blocks == 2) {
        sha256_compress(state, tail + 64);
    }

    uint8_t digest[32];
    for (int i = 0; i < 8; ++i) {
        digest[i * 4 + 0] = static_cast<uint8_t>((state[i] >> 24) & 0xFFU);
        digest[i * 4 + 1] = static_cast<uint8_t>((state[i] >> 16) & 0xFFU);
        digest[i * 4 + 2] = static_cast<uint8_t>((state[i] >> 8) & 0xFFU);
        digest[i * 4 + 3] = static_cast<uint8_t>(state[i] & 0xFFU);
    }
    if (out_digest) {
        std::memcpy(out_digest, digest, 32);
    }
    if (out_hex) {
        static const char kHex[] = "0123456789abcdef";
        for (int i = 0; i < 32; ++i) {
            out_hex[i * 2 + 0] = kHex[(digest[i] >> 4) & 0x0FU];
            out_hex[i * 2 + 1] = kHex[digest[i] & 0x0FU];
        }
        out_hex[64] = '\0';
    }
    return 0;
}

}  // extern "C"

#if defined(_MSC_VER)
#pragma float_control(pop)
#elif defined(__clang__)
#pragma float_control(pop)
#elif defined(__GNUC__)
#pragma GCC pop_options
#endif
