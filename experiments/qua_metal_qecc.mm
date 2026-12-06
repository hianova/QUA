#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

namespace {

struct IslandState {
    uint16_t s_upper[16];
    uint8_t p[16];
    uint8_t q[16];
    uint32_t cur_energy;
    uint32_t cur_bad_cnt;
    uint32_t best_energy;
    uint32_t best_bad_cnt;
    uint64_t rng_state;
    uint32_t pad[2];
};
static_assert(sizeof(IslandState) == 96, "IslandState size mismatch");

struct QeccParams {
    uint32_t r;
    uint32_t k;
    uint32_t max_w;
    uint32_t num_xh;
    uint32_t xh_offsets[7];
    uint32_t num_tz;
    uint32_t tz_offsets[6];
    uint32_t steps_per_launch;
    uint32_t batch_count;
};
static_assert(sizeof(QeccParams) == 80, "QeccParams size mismatch");

struct QeccTargetSpec {
    const char *name;
    uint32_t n;
    uint32_t k;
    uint32_t d_target;
    uint32_t r() const { return n - k; }
    uint32_t max_w() const { return d_target - 1u; }
};

uint64_t splitmix64(uint64_t &state) {
    state += 0x9E3779B97F4A7C15ULL;
    uint64_t z = state;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

void build_tables(
    uint32_t r,
    uint32_t k,
    uint32_t max_w,
    std::vector<uint16_t> &xh_masks,
    uint32_t xh_offsets[7],
    std::vector<uint8_t> &tz_pairs,
    uint32_t tz_offsets[6])
{
    std::vector<std::vector<uint16_t>> xh_buckets(max_w + 1u);
    const uint32_t lim_r = 1u << r;
    for (uint32_t m = 0; m < lim_r; ++m) {
        const uint32_t w = static_cast<uint32_t>(__builtin_popcount(m));
        if (w <= max_w) {
            xh_buckets[w].push_back(static_cast<uint16_t>(m));
        }
    }
    xh_masks.clear();
    std::memset(xh_offsets, 0, sizeof(uint32_t) * 7u);
    for (uint32_t w = 0; w <= max_w; ++w) {
        xh_offsets[w] = static_cast<uint32_t>(xh_masks.size());
        xh_masks.insert(xh_masks.end(), xh_buckets[w].begin(), xh_buckets[w].end());
    }
    xh_offsets[max_w + 1u] = static_cast<uint32_t>(xh_masks.size());

    const uint32_t max_tz_w = std::min(k, max_w);
    std::vector<std::vector<uint8_t>> tz_buckets(max_tz_w + 1u);
    const uint32_t lim_k = 1u << k;
    for (uint32_t xt = 0; xt < lim_k; ++xt) {
        for (uint32_t zt = 0; zt < lim_k; ++zt) {
            const uint32_t w = static_cast<uint32_t>(__builtin_popcount(xt | zt));
            if (w <= max_tz_w) {
                tz_buckets[w].push_back(static_cast<uint8_t>((xt << 4) | zt));
            }
        }
    }
    tz_pairs.clear();
    std::memset(tz_offsets, 0, sizeof(uint32_t) * 6u);
    for (uint32_t w = 0; w <= max_tz_w; ++w) {
        tz_offsets[w] = static_cast<uint32_t>(tz_pairs.size());
        tz_pairs.insert(tz_pairs.end(), tz_buckets[w].begin(), tz_buckets[w].end());
    }
    tz_offsets[max_tz_w + 1u] = static_cast<uint32_t>(tz_pairs.size());
}

void build_generators(
    const IslandState &st,
    uint32_t r,
    std::vector<uint32_t> &gens_u,
    std::vector<uint32_t> &gens_v)
{
    gens_u.assign(r, 0u);
    gens_v.assign(r, 0u);
    std::vector<uint16_t> s_rows(r, 0u);
    for (uint32_t i = 0; i < r; ++i) {
        if ((st.s_upper[i] >> i) & 1u) {
            s_rows[i] |= static_cast<uint16_t>(1u << i);
        }
        for (uint32_t j = i + 1; j < r; ++j) {
            const uint32_t val = (st.s_upper[i] >> j) & 1u;
            const uint32_t par = static_cast<uint32_t>(
                __builtin_popcount((st.p[i] & st.q[j]) ^ (st.q[i] & st.p[j]))) & 1u;
            if (val) {
                s_rows[i] |= static_cast<uint16_t>(1u << j);
            }
            if (val ^ par) {
                s_rows[j] |= static_cast<uint16_t>(1u << i);
            }
        }
    }
    for (uint32_t i = 0; i < r; ++i) {
        gens_u[i] = (1u << i) | (static_cast<uint32_t>(st.p[i]) << r);
        gens_v[i] = static_cast<uint32_t>(s_rows[i]) | (static_cast<uint32_t>(st.q[i]) << r);
    }
}

void cpu_eval_stdform(
    const IslandState &st,
    const QeccParams &params,
    const std::vector<uint16_t> &xh_masks,
    const std::vector<uint8_t> &tz_pairs,
    uint32_t &out_energy,
    uint32_t &out_bad_cnt)
{
    const uint32_t r = params.r;
    const uint32_t k = params.k;
    const uint32_t max_w = params.max_w;

    uint16_t s_cols[16] = {};
    for (uint32_t i = 0; i < r; ++i) {
        if ((st.s_upper[i] >> i) & 1u) {
            s_cols[i] |= static_cast<uint16_t>(1u << i);
        }
        for (uint32_t j = i + 1; j < r; ++j) {
            const uint32_t val = (st.s_upper[i] >> j) & 1u;
            const uint32_t par = static_cast<uint32_t>(
                __builtin_popcount((st.p[i] & st.q[j]) ^ (st.q[i] & st.p[j]))) & 1u;
            if (val) {
                s_cols[j] |= static_cast<uint16_t>(1u << i);
            }
            if (val ^ par) {
                s_cols[i] |= static_cast<uint16_t>(1u << j);
            }
        }
    }

    std::vector<uint16_t> base_zh(params.num_tz, 0u);
    for (uint32_t idx = 0; idx < params.num_tz; ++idx) {
        const uint8_t xt = tz_pairs[idx] >> 4;
        const uint8_t zt = tz_pairs[idx] & 0x0Fu;
        uint16_t bz = 0u;
        for (uint32_t i = 0; i < r; ++i) {
            const uint32_t bit = static_cast<uint32_t>(
                __builtin_popcount((xt & st.q[i]) ^ (zt & st.p[i]))) & 1u;
            if (bit) {
                bz |= static_cast<uint16_t>(1u << i);
            }
        }
        base_zh[idx] = bz;
    }

    uint32_t energy = 0u;
    uint32_t bad_cnt = 0u;
    const uint32_t max_wtz_cap = std::min(k, max_w);
    for (uint32_t wx = 0; wx <= max_w; ++wx) {
        const uint32_t wtz_lim = std::min(max_w - wx, max_wtz_cap);
        for (uint32_t m_idx = params.xh_offsets[wx]; m_idx < params.xh_offsets[wx + 1u]; ++m_idx) {
            const uint16_t xh = xh_masks[m_idx];
            uint16_t sVal = 0u;
            uint8_t pVal = 0u, qVal = 0u;
            uint16_t tmp = xh;
            while (tmp) {
                const uint32_t i = static_cast<uint32_t>(__builtin_ctz(tmp));
                tmp &= static_cast<uint16_t>(tmp - 1u);
                sVal ^= s_cols[i];
                pVal ^= st.p[i];
                qVal ^= st.q[i];
            }
            const uint32_t tz_begin = (wx == 0u) ? params.tz_offsets[1] : 0u;
            const uint32_t tz_end = params.tz_offsets[wtz_lim + 1u];
            uint32_t wtz = (wx == 0u) ? 1u : 0u;
            uint32_t next_mark = params.tz_offsets[wtz + 1u];
            for (uint32_t tz_idx = tz_begin; tz_idx < tz_end; ++tz_idx) {
                while (tz_idx >= next_mark && wtz < wtz_lim) {
                    ++wtz;
                    next_mark = params.tz_offsets[wtz + 1u];
                }
                const uint8_t xt = tz_pairs[tz_idx] >> 4;
                const uint8_t zt = tz_pairs[tz_idx] & 0x0Fu;
                if (xt == pVal && zt == qVal) {
                    continue;
                }
                const uint16_t zh = sVal ^ base_zh[tz_idx];
                const uint32_t tot_w = static_cast<uint32_t>(__builtin_popcount(xh | zh)) + wtz;
                if (tot_w <= max_w) {
                    ++bad_cnt;
                    const uint32_t shift = std::min(3u * (max_w - tot_w), 18u);
                    energy += (1u << shift);
                }
            }
        }
    }
    out_energy = energy;
    out_bad_cnt = bad_cnt;
}

bool cpu_verify_stabilizer_full(
    const IslandState &st,
    uint32_t n,
    uint32_t k,
    uint32_t max_w,
    uint32_t &out_rank,
    uint32_t &out_bad_cnt)
{
    const uint32_t r = n - k;
    std::vector<uint32_t> gens_u, gens_v;
    build_generators(st, r, gens_u, gens_v);

    for (uint32_t i = 0; i < r; ++i) {
        for (uint32_t j = i; j < r; ++j) {
            const uint32_t symp = static_cast<uint32_t>(
                __builtin_popcount((gens_u[i] & gens_v[j]) ^ (gens_v[i] & gens_u[j]))) & 1u;
            if (symp != 0u) {
                return false;
            }
        }
    }

    // F_2 RREF over F_2^{2n} using uint64_t rows
    std::vector<uint64_t> rref(r, 0ULL);
    for (uint32_t i = 0; i < r; ++i) {
        rref[i] = static_cast<uint64_t>(gens_u[i]) | (static_cast<uint64_t>(gens_v[i]) << n);
    }
    std::vector<uint32_t> pivs;
    uint32_t rk = 0;
    for (uint32_t col = 0; col < 2u * n; ++col) {
        int piv = -1;
        for (uint32_t ri = rk; ri < r; ++ri) {
            if ((rref[ri] >> col) & 1ULL) {
                piv = static_cast<int>(ri);
                break;
            }
        }
        if (piv < 0) {
            continue;
        }
        std::swap(rref[rk], rref[static_cast<uint32_t>(piv)]);
        for (uint32_t ri = 0; ri < r; ++ri) {
            if (ri != rk && ((rref[ri] >> col) & 1ULL)) {
                rref[ri] ^= rref[rk];
            }
        }
        pivs.push_back(col);
        ++rk;
    }
    out_rank = rk;
    if (rk != r) {
        return false;
    }

    auto in_stab = [&](uint32_t u, uint32_t v) -> bool {
        uint64_t x = static_cast<uint64_t>(u) | (static_cast<uint64_t>(v) << n);
        for (size_t idx = 0; idx < pivs.size(); ++idx) {
            if ((x >> pivs[idx]) & 1ULL) {
                x ^= rref[idx];
            }
        }
        return x == 0ULL;
    };

    auto commutes = [&](uint32_t u, uint32_t v) -> bool {
        for (uint32_t i = 0; i < r; ++i) {
            const uint32_t s = static_cast<uint32_t>(
                __builtin_popcount((u & gens_v[i]) ^ (v & gens_u[i]))) & 1u;
            if (s != 0u) {
                return false;
            }
        }
        return true;
    };

    // Recursively enumerate all n-qubit Paulis of weight 1..max_w
    uint32_t bad_cnt = 0u;
    auto dfs = [&](auto &self, uint32_t q_start, uint32_t rem_w, uint32_t cur_u, uint32_t cur_v) -> void {
        if (rem_w == 0u) {
            if ((cur_u | cur_v) != 0u && commutes(cur_u, cur_v) && !in_stab(cur_u, cur_v)) {
                ++bad_cnt;
            }
            return;
        }
        if (q_start >= n || n - q_start < rem_w) {
            return;
        }
        // Skip q_start (if enough qubits remain)
        if (n - q_start > rem_w) {
            self(self, q_start + 1u, rem_w, cur_u, cur_v);
        }
        const uint32_t bit = 1u << q_start;
        self(self, q_start + 1u, rem_w - 1u, cur_u | bit, cur_v);
        self(self, q_start + 1u, rem_w - 1u, cur_u, cur_v | bit);
        self(self, q_start + 1u, rem_w - 1u, cur_u | bit, cur_v | bit);
    };

    for (uint32_t w = 1; w <= max_w; ++w) {
        dfs(dfs, 0u, w, 0u, 0u);
    }
    out_bad_cnt = bad_cnt;
    return true;
}

struct MetalCtx {
    id<MTLDevice> device = nil;
    id<MTLCommandQueue> queue = nil;
    id<MTLComputePipelineState> qecc_pso = nil;
    std::string device_name;
};

bool load_shader_source(const char *argv0, NSString * __autoreleasing *out_src) {
    std::vector<std::string> candidates = {
        "shaders/qecc_stdform_search.metal",
        "/path/to/user/Documents/nature/QUA/shaders/qecc_stdform_search.metal",
    };
    if (argv0 != nullptr) {
        std::string p(argv0);
        auto pos = p.rfind('/');
        if (pos != std::string::npos) {
            std::string dir = p.substr(0, pos);
            candidates.insert(candidates.begin(), dir + "/../shaders/qecc_stdform_search.metal");
        }
    }
    NSFileManager *fm = [NSFileManager defaultManager];
    for (const auto &cand : candidates) {
        NSString *nsPath = [NSString stringWithUTF8String:cand.c_str()];
        if (nsPath != nil && [fm isReadableFileAtPath:nsPath]) {
            NSError *err = nil;
            NSString *src = [NSString stringWithContentsOfFile:nsPath
                                                      encoding:NSUTF8StringEncoding
                                                         error:&err];
            if (src != nil) {
                *out_src = src;
                return true;
            }
        }
    }
    return false;
}

bool init_metal(const char *argv0, MetalCtx &ctx) {
    ctx.device = MTLCreateSystemDefaultDevice();
    if (ctx.device == nil) {
        std::fprintf(stderr, "[QUA-METAL ERROR] MTLCreateSystemDefaultDevice() returned nil\n");
        return false;
    }
    ctx.device_name = std::string([[ctx.device name] UTF8String]);
    ctx.queue = [ctx.device newCommandQueue];
    if (ctx.queue == nil) {
        std::fprintf(stderr, "[QUA-METAL ERROR] Failed to create MTLCommandQueue\n");
        return false;
    }
    NSString *src = nil;
    if (!load_shader_source(argv0, &src)) {
        std::fprintf(stderr, "[QUA-METAL ERROR] Could not read shaders/qecc_stdform_search.metal\n");
        return false;
    }
    NSError *err = nil;
    MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
    id<MTLLibrary> lib = [ctx.device newLibraryWithSource:src options:opts error:&err];
    if (lib == nil) {
        std::fprintf(stderr, "[QUA-METAL ERROR] Shader compile failed: %s\n",
                     err ? [[err localizedDescription] UTF8String] : "unknown");
        return false;
    }
    id<MTLFunction> fn = [lib newFunctionWithName:@"qecc_stdform_sa_island"];
    if (fn == nil) {
        std::fprintf(stderr, "[QUA-METAL ERROR] Missing qecc_stdform_sa_island\n");
        return false;
    }
    ctx.qecc_pso = [ctx.device newComputePipelineStateWithFunction:fn error:&err];
    if (ctx.qecc_pso == nil) {
        std::fprintf(stderr, "[QUA-METAL ERROR] qecc_pso creation failed: %s\n",
                     err ? [[err localizedDescription] UTF8String] : "unknown");
        return false;
    }
    return true;
}

bool dispatch_qecc_sa(
    MetalCtx &ctx,
    id<MTLBuffer> state_buf,
    id<MTLBuffer> best_buf,
    id<MTLBuffer> xh_buf,
    id<MTLBuffer> tz_buf,
    const QeccParams &params)
{
    id<MTLCommandBuffer> cmd = [ctx.queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
    [enc setComputePipelineState:ctx.qecc_pso];
    [enc setBuffer:state_buf offset:0 atIndex:0];
    [enc setBuffer:best_buf offset:0 atIndex:1];
    [enc setBuffer:xh_buf offset:0 atIndex:2];
    [enc setBuffer:tz_buf offset:0 atIndex:3];
    [enc setBytes:&params length:sizeof(params) atIndex:4];

    const NSUInteger max_t = [ctx.qecc_pso maxTotalThreadsPerThreadgroup];
    const NSUInteger tg_w = (max_t >= 64) ? 64 : max_t;
    [enc dispatchThreads:MTLSizeMake(params.batch_count, 1, 1)
        threadsPerThreadgroup:MTLSizeMake(tg_w, 1, 1)];
    [enc endEncoding];
    [cmd commit];
    [cmd waitUntilCompleted];
    return [cmd status] == MTLCommandBufferStatusCompleted;
}

void init_random_state(IslandState &st, uint32_t r, uint32_t k, uint64_t &rng, double density) {
    std::memset(&st, 0, sizeof(st));
    const uint32_t km = (1u << k) - 1u;
    for (uint32_t i = 0; i < r; ++i) {
        st.p[i] = static_cast<uint8_t>(splitmix64(rng) & km);
        st.q[i] = static_cast<uint8_t>(splitmix64(rng) & km);
        uint16_t row = 0u;
        for (uint32_t j = i; j < r; ++j) {
            const double u = static_cast<double>(splitmix64(rng) & 0xFFFFu) / 65536.0;
            if (u < density) {
                row |= static_cast<uint16_t>(1u << j);
            }
        }
        st.s_upper[i] = row;
    }
    st.cur_energy = 0xFFFFFFFFu;
    st.cur_bad_cnt = 0xFFFFFFFFu;
    st.best_energy = 0xFFFFFFFFu;
    st.best_bad_cnt = 0xFFFFFFFFu;
    st.rng_state = splitmix64(rng) | 1ULL;
}

void seed_wave7_19_3_5(IslandState &st) {
    static const uint8_t p16[16] = {0, 6, 7, 4, 4, 5, 2, 6, 6, 4, 1, 6, 5, 6, 6, 4};
    static const uint16_t s16[16] = {
        0x2831, 0x432d, 0x20b8, 0x0772, 0xbc47, 0x4744, 0x28a3, 0x4649,
        0x1fc5, 0x2398, 0x5363, 0xabc6, 0x9981, 0x4aba, 0xb069, 0x2f9c
    };
    static const uint8_t q16[16] = {3, 2, 6, 0, 4, 4, 7, 4, 7, 2, 5, 1, 1, 7, 6, 6};
    std::memset(&st, 0, sizeof(st));
    for (uint32_t i = 0; i < 16; ++i) {
        st.p[i] = p16[i];
        st.q[i] = q16[i];
        st.s_upper[i] = static_cast<uint16_t>(s16[i] & ~((1u << i) - 1u));
    }
    st.cur_energy = 0xFFFFFFFFu;
    st.best_energy = 0xFFFFFFFFu;
}

int run_selftest(MetalCtx &ctx) {
    const QeccTargetSpec specs[4] = {
        {"14_2_5", 14, 2, 5},
        {"16_4_5", 16, 4, 5},
        {"18_4_5", 18, 4, 5},
        {"19_3_6", 19, 3, 6},
    };
    uint64_t rng = 0x2026120611223344ULL;
    for (const auto &sp : specs) {
        std::vector<uint16_t> xh_masks;
        std::vector<uint8_t> tz_pairs;
        QeccParams params = {};
        params.r = sp.r();
        params.k = sp.k;
        params.max_w = sp.max_w();
        params.steps_per_launch = 32;
        params.batch_count = 32;
        build_tables(params.r, params.k, params.max_w, xh_masks, params.xh_offsets, tz_pairs, params.tz_offsets);
        params.num_xh = static_cast<uint32_t>(xh_masks.size());
        params.num_tz = static_cast<uint32_t>(tz_pairs.size());

        id<MTLBuffer> st_buf = [ctx.device newBufferWithLength:params.batch_count * sizeof(IslandState)
                                                      options:MTLResourceStorageModeShared];
        id<MTLBuffer> bst_buf = [ctx.device newBufferWithLength:params.batch_count * sizeof(IslandState)
                                                       options:MTLResourceStorageModeShared];
        id<MTLBuffer> xh_buf = [ctx.device newBufferWithBytes:xh_masks.data()
                                                       length:xh_masks.size() * sizeof(uint16_t)
                                                      options:MTLResourceStorageModeShared];
        id<MTLBuffer> tz_buf = [ctx.device newBufferWithBytes:tz_pairs.data()
                                                       length:tz_pairs.size() * sizeof(uint8_t)
                                                      options:MTLResourceStorageModeShared];
        auto *st_p = static_cast<IslandState *>([st_buf contents]);
        auto *bst_p = static_cast<IslandState *>([bst_buf contents]);
        for (uint32_t b = 0; b < params.batch_count; ++b) {
            if (sp.n == 19 && b == 0) {
                seed_wave7_19_3_5(st_p[b]);
                st_p[b].rng_state = splitmix64(rng) | 1ULL;
            } else {
                init_random_state(st_p[b], params.r, params.k, rng, 0.45);
            }
            bst_p[b] = st_p[b];
        }

        if (!dispatch_qecc_sa(ctx, st_buf, bst_buf, xh_buf, tz_buf, params)) {
            std::fprintf(stderr, "[QUA-METAL ERROR] Selftest dispatch failed on %s\n", sp.name);
            return 1;
        }

        for (uint32_t b = 0; b < params.batch_count; ++b) {
            uint32_t cpu_e = 0u, cpu_bad = 0u;
            cpu_eval_stdform(bst_p[b], params, xh_masks, tz_pairs, cpu_e, cpu_bad);
            if (cpu_e != bst_p[b].best_energy || cpu_bad != bst_p[b].best_bad_cnt) {
                std::fprintf(stderr,
                             "[QUA-METAL FAIL] %s parity mismatch island=%u gpu=(%u,%u) cpu=(%u,%u)\n",
                             sp.name, b, bst_p[b].best_energy, bst_p[b].best_bad_cnt, cpu_e, cpu_bad);
                return 1;
            }
            if (b < 2u) {
                uint32_t rk = 0u, full_bad = 0u;
                if (!cpu_verify_stabilizer_full(bst_p[b], sp.n, sp.k, sp.max_w(), rk, full_bad) ||
                    rk != sp.r() || full_bad != cpu_bad) {
                    std::fprintf(stderr,
                                 "[QUA-METAL FAIL] %s full-space oracle mismatch island=%u rk=%u full_bad=%u std_bad=%u\n",
                                 sp.name, b, rk, full_bad, cpu_bad);
                    return 1;
                }
            }
        }
        std::printf("QUA_METAL_SELFTEST_PASS target=%s checks_per_move=%u islands=32 full_oracle_verified=2\n",
                    sp.name, params.num_xh * params.num_tz);
    }
    return 0;
}

int run_hunt(
    MetalCtx &ctx,
    const QeccTargetSpec &sp,
    uint32_t islands,
    uint32_t rounds,
    uint32_t steps_per_round,
    const char *save_witness_path,
    const IslandState *seed_state)
{
    std::vector<uint16_t> xh_masks;
    std::vector<uint8_t> tz_pairs;
    QeccParams params = {};
    params.r = sp.r();
    params.k = sp.k;
    params.max_w = sp.max_w();
    params.steps_per_launch = steps_per_round;
    params.batch_count = islands;
    build_tables(params.r, params.k, params.max_w, xh_masks, params.xh_offsets, tz_pairs, params.tz_offsets);
    params.num_xh = static_cast<uint32_t>(xh_masks.size());
    params.num_tz = static_cast<uint32_t>(tz_pairs.size());

    id<MTLBuffer> st_buf = [ctx.device newBufferWithLength:islands * sizeof(IslandState)
                                                  options:MTLResourceStorageModeShared];
    id<MTLBuffer> bst_buf = [ctx.device newBufferWithLength:islands * sizeof(IslandState)
                                                   options:MTLResourceStorageModeShared];
    id<MTLBuffer> xh_buf = [ctx.device newBufferWithBytes:xh_masks.data()
                                                   length:xh_masks.size() * sizeof(uint16_t)
                                                  options:MTLResourceStorageModeShared];
    id<MTLBuffer> tz_buf = [ctx.device newBufferWithBytes:tz_pairs.data()
                                                   length:tz_pairs.size() * sizeof(uint8_t)
                                                  options:MTLResourceStorageModeShared];
    if (st_buf == nil || bst_buf == nil || xh_buf == nil || tz_buf == nil) {
        std::fprintf(stderr, "[QUA-METAL ERROR] Hunt buffer alloc failed\n");
        return 1;
    }

    auto *st_p = static_cast<IslandState *>([st_buf contents]);
    auto *bst_p = static_cast<IslandState *>([bst_buf contents]);
    uint64_t rng = 0x20261206FACE0000ULL ^ (sp.n * 1009ULL + sp.k * 37ULL + sp.d_target);

    const uint32_t km = (1u << params.k) - 1u;
    for (uint32_t b = 0; b < islands; ++b) {
        if (seed_state != nullptr && b < (islands / 2u)) {
            st_p[b] = *seed_state;
            st_p[b].rng_state = splitmix64(rng) | 1ULL;
            if (b > 0u) {
                const uint32_t flips = 1u + static_cast<uint32_t>(splitmix64(rng) % 4u);
                for (uint32_t f = 0; f < flips; ++f) {
                    const uint32_t kind = static_cast<uint32_t>(splitmix64(rng) % 5u);
                    if (kind == 0u) {
                        const uint32_t ri = static_cast<uint32_t>(splitmix64(rng) % params.r);
                        const uint32_t bit = static_cast<uint32_t>(splitmix64(rng) % params.k);
                        st_p[b].p[ri] = static_cast<uint8_t>((st_p[b].p[ri] ^ (1u << bit)) & km);
                    } else if (kind == 1u) {
                        const uint32_t ri = static_cast<uint32_t>(splitmix64(rng) % params.r);
                        const uint32_t bit = static_cast<uint32_t>(splitmix64(rng) % params.k);
                        st_p[b].q[ri] = static_cast<uint8_t>((st_p[b].q[ri] ^ (1u << bit)) & km);
                    } else {
                        const uint32_t x1 = static_cast<uint32_t>(splitmix64(rng) % params.r);
                        const uint32_t x2 = static_cast<uint32_t>(splitmix64(rng) % params.r);
                        const uint32_t ii = std::min(x1, x2), jj = std::max(x1, x2);
                        st_p[b].s_upper[ii] ^= static_cast<uint16_t>(1u << jj);
                    }
                }
            }
        } else if (seed_state == nullptr && sp.n == 19 && b < 128u) {
            seed_wave7_19_3_5(st_p[b]);
            st_p[b].rng_state = splitmix64(rng) | 1ULL;
            if (b > 0) {
                const uint32_t muts = 1u + (b & 3u);
                for (uint32_t m = 0; m < muts; ++m) {
                    const uint32_t i = static_cast<uint32_t>(splitmix64(rng) % params.r);
                    const uint32_t j = i + static_cast<uint32_t>(splitmix64(rng) % (params.r - i));
                    st_p[b].s_upper[i] ^= static_cast<uint16_t>(1u << j);
                }
            }
        } else {
            const double density = 0.28 + 0.08 * static_cast<double>(b % 5u);
            init_random_state(st_p[b], params.r, params.k, rng, density);
        }
        bst_p[b] = st_p[b];
    }

    const auto t0 = std::chrono::steady_clock::now();
    uint32_t rounds_done = 0;
    IslandState global_best = bst_p[0];
    global_best.best_energy = 0xFFFFFFFFu;
    global_best.best_bad_cnt = 0xFFFFFFFFu;

    for (uint32_t rd = 0; rd < rounds; ++rd) {
        if (!dispatch_qecc_sa(ctx, st_buf, bst_buf, xh_buf, tz_buf, params)) {
            std::fprintf(stderr, "[QUA-METAL ERROR] Dispatch failed at round %u\n", rd);
            return 1;
        }
        rounds_done = rd + 1u;

        std::vector<uint32_t> order(islands);
        for (uint32_t b = 0; b < islands; ++b) {
            order[b] = b;
            if (bst_p[b].best_energy < global_best.best_energy ||
                (bst_p[b].best_energy == global_best.best_energy &&
                 bst_p[b].best_bad_cnt < global_best.best_bad_cnt)) {
                global_best = bst_p[b];
            }
        }
        if (global_best.best_energy == 0u) {
            break;
        }

        // Memetic elitism across islands: keep top 25% active + 25% hot fresh, replace bottom 50%
        std::sort(order.begin(), order.end(), [bst_p](uint32_t a, uint32_t b) {
            if (bst_p[a].best_energy != bst_p[b].best_energy) {
                return bst_p[a].best_energy < bst_p[b].best_energy;
            }
            return bst_p[a].best_bad_cnt < bst_p[b].best_bad_cnt;
        });

        const uint32_t elite_pool = std::min<uint32_t>(islands / 4u, 64u);
        const uint32_t half = islands / 2u;
        for (uint32_t idx = half; idx < islands; ++idx) {
            const uint32_t b = order[idx];
            if ((idx & 3u) == 3u) {
                // Inject fresh random state into 1/4 of bottom half for basin diversity
                init_random_state(st_p[b], params.r, params.k, rng, 0.35 + 0.1 * (idx & 3u));
            } else {
                const uint32_t parent = order[(idx - half) % elite_pool];
                st_p[b] = bst_p[parent];
                const uint32_t flips = 1u + static_cast<uint32_t>(splitmix64(rng) % 4u);
                const uint32_t km = (1u << params.k) - 1u;
                for (uint32_t f = 0; f < flips; ++f) {
                    const uint32_t kind = static_cast<uint32_t>(splitmix64(rng) % 5u);
                    if (kind == 0u) {
                        const uint32_t ri = static_cast<uint32_t>(splitmix64(rng) % params.r);
                        const uint32_t bit = static_cast<uint32_t>(splitmix64(rng) % params.k);
                        st_p[b].p[ri] = (st_p[b].p[ri] ^ static_cast<uint8_t>(1u << bit)) & km;
                    } else if (kind == 1u) {
                        const uint32_t ri = static_cast<uint32_t>(splitmix64(rng) % params.r);
                        const uint32_t bit = static_cast<uint32_t>(splitmix64(rng) % params.k);
                        st_p[b].q[ri] = (st_p[b].q[ri] ^ static_cast<uint8_t>(1u << bit)) & km;
                    } else {
                        const uint32_t x1 = static_cast<uint32_t>(splitmix64(rng) % params.r);
                        const uint32_t x2 = static_cast<uint32_t>(splitmix64(rng) % params.r);
                        const uint32_t ii = std::min(x1, x2), jj = std::max(x1, x2);
                        st_p[b].s_upper[ii] ^= static_cast<uint16_t>(1u << jj);
                    }
                }
                st_p[b].rng_state = splitmix64(rng) | 1ULL;
            }
            bst_p[b] = st_p[b];
            bst_p[b].best_energy = 0xFFFFFFFFu;
            bst_p[b].best_bad_cnt = 0xFFFFFFFFu;
        }
    }

    const auto t1 = std::chrono::steady_clock::now();
    const double elapsed = std::chrono::duration<double>(t1 - t0).count();
    const double total_moves = static_cast<double>(islands) * static_cast<double>(rounds_done) *
                               static_cast<double>(steps_per_round);
    const double mps = (elapsed > 0.0) ? (total_moves / elapsed) : 0.0;

    uint32_t cpu_rk = 0u, cpu_bad = 0u;
    const bool full_ok = cpu_verify_stabilizer_full(
        global_best, sp.n, sp.k, sp.max_w(), cpu_rk, cpu_bad);
    uint32_t std_e = 0u, std_bad = 0u;
    cpu_eval_stdform(global_best, params, xh_masks, tz_pairs, std_e, std_bad);

    std::printf(
        "QUA_METAL_HUNT target=%s device=\"%s\" n=%u k=%u d_target=%u islands=%u rounds=%u steps_per_round=%u "
        "total_moves=%.0f elapsed_s=%.4f moves_per_sec=%.1f best_energy=%u best_bad_cnt=%u "
        "cpu_full_ok=%u cpu_rank=%u cpu_verified_bad=%u\n",
        sp.name, ctx.device_name.c_str(), sp.n, sp.k, sp.d_target, islands, rounds_done, steps_per_round,
        total_moves, elapsed, mps, std_e, std_bad, full_ok ? 1u : 0u, cpu_rk, cpu_bad);

    if (save_witness_path != nullptr && std_bad == cpu_bad) {
        std::vector<uint32_t> gens_u, gens_v;
        build_generators(global_best, sp.r(), gens_u, gens_v);
        FILE *fp = std::fopen(save_witness_path, "w");
        if (fp != nullptr) {
            std::fprintf(fp, "{\n");
            std::fprintf(fp, "  \"target\": \"%s\",\n", sp.name);
            std::fprintf(fp, "  \"n\": %u, \"k\": %u, \"d_target\": %u,\n", sp.n, sp.k, sp.d_target);
            std::fprintf(fp, "  \"islands\": %u, \"rounds\": %u, \"steps_per_round\": %u,\n",
                         islands, rounds_done, steps_per_round);
            std::fprintf(fp, "  \"total_moves\": %.0f, \"elapsed_s\": %.4f, \"moves_per_sec\": %.1f,\n",
                         total_moves, elapsed, mps);
            std::fprintf(fp, "  \"best_energy\": %u, \"best_bad_cnt\": %u, \"cpu_verified_bad\": %u,\n",
                         std_e, std_bad, cpu_bad);
            std::fprintf(fp, "  \"cpu_rank\": %u, \"valid_stabilizer\": %s,\n",
                         cpu_rk, full_ok ? "true" : "false");
            std::fprintf(fp, "  \"s_upper\": [");
            for (uint32_t i = 0; i < sp.r(); ++i) std::fprintf(fp, "%s%u", i ? ", " : "", global_best.s_upper[i]);
            std::fprintf(fp, "],\n  \"p\": [");
            for (uint32_t i = 0; i < sp.r(); ++i) std::fprintf(fp, "%s%u", i ? ", " : "", global_best.p[i]);
            std::fprintf(fp, "],\n  \"q\": [");
            for (uint32_t i = 0; i < sp.r(); ++i) std::fprintf(fp, "%s%u", i ? ", " : "", global_best.q[i]);
            std::fprintf(fp, "],\n  \"gens\": [");
            for (uint32_t i = 0; i < sp.r(); ++i) std::fprintf(fp, "%s[%u, %u]", i ? ", " : "", gens_u[i], gens_v[i]);
            std::fprintf(fp, "]\n}\n");
            std::fclose(fp);
        }
    }
    return (full_ok && std_bad == cpu_bad && std_e == global_best.best_energy) ? 0 : 1;
}

bool parse_u32_array_field(
    const std::string &json_text,
    const char *key,
    uint32_t expected_len,
    std::vector<uint32_t> &out)
{
    out.clear();
    const std::string pat = std::string("\"") + key + "\"";
    const size_t kpos = json_text.find(pat);
    if (kpos == std::string::npos) {
        return false;
    }
    const size_t lbr = json_text.find('[', kpos + pat.size());
    const size_t rbr = (lbr == std::string::npos) ? std::string::npos : json_text.find(']', lbr + 1u);
    if (lbr == std::string::npos || rbr == std::string::npos) {
        return false;
    }
    size_t pos = lbr + 1u;
    while (pos < rbr) {
        while (pos < rbr && !(json_text[pos] >= '0' && json_text[pos] <= '9')) {
            ++pos;
        }
        if (pos >= rbr) {
            break;
        }
        char *endp = nullptr;
        const unsigned long val = std::strtoul(json_text.c_str() + pos, &endp, 10);
        if (endp == json_text.c_str() + pos) {
            return false;
        }
        out.push_back(static_cast<uint32_t>(val));
        pos = static_cast<size_t>(endp - json_text.c_str());
    }
    return out.size() == expected_len;
}

bool load_seed_json(const char *path, uint32_t r, uint32_t k, IslandState &seed_out)
{
    FILE *fp = std::fopen(path, "rb");
    if (fp == nullptr) {
        std::fprintf(stderr, "[QUA-METAL ERROR] Cannot open seed file: %s\n", path);
        return false;
    }
    std::string text;
    char buf[4096];
    while (true) {
        const size_t nread = std::fread(buf, 1u, sizeof(buf), fp);
        if (nread == 0u) {
            break;
        }
        text.append(buf, nread);
    }
    std::fclose(fp);

    std::vector<uint32_t> s_arr, p_arr, q_arr;
    if (!parse_u32_array_field(text, "s_upper", r, s_arr) ||
        !parse_u32_array_field(text, "p", r, p_arr) ||
        !parse_u32_array_field(text, "q", r, q_arr)) {
        std::fprintf(stderr, "[QUA-METAL ERROR] Invalid s_upper/p/q arrays in seed file: %s\n", path);
        return false;
    }

    std::memset(&seed_out, 0, sizeof(seed_out));
    const uint32_t km = (1u << k) - 1u;
    const uint16_t rm = static_cast<uint16_t>((1u << r) - 1u);
    for (uint32_t i = 0; i < r; ++i) {
        seed_out.s_upper[i] = static_cast<uint16_t>(s_arr[i]) & rm;
        seed_out.p[i] = static_cast<uint8_t>(p_arr[i] & km);
        seed_out.q[i] = static_cast<uint8_t>(q_arr[i] & km);
    }
    seed_out.cur_energy = 0xFFFFFFFFu;
    seed_out.cur_bad_cnt = 0xFFFFFFFFu;
    seed_out.best_energy = 0xFFFFFFFFu;
    seed_out.best_bad_cnt = 0xFFFFFFFFu;
    seed_out.rng_state = 0x9E3779B97F4A7C15ULL;
    return true;
}

} // namespace

int main(int argc, char **argv) {
    @autoreleasepool {
        bool do_selftest = false;
        int hunt_mode = 0; // 1=14-2-5, 2=16-4-5, 3=18-4-5, 4=19-3-6
        uint32_t islands = 2048;
        uint32_t rounds = 24;
        uint32_t steps = 512;
        const char *save_path = nullptr;
        const char *seed_path = nullptr;

        for (int i = 1; i < argc; ++i) {
            if (std::strcmp(argv[i], "--selftest") == 0) {
                do_selftest = true;
            } else if (std::strcmp(argv[i], "--hunt-14-2-5") == 0) {
                hunt_mode = 1;
            } else if (std::strcmp(argv[i], "--hunt-16-4-5") == 0) {
                hunt_mode = 2;
            } else if (std::strcmp(argv[i], "--hunt-18-4-5") == 0) {
                hunt_mode = 3;
            } else if (std::strcmp(argv[i], "--hunt-19-3-6") == 0) {
                hunt_mode = 4;
            } else if (std::strcmp(argv[i], "--islands") == 0 && i + 1 < argc) {
                islands = static_cast<uint32_t>(std::strtoul(argv[++i], nullptr, 10));
            } else if (std::strcmp(argv[i], "--rounds") == 0 && i + 1 < argc) {
                rounds = static_cast<uint32_t>(std::strtoul(argv[++i], nullptr, 10));
            } else if (std::strcmp(argv[i], "--steps") == 0 && i + 1 < argc) {
                steps = static_cast<uint32_t>(std::strtoul(argv[++i], nullptr, 10));
            } else if (std::strcmp(argv[i], "--save") == 0 && i + 1 < argc) {
                save_path = argv[++i];
            } else if (std::strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
                seed_path = argv[++i];
            } else {
                std::fprintf(stderr, "Usage: %s [--selftest | --hunt-14-2-5 | --hunt-16-4-5 | --hunt-18-4-5 | --hunt-19-3-6] [--islands N] [--rounds R] [--steps S] [--seed PATH] [--save PATH]\n", argv[0]);
                return 2;
            }
        }
        if (!do_selftest && hunt_mode == 0) {
            do_selftest = true;
        }
        MetalCtx ctx;
        if (!init_metal(argv[0], ctx)) {
            return 1;
        }
        if (do_selftest && run_selftest(ctx) != 0) {
            return 1;
        }
        if (hunt_mode != 0) {
            const QeccTargetSpec specs[4] = {
                {"14_2_5", 14, 2, 5},
                {"16_4_5", 16, 4, 5},
                {"18_4_5", 18, 4, 5},
                {"19_3_6", 19, 3, 6},
            };
            const QeccTargetSpec &sp = specs[hunt_mode - 1];
            IslandState loaded_seed = {};
            const IslandState *seed_ptr = nullptr;
            if (seed_path != nullptr) {
                if (!load_seed_json(seed_path, sp.r(), sp.k, loaded_seed)) {
                    return 2;
                }
                seed_ptr = &loaded_seed;
            }
            return run_hunt(ctx, sp, islands, rounds, steps, save_path, seed_ptr);
        }
        return 0;
    }
}
