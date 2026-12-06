#include <metal_stdlib>
using namespace metal;

struct IslandState {
    ushort s_upper[16];
    uchar  p[16];
    uchar  q[16];
    uint   cur_energy;
    uint   cur_bad_cnt;
    uint   best_energy;
    uint   best_bad_cnt;
    ulong  rng_state;
    uint   pad[2];
};

struct QeccParams {
    uint r;
    uint k;
    uint max_w;
    uint num_xh;
    uint xh_offsets[7];
    uint num_tz;
    uint tz_offsets[6];
    uint steps_per_launch;
    uint batch_count;
};

static inline ulong xorshift64(thread ulong &s) {
    ulong x = s;
    x ^= (x << 13);
    x ^= (x >> 7);
    x ^= (x << 17);
    s = x;
    return x;
}

static inline void build_s_cols(
    thread const ushort *s_upper,
    thread const uchar *p,
    thread const uchar *q,
    uint r,
    thread ushort *s_cols)
{
    for (uint i = 0u; i < 16u; ++i) {
        s_cols[i] = 0u;
    }
    for (uint i = 0u; i < r; ++i) {
        if (((s_upper[i] >> i) & 1u) != 0u) {
            s_cols[i] |= (ushort)(1u << i);
        }
        uchar pi = p[i];
        uchar qi = q[i];
        ushort sui = s_upper[i];
        for (uint j = i + 1u; j < r; ++j) {
            uint val = ((uint)sui >> j) & 1u;
            uint par = popcount((uint)((pi & q[j]) ^ (qi & p[j]))) & 1u;
            if (val != 0u) {
                s_cols[j] |= (ushort)(1u << i);
            }
            if ((val ^ par) != 0u) {
                s_cols[i] |= (ushort)(1u << j);
            }
        }
    }
}

static inline uint eval_stdform_energy(
    thread const ushort *s_upper,
    thread const uchar *p,
    thread const uchar *q,
    device const ushort *xh_masks,
    device const uchar *tz_pairs,
    constant QeccParams &params,
    uint cutoff,
    thread uint &out_bad_cnt)
{
    uint r = params.r;
    uint k = params.k;
    uint max_w = params.max_w;

    ushort s_cols[16];
    build_s_cols(s_upper, p, q, r, s_cols);

    ushort base_zh[256];
    uint num_tz = params.num_tz;
    for (uint idx = 0u; idx < num_tz; ++idx) {
        uchar tz = tz_pairs[idx];
        uchar xt = tz >> 4;
        uchar zt = tz & 0x0Fu;
        ushort bz = 0u;
        for (uint i = 0u; i < r; ++i) {
            uint bit = popcount((uint)((xt & q[i]) ^ (zt & p[i]))) & 1u;
            if (bit != 0u) {
                bz |= (ushort)(1u << i);
            }
        }
        base_zh[idx] = bz;
    }

    uint energy = 0u;
    uint bad_cnt = 0u;
    uint max_wtz_cap = (k < max_w) ? k : max_w;

    for (uint wx = 0u; wx <= max_w; ++wx) {
        uint rem = max_w - wx;
        uint wtz_lim = (rem < max_wtz_cap) ? rem : max_wtz_cap;
        uint m_begin = params.xh_offsets[wx];
        uint m_end = params.xh_offsets[wx + 1u];

        for (uint m_idx = m_begin; m_idx < m_end; ++m_idx) {
            ushort xh = xh_masks[m_idx];
            ushort sVal = 0u;
            uchar pVal = 0u;
            uchar qVal = 0u;
            ushort tmp = xh;
            while (tmp != 0u) {
                uint i = (uint)ctz(tmp);
                tmp &= (ushort)(tmp - 1u);
                sVal ^= s_cols[i];
                pVal ^= p[i];
                qVal ^= q[i];
            }

            uint tz_begin = (wx == 0u) ? params.tz_offsets[1] : 0u;
            uint tz_end = params.tz_offsets[wtz_lim + 1u];
            uint wtz = (wx == 0u) ? 1u : 0u;
            uint next_tz_mark = params.tz_offsets[wtz + 1u];

            for (uint tz_idx = tz_begin; tz_idx < tz_end; ++tz_idx) {
                while (tz_idx >= next_tz_mark && wtz < wtz_lim) {
                    ++wtz;
                    next_tz_mark = params.tz_offsets[wtz + 1u];
                }
                uchar tz = tz_pairs[tz_idx];
                uchar xt = tz >> 4;
                uchar zt = tz & 0x0Fu;
                if (xt == pVal && zt == qVal) {
                    continue;
                }
                ushort zh = sVal ^ base_zh[tz_idx];
                uint tot_w = (uint)popcount((uint)(xh | zh)) + wtz;
                if (tot_w <= max_w) {
                    ++bad_cnt;
                    uint shift = 3u * (max_w - tot_w);
                    if (shift > 18u) {
                        shift = 18u;
                    }
                    energy += (1u << shift);
                    if (energy > cutoff) {
                        out_bad_cnt = bad_cnt;
                        return cutoff + 1u;
                    }
                }
            }
        }
    }

    out_bad_cnt = bad_cnt;
    return energy;
}

kernel void qecc_stdform_sa_island(
    device IslandState *state_buf [[buffer(0)]],
    device IslandState *best_buf [[buffer(1)]],
    device const ushort *xh_masks [[buffer(2)]],
    device const uchar *tz_pairs [[buffer(3)]],
    constant QeccParams &params [[buffer(4)]],
    uint gid [[thread_position_in_grid]])
{
    if (gid >= params.batch_count || params.r == 0u || params.r > 16u || params.k > 4u || params.max_w > 5u) {
        return;
    }

    IslandState st = state_buf[gid];
    IslandState bst = best_buf[gid];
    uint r = params.r;
    uint k = params.k;
    uchar k_mask = (uchar)((1u << k) - 1u);

    uint init_bad = 0u;
    uint cur_energy = eval_stdform_energy(
        st.s_upper, st.p, st.q, xh_masks, tz_pairs, params, 0xFFFFFFFFu, init_bad);
    st.cur_energy = cur_energy;
    st.cur_bad_cnt = init_bad;

    if (cur_energy < bst.best_energy) {
        bst = st;
        bst.best_energy = cur_energy;
        bst.best_bad_cnt = init_bad;
    }

    ulong rng = st.rng_state;
    if (rng == 0UL) {
        rng = 0xCAFEBABE12345678UL ^ (((ulong)gid + 1UL) * 0x9E3779B97F4A7C15UL);
    }

    uint tier = gid & 15u;
    uint slack = 0u;
    uint prob_mask = 0u;
    if (tier >= 4u && tier < 8u) {
        slack = 2u;
        prob_mask = 63u;
    } else if (tier >= 8u && tier < 12u) {
        slack = 6u;
        prob_mask = 31u;
    } else if (tier >= 12u) {
        slack = 16u;
        prob_mask = 15u;
    }

    uint steps = params.steps_per_launch;
    for (uint step = 0u; step < steps; ++step) {
        if (cur_energy == 0u) {
            break;
        }
        ulong r1 = xorshift64(rng);
        ulong r2 = xorshift64(rng);
        ulong r3 = xorshift64(rng);

        ushort bak_s[16];
        uchar bak_p[16];
        uchar bak_q[16];
        for (uint i = 0u; i < r; ++i) {
            bak_s[i] = st.s_upper[i];
            bak_p[i] = st.p[i];
            bak_q[i] = st.q[i];
        }

        uint op_sel = (uint)(r1 % 10UL);
        uint n_flips = (op_sel < 7u) ? 1u : ((op_sel < 9u) ? 2u : 0u);
        if (n_flips > 0u) {
            ulong rnd = r1 >> 4;
            for (uint f = 0u; f < n_flips; ++f) {
                uint kind = (uint)(rnd % 5UL);
                rnd = xorshift64(rng);
                if (kind == 0u && k > 0u) {
                    uint idx = (uint)(rnd % (ulong)r);
                    uint bit = (uint)((rnd >> 16) % (ulong)k);
                    st.p[idx] = (st.p[idx] ^ (uchar)(1u << bit)) & k_mask;
                } else if (kind == 1u && k > 0u) {
                    uint idx = (uint)(rnd % (ulong)r);
                    uint bit = (uint)((rnd >> 16) % (ulong)k);
                    st.q[idx] = (st.q[idx] ^ (uchar)(1u << bit)) & k_mask;
                } else {
                    uint a = (uint)(rnd % (ulong)r);
                    uint b = (uint)((rnd >> 16) % (ulong)r);
                    uint i = (a <= b) ? a : b;
                    uint j = (a <= b) ? b : a;
                    st.s_upper[i] ^= (ushort)(1u << j);
                }
            }
        } else {
            // Structured perturbation: swap two rows' (P, Q) or flip diagonal/row parity in S_upper
            uint idx1 = (uint)(r2 % (ulong)r);
            uint idx2 = (idx1 + 1u + (uint)((r2 >> 16) % (ulong)(r - 1u))) % r;
            if ((r2 & 1UL) == 0UL && k > 0u) {
                uchar tp = st.p[idx1];
                uchar tq = st.q[idx1];
                st.p[idx1] = st.p[idx2];
                st.q[idx1] = st.q[idx2];
                st.p[idx2] = tp;
                st.q[idx2] = tq;
            } else {
                st.s_upper[idx1] ^= (ushort)(1u << idx1);
                st.s_upper[idx2] ^= (ushort)(1u << idx2);
            }
        }

        uint cutoff = cur_energy + slack;
        if (cur_energy > 0xFFFFFFFFu - slack) {
            cutoff = 0xFFFFFFFFu;
        }
        uint n_bad = 0u;
        uint n_energy = eval_stdform_energy(
            st.s_upper, st.p, st.q, xh_masks, tz_pairs, params, cutoff, n_bad);

        bool accept = false;
        if (n_energy <= cur_energy) {
            accept = true;
        } else if (slack > 0u && n_energy <= cur_energy + slack) {
            accept = (((uint)r3 & prob_mask) == 0u);
        }

        if (accept) {
            cur_energy = n_energy;
            st.cur_energy = cur_energy;
            st.cur_bad_cnt = n_bad;
            if (cur_energy < bst.best_energy) {
                bst = st;
                bst.best_energy = cur_energy;
                bst.best_bad_cnt = n_bad;
            }
        } else {
            for (uint i = 0u; i < r; ++i) {
                st.s_upper[i] = bak_s[i];
                st.p[i] = bak_p[i];
                st.q[i] = bak_q[i];
            }
        }
    }

    st.rng_state = rng;
    bst.rng_state = rng;
    state_buf[gid] = st;
    best_buf[gid] = bst;
}
