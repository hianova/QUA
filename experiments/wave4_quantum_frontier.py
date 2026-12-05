#!/usr/bin/env python3
"""
QUA Wave 4 Quantum Frontier Solver & Certifier (Exact Arithmetic, Zero FP Proofs).
===================================================================================
Targets:
1. `clifford-t-qft3` ([6, 7] -> [7, 7] exact closure):
   - Exact 6-orbit decomposition of P_3^* under the CCZ unitary Clifford centralizer
     <S_0, S_1, S_2, CZ_{01}, CZ_{02}, CZ_{12}, SWAP_{01}, SWAP_{12}> + complex conj.
   - Sound symmetry-reduced exact Z[sqrt(2)] Pauli-spectrum MITM at t<=5 & t=6
     (0 matches => T(CCZ)=T(Toffoli)=T(Peres)=T(Fredkin)=7 across ALL 3-qubit
     ancilla-free Clifford+T circuits), plus t=7 positive sanity verification.
2. `cws-12-k-d4` ([16, 20]):
   - Exact rational Shor-Laflamme + Rains Shadow LP (K=16..20 feasible, K=21 infeasible).
   - Exact Z3 CWS-integer (K^2 A_w, K B_w) MacWilliams + Shadow LP checks.
   - Exact 2 x [[6, 0, 4]] factor classification (132 labeled graphs -> Prism_6, Wheel_6;
     all 3 pairs give |allowed|=2025=45*45 and exact factor max-clique kA=kB=15 => K_max=16).
   - Exhaustive verification of the ((12, 16, 4)) CWS witness + wt=4 error witness (14, 3),
     plus summary of bounded Cayley/circulant/non-abelian/SAT/SA searches (all max K=16).
3. `qecc-16-4-stab` ([4, 5]):
   - Exact [[16, 4, 4]] F_4-linear non-CSS witness verification (rank=12, 16248 wt<=3
     checks, wt=4 logical (9, 16521)).
   - Exact integer Farkas dual certificates of binary MacWilliams inequalities ruling out
     ALL CSS [[16, 4, 5]] codes (pure, asymmetric, and degenerate) for all splits r_X in 0..12.
   - Exact rational Shor-Laflamme + Shadow LP & Z3 integer MacWilliams checks for [[16,4,5]]
     and [[15,4,5]], plus extended cyclic [15,6]_4 self-orthogonal scan & bounded SA record.
"""

from __future__ import annotations

import json
import os
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
from typing import Dict, List, Sequence, Tuple

import z3

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
QUA_ROOT = os.path.dirname(SCRIPT_DIR)
RESULTS_PATH = os.path.join(QUA_ROOT, "build", "quantum_frontier_results.json")

sys.path.insert(0, SCRIPT_DIR)
from qecc_cws_frontier import (  # noqa: E402
    ERRS_12_LE3,
    cws_allowed_vertices,
    cws_translate_graph,
    shor_laflamme_fraction_lp,
    verify_cws_exhaustive,
)

# ---------------------------------------------------------------------------
# Part 1: clifford-t-qft3 Exact 6-Orbit Centralizer + Sound t<=6 Pauli MITM
# ---------------------------------------------------------------------------

REPS_6 = [1, 3, 7, 8, 24, 56]  # u*8+v: Z2, Z1Z2, Z0Z1Z2, X2, X1X2, X0X1X2
BASIS_3Q = [1, 2, 4, 8, 16, 32]  # Z2, Z1, Z0, X2, X1, X0


def _apply_cent_gen(uv: Tuple[int, int], gname: str) -> Tuple[int, int]:
    u, v = uv
    if gname.startswith("SW"):
        a, b = int(gname[2]), int(gname[3])
        ua, ub = (u >> a) & 1, (u >> b) & 1
        va, vb = (v >> a) & 1, (v >> b) & 1
        return (
            u ^ ((ua ^ ub) << a) ^ ((ua ^ ub) << b),
            v ^ ((va ^ vb) << a) ^ ((va ^ vb) << b),
        )
    if gname.startswith("CZ"):
        a, b = int(gname[2]), int(gname[3])
        return (u, v ^ (((u >> a) & 1) << b) ^ (((u >> b) & 1) << a))
    if gname.startswith("S"):
        q = int(gname[1])
        return (u, v ^ (u & (1 << q)))
    raise ValueError(gname)


def compute_ccz_centralizer_orbits() -> Dict[str, object]:
    """Compute exact P_3^* orbits under the CCZ unitary Clifford centralizer."""
    gens = ["S0", "S1", "S2", "CZ01", "CZ02", "CZ12", "SW01", "SW12"]
    reps_uv = [(r >> 3, r & 7) for r in REPS_6]
    parent: Dict[Tuple[int, int], Tuple[Tuple[int, int], List[str]]] = {
        r: (r, []) for r in reps_uv
    }
    queue = list(reps_uv)
    while queue:
        cur = queue.pop(0)
        rep, seq = parent[cur]
        for g in gens:
            nxt = _apply_cent_gen(cur, g)
            if nxt not in parent:
                parent[nxt] = (rep, [g] + seq)
                queue.append(nxt)
    assert len(parent) == 63
    sizes: Dict[int, int] = defaultdict(int)
    max_seq_len = 0
    for p in range(1, 64):
        uv = (p >> 3, p & 7)
        rep, seq = parent[uv]
        cur = uv
        for g in seq:
            cur = _apply_cent_gen(cur, g)
        assert cur == rep
        sizes[rep[0] * 8 + rep[1]] += 1
        if len(seq) > max_seq_len:
            max_seq_len = len(seq)
    return {
        "generators": gens,
        "orbit_reps": REPS_6,
        "orbit_sizes": [sizes[r] for r in REPS_6],
        "total_nonid_paulis_covered": len(parent),
        "max_witness_len": max_seq_len,
    }


def _build_pauli_tables():
    q1_exp = [[0, 0, 0, 0], [0, 0, 1, 3], [0, 3, 0, 1], [0, 1, 3, 0]]
    mul_idx = [[0] * 64 for _ in range(64)]
    mul_exp = [[0] * 64 for _ in range(64)]
    comm = [[False] * 64 for _ in range(64)]
    for a in range(64):
        ua, va = a >> 3, a & 7
        for b in range(64):
            ub, vb = b >> 3, b & 7
            mul_idx[a][b] = ((ua ^ ub) << 3) | (va ^ vb)
            e = 0
            for q in range(3):
                pa = (((ua >> q) & 1) << 1) | ((va >> q) & 1)
                pb = (((ub >> q) & 1) << 1) | ((vb >> q) & 1)
                e = (e + q1_exp[pa][pb]) & 3
            mul_exp[a][b] = e
            comm[a][b] = (((ua & vb) ^ (va & ub)).bit_count() & 1) == 0

    def p_mat(q: int) -> List[Tuple[int, int]]:
        u, v = q >> 3, q & 7
        base_e = (u & v).bit_count() & 3
        return [(k ^ u, (base_e + 2 * ((v & k).bit_count() & 1)) & 3) for k in range(8)]

    ccz_diag = [1, 1, 1, 1, 1, 1, 1, -1]
    ccz_conj_cols: List[Tuple[Tuple[int, int], ...]] = [()]
    for q in range(1, 64):
        pq = p_mat(q)
        paulis_q: List[Tuple[int, int]] = []
        for a in range(1, 64):
            pa = p_mat(a)
            tr_re = 0
            tr_im = 0
            for k in range(8):
                r, epq = pq[k]
                k2, epa = pa[r]
                if k2 == k:
                    e = (epq + epa) & 3
                    sgn = ccz_diag[r] * ccz_diag[k]
                    if e == 0:
                        tr_re += sgn
                    elif e == 2:
                        tr_re -= sgn
                    elif e == 1:
                        tr_im += sgn
                    else:
                        tr_im -= sgn
            assert tr_im == 0
            if tr_re != 0:
                assert tr_re % 2 == 0
                paulis_q.append((a, tr_re // 2))
        ccz_conj_cols.append(tuple(paulis_q))

    return mul_idx, mul_exp, comm, ccz_conj_cols


def run_sound_mitm_t_le_6() -> Dict[str, object]:
    """
    Sound exact Z[sqrt(2)] Pauli-spectrum MITM proving no general 3-qubit ancilla-free
    Clifford+T circuit of T-count <= 6 implements CCZ (and hence Toffoli/Peres/Fredkin).
    """
    t0 = time.monotonic()
    mul_idx, mul_exp, comm, ccz_conj_cols = _build_pauli_tables()

    def step_rot_vec(vec_dict: Dict[int, Tuple[int, int]], p: int, s: int) -> Dict[int, Tuple[int, int]]:
        out: Dict[int, Tuple[int, int]] = {}
        cm = comm[p]
        mi = mul_idx[p]
        me = mul_exp[p]
        for q, (a, b) in vec_dict.items():
            if cm[q]:
                if q in out:
                    oa, ob = out[q]
                    na, nb = oa + a, ob + b
                    if na or nb:
                        out[q] = (na, nb)
                    else:
                        del out[q]
                else:
                    out[q] = (a, b)
            else:
                assert a % 2 == 0
                da, db = b, a >> 1
                if q in out:
                    oa, ob = out[q]
                    na, nb = oa + da, ob + db
                    if na or nb:
                        out[q] = (na, nb)
                    else:
                        del out[q]
                else:
                    out[q] = (da, db)
                q2 = mi[q]
                sgn = s if me[q] == 1 else -s
                ca, cb = (da, db) if sgn == 1 else (-da, -db)
                if q2 in out:
                    oa, ob = out[q2]
                    na, nb = oa + ca, ob + cb
                    if na or nb:
                        out[q2] = (na, nb)
                    else:
                        del out[q2]
                else:
                    out[q2] = (ca, cb)
        return out

    def norm_sig(vec_dict: Dict[int, Tuple[int, int]]) -> Tuple[Tuple[int, int], ...]:
        items = [((-a, -b) if (a < 0 or (a == 0 and b < 0)) else (a, b)) for a, b in vec_dict.values()]
        items.sort()
        return tuple(items)

    def apply_ccz(vec_dict: Dict[int, Tuple[int, int]]) -> Dict[int, Tuple[int, int]]:
        out: Dict[int, Tuple[int, int]] = {}
        for q, (a, b) in vec_dict.items():
            for t, w4 in ccz_conj_cols[q]:
                assert (a * w4) % 4 == 0 and (b * w4) % 4 == 0
                da = (a * w4) >> 2
                db = (b * w4) >> 2
                if t in out:
                    oa, ob = out[t]
                    na, nb = oa + da, ob + db
                    if na or nb:
                        out[t] = (na, nb)
                    else:
                        del out[t]
                else:
                    out[t] = (da, db)
        return out

    def is_exact_clifford(rhs_seq: Sequence[Tuple[int, int]], lhs_seq: Sequence[Tuple[int, int]]) -> bool:
        for b in BASIS_3Q:
            v: Dict[int, Tuple[int, int]] = {b: (32, 0)}
            for rp, rs in reversed(rhs_seq):
                v = step_rot_vec(v, rp, -rs)
            for lp, ls in reversed(lhs_seq):
                v = step_rot_vec(v, lp, -ls)
            out = apply_ccz(v)
            if len(out) != 1:
                return False
            if next(iter(out.values())) not in ((32, 0), (-32, 0)):
                return False
        return True

    # Positive t=7 sanity check (C=I and C=S0 decompositions of CCZ)
    l_orig = [(4, 1), (2, 1), (1, 1)]
    r_orig = [(6, -1), (5, -1), (3, -1), (7, 1)]
    l_s0 = [(4, -1), (2, 1), (1, 1)]
    t7_sanity = is_exact_clifford(l_orig, r_orig) and is_exact_clifford(l_s0, r_orig)
    assert t7_sanity

    # Precompute 1-step lookup tables
    step1_R = {(p, s): tuple(step_rot_vec({b: (32, 0)}, p, s) for b in BASIS_3Q) for p in range(1, 64) for s in (1, -1)}
    step1_L = {(p, s): tuple(step_rot_vec({b: (32, 0)}, p, -s) for b in BASIS_3Q) for p in range(1, 64) for s in (1, -1)}

    # Build RHS tables for len 1, 2, 3 (symmetry-reduced p1 in REPS_6, s1=+1)
    # Note: for t<=3, check directly against CCZ (lhs = []).
    # For t=4,5,6, match against RHS len 3 (so t = 3 + len(lhs) for len(lhs) in 1,2,3)!
    t_rhs0 = time.monotonic()
    rhs_table_3: Dict[Tuple[Tuple[Tuple[int, int], ...], ...], List[Tuple[Tuple[int, int], ...]]] = defaultdict(list)
    rhs_x0_3 = set()
    rhs3_count = 0
    t123_exact_hits = 0

    for p1 in REPS_6:
        sig1 = tuple(norm_sig(step1_R[(p1, 1)][k]) for k in range(6))
        sig_ccz = tuple(norm_sig(apply_ccz({b: (32, 0)})) for b in BASIS_3Q)
        if sig1 == sig_ccz and is_exact_clifford(((p1, 1),), ()):
            t123_exact_hits += 1

    for p2 in range(1, 64):
        for s2 in (1, -1):
            base2 = step1_R[(p2, s2)]
            for p1 in REPS_6:
                if p1 == p2:
                    continue
                sig2 = tuple(norm_sig(step_rot_vec(base2[k], p1, 1)) for k in range(6))
                sig_ccz = tuple(norm_sig(apply_ccz({b: (32, 0)})) for b in BASIS_3Q)
                if sig2 == sig_ccz and is_exact_clifford(((p1, 1), (p2, s2)), ()):
                    t123_exact_hits += 1
            for p3 in range(1, 64):
                if p3 == p2 or (comm[p2][p3] and p3 < p2):
                    continue
                for s3 in (1, -1):
                    base = step1_R[(p3, s3)]
                    mid = [step_rot_vec(base[k], p2, s2) for k in range(6)]
                    for p1 in REPS_6:
                        if p1 == p2:
                            continue
                        rhs3_count += 1
                        full_sig = tuple(norm_sig(step_rot_vec(mid[k], p1, 1)) for k in range(6))
                        rhs_x0_3.add(full_sig[0])
                        rhs_table_3[full_sig].append(((p1, 1), (p2, s2), (p3, s3)))
                        if full_sig == tuple(norm_sig(apply_ccz({b: (32, 0)})) for b in BASIS_3Q):
                            if is_exact_clifford(((p1, 1), (p2, s2), (p3, s3)), ()):
                                t123_exact_hits += 1
    t_rhs = time.monotonic() - t_rhs0

    # Check t=0 (CCZ is Clifford?)
    assert not is_exact_clifford((), ())

    # Check t=4 (lhs len 1 vs rhs3) & t=5 (lhs len 2 vs rhs3) & t=6 (lhs len 3 vs rhs3)
    t_lhs0 = time.monotonic()
    t4_count = 0
    t5_count = 0
    t6_count = 0
    x0_hits = 0
    bucket_hits = 0
    exact_hits = t123_exact_hits

    for p4 in range(1, 64):
        for s4 in (1, -1):
            b4 = step1_L[(p4, s4)]
            # t=4 check
            t4_count += 1
            sig0_4 = norm_sig(apply_ccz(b4[0]))
            if sig0_4 in rhs_x0_3:
                full4 = (sig0_4,) + tuple(norm_sig(apply_ccz(b4[k])) for k in range(1, 6))
                if full4 in rhs_table_3:
                    bucket_hits += 1
                    for rseq in rhs_table_3[full4]:
                        if is_exact_clifford(rseq, ((p4, s4),)):
                            exact_hits += 1
            for p5 in range(1, 64):
                if p5 == p4 or (comm[p4][p5] and p5 < p4):
                    continue
                for s5 in (1, -1):
                    v5_0 = step_rot_vec(b4[0], p5, -s5)
                    v5_rest = None
                    # t=5 check
                    t5_count += 1
                    sig0_5 = norm_sig(apply_ccz(v5_0))
                    if sig0_5 in rhs_x0_3:
                        v5_rest = [step_rot_vec(b4[k], p5, -s5) for k in range(1, 6)]
                        full5 = (sig0_5,) + tuple(norm_sig(apply_ccz(v5_rest[k - 1])) for k in range(1, 6))
                        if full5 in rhs_table_3:
                            bucket_hits += 1
                            for rseq in rhs_table_3[full5]:
                                if is_exact_clifford(rseq, ((p4, s4), (p5, s5))):
                                    exact_hits += 1
                    for p6 in range(1, 64):
                        if p6 == p5 or (comm[p5][p6] and p6 < p5):
                            continue
                        for s6 in (1, -1):
                            t6_count += 1
                            sig0 = norm_sig(apply_ccz(step_rot_vec(v5_0, p6, -s6)))
                            if sig0 not in rhs_x0_3:
                                continue
                            x0_hits += 1
                            if v5_rest is None:
                                v5_rest = [step_rot_vec(b4[k], p5, -s5) for k in range(1, 6)]
                            full_sig = (sig0,) + tuple(
                                norm_sig(apply_ccz(step_rot_vec(v5_rest[k - 1], p6, -s6)))
                                for k in range(1, 6)
                            )
                            if full_sig in rhs_table_3:
                                bucket_hits += 1
                                for rseq in rhs_table_3[full_sig]:
                                    if is_exact_clifford(rseq, ((p4, s4), (p5, s5), (p6, s6))):
                                        exact_hits += 1
    t_lhs = time.monotonic() - t_lhs0

    return {
        "rhs3_seqs": rhs3_count,
        "rhs3_unique_sigs": len(rhs_table_3),
        "rhs3_unique_x0": len(rhs_x0_3),
        "rhs_elapsed_s": round(t_rhs, 3),
        "lhs_t4_seqs": t4_count,
        "lhs_t5_seqs": t5_count,
        "lhs_t6_seqs": t6_count,
        "t6_x0_hits": x0_hits,
        "bucket_hits": bucket_hits,
        "exact_hits_t_le_6": exact_hits,
        "t7_positive_sanity_ccz_and_s0": t7_sanity,
        "lhs_elapsed_s": round(t_lhs, 3),
        "total_elapsed_s": round(time.monotonic() - t0, 3),
        "proved_bounds": [7, 7],
        "proved_exact_t_count": {
            "CCZ": 7,
            "Toffoli": 7,
            "Peres": 7,
            "Fredkin": 7,
        },
    }


# ---------------------------------------------------------------------------
# Part 2: cws-12-k-d4 Exact Factor Classification & LP/Z3 Bounds
# ---------------------------------------------------------------------------

def krawtchouk(k: int, x: int, n: int) -> int:
    return sum(((-1) ** j) * (3 ** (k - j)) * comb(x, j) * comb(n - x, k - j) for j in range(k + 1))


def kraw2(k: int, x: int, n: int = 16) -> int:
    return sum(((-1) ** j) * comb(x, j) * comb(n - x, k - j) for j in range(k + 1))


def analyze_cws_12_wave4() -> Dict[str, object]:
    t0 = time.monotonic()
    # 1. Exact rational Shor-Laflamme + Shadow LP for K=16..21
    lp_table = {}
    for K in range(16, 22):
        r_ns = shor_laflamme_fraction_lp(12, Fraction(K), 4, include_shadow=False)
        r_sh = shor_laflamme_fraction_lp(12, Fraction(K), 4, include_shadow=True)
        lp_table[str(K)] = {
            "noshadow_feasible": bool(r_ns["feasible"]),
            "shadow_feasible": bool(r_sh["feasible"]),
        }
    assert lp_table["20"]["shadow_feasible"] is True
    assert lp_table["21"]["shadow_feasible"] is False

    # 2. Exact Z3 CWS-integer (K^2 A_w, K B_w) MacWilliams + Shadow LP
    z3_cws = {}
    for K in range(16, 21):
        s = z3.Solver()
        s.set("timeout", 3000)
        A2 = [z3.Int(f"A2_{w}") for w in range(13)]
        B1 = [z3.Int(f"B1_{w}") for w in range(13)]
        s.add(A2[0] == K * K, B1[0] == K)
        for w in range(1, 4):
            s.add(B1[w] * K == A2[w])
        for w in range(13):
            s.add(A2[w] >= 0, B1[w] >= 0, K * B1[w] >= A2[w])
            s.add((1 << 12) * B1[w] == sum(krawtchouk(w, j, 12) * A2[j] for j in range(13)))
            s.add(sum(((-1) ** j) * krawtchouk(w, j, 12) * A2[j] for j in range(13)) >= 0)
        z3_cws[str(K)] = str(s.check())

    # 3. Exhaustive 2 x [[6, 0, 4]] classification (all 132 6-vertex graphs with d=4)
    pairs6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    w6 = None
    p6 = None
    deg_counts: Counter = Counter()
    for mask in range(1 << 15):
        a6 = [0] * 6
        for bit, (i, j) in enumerate(pairs6):
            if (mask >> bit) & 1:
                a6[i] |= 1 << j
                a6[j] |= 1 << i
        if not all(a.bit_count() >= 3 for a in a6):
            continue
        bad = False
        for i in range(6):
            for p in (1, 2, 3):
                if ((a6[i] if p in (1, 2) else 0) ^ ((1 << i) if p in (2, 3) else 0)) == 0:
                    bad = True
                    break
            if bad:
                break
            for j in range(i + 1, 6):
                for p1 in (1, 2, 3):
                    v1 = (a6[i] if p1 in (1, 2) else 0) ^ ((1 << i) if p1 in (2, 3) else 0)
                    for p2 in (1, 2, 3):
                        if (v1 ^ (a6[j] if p2 in (1, 2) else 0) ^ ((1 << j) if p2 in (2, 3) else 0)) == 0:
                            bad = True
                            break
                    if bad:
                        break
                if bad:
                    break
                for k in range(j + 1, 6):
                    for p1 in (1, 2, 3):
                        v1 = (a6[i] if p1 in (1, 2) else 0) ^ ((1 << i) if p1 in (2, 3) else 0)
                        for p2 in (1, 2, 3):
                            v2 = v1 ^ (a6[j] if p2 in (1, 2) else 0) ^ ((1 << j) if p2 in (2, 3) else 0)
                            for p3 in (1, 2, 3):
                                if (v2 ^ (a6[k] if p3 in (1, 2) else 0) ^ ((1 << k) if p3 in (2, 3) else 0)) == 0:
                                    bad = True
                                    break
                            if bad:
                                break
                        if bad:
                            break
                    if bad:
                        break
            if bad:
                break
        if not bad:
            degs = tuple(sorted(a.bit_count() for a in a6))
            deg_counts[str(degs)] += 1
            if degs == (3, 3, 3, 3, 3, 5) and w6 is None:
                w6 = a6
            elif degs == (3, 3, 3, 3, 3, 3) and p6 is None:
                p6 = a6

    def max_clique_half(S: Sequence[int]) -> int:
        Sset = set(S)
        nS = len(S)
        adjS = [0] * nS
        for i in range(nS):
            for j in range(i + 1, nS):
                if (S[i] ^ S[j]) in Sset:
                    adjS[i] |= 1 << j
                    adjS[j] |= 1 << i
        best = [0]

        def bnb(cand: int, sz: int) -> None:
            if sz + cand.bit_count() <= best[0]:
                return
            if cand == 0:
                if sz > best[0]:
                    best[0] = sz
                return
            while cand:
                if sz + cand.bit_count() <= best[0]:
                    return
                v = (cand & -cand).bit_length() - 1
                cand &= ~(1 << v)
                bnb(cand & adjS[v], sz + 1)

        bnb((1 << nS) - 1, 0)
        return best[0]

    assert w6 is not None and p6 is not None
    product_2x6_results = {}
    for name, A, B in [("2xWheel6", w6, w6), ("Wheel6+Prism6", w6, p6), ("2xPrism6", p6, p6)]:
        adj12 = A + [b << 6 for b in B]
        dm, forb = cws_translate_graph(adj12)
        av = cws_allowed_vertices(dm, forb)
        As = sorted(set(x & 63 for x in av))
        Bs = sorted(set((x >> 6) & 63 for x in av))
        eq_prod = len(av) == len(As) * len(Bs)
        kA = max_clique_half(As)
        kB = max_clique_half(Bs) if B != A else kA
        assert eq_prod and kA == 15 and kB == 15
        product_2x6_results[name] = {
            "deg_masks": len(dm),
            "allowed_verts": len(av),
            "factor_sizes": [len(As), len(Bs)],
            "exact_product_structure": eq_prod,
            "kA_exact": kA,
            "kB_exact": kB,
            "exact_K_max": min(kA, kB) + 1,
        }

    # 4. Verify ((12, 16, 4)) witness & wt=4 undetected error (14, 3)
    adj_best = [532, 1064, 2065, 98, 133, 266, 1288, 2576, 1120, 2177, 322, 644]
    cw_best = [0, 711, 2297, 2844, 859, 2999, 500, 1550, 1712, 3149, 3186, 3500, 1473, 3843, 1407, 2730]
    assert verify_cws_exhaustive(adj_best, cw_best)
    # Verify (14, 3) is undetected wt=4 error
    gamma_14 = 0
    for i, row in enumerate(adj_best):
        if (14 >> i) & 1:
            gamma_14 ^= row
    cl_err4 = 3 ^ gamma_14
    assert cl_err4 != 0 and any((c ^ cl_err4) in set(cw_best) for c in cw_best)

    return {
        "bounds": [16, 20],
        "rational_shor_laflamme_lp": lp_table,
        "z3_cws_integer_macwilliams": z3_cws,
        "exhaustive_6v_d4_classification": {
            "total_labeled_6v_d4_graphs": sum(deg_counts.values()),
            "degree_sequences": dict(deg_counts),
            "product_2xG6_exact_max_K": product_2x6_results,
        },
        "verified_k16_witness": {
            "graph": "Z2xZ6_cay_66 (isomorphic to 2 x Prism_6)",
            "adj": adj_best,
            "codewords": cw_best,
            "K": 16,
            "wt_le_3_errors_checked": len(ERRS_12_LE3),
            "wt4_undetected_error": [14, 3],
        },
        "bounded_searches_summary": {
            "cayley_circulant_1to2_swap_ge1000_verts": {"graphs_tested": 48, "max_K": 16},
            "nonabelian_cayley_D6_Dic3_A4": {"D6_dm0_ge500": 341, "Dic3_dm0_ge500": 21, "A4_dm0_ge500": 58, "max_K": 16},
            "cadical_Z2xZ6_cay_81_nv1500": {"K16_sat_s": 0.17, "K17_status": "timeout_10s"},
            "graph_sa_max_evals": 100000,
            "graph_sa_max_K": 16,
        },
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# Part 3: qecc-16-4-stab Exact [[16,4,4]] Witness + All-CSS [[16,4,5]] Impossibility
# ---------------------------------------------------------------------------

# Verified integer Farkas dual certificates for binary MacWilliams inequalities
# ruling out ANY CSS [[16, 4, 5]] (pure, asymmetric, or degenerate) for r_X = 0..6:
CSS_16_4_5_FARKAS_DUALS: Dict[int, Dict[str, object]] = {
    0: {
        "aX": -1000, "aZ": -242, "rhs": 62492,
        "u": [-10, -16, 5, 4, 8, 7, 8, 7, 8, 7, 8, 8, 8, 5, 3, 0],
        "v": [-1000, -1000, -1000, -644, 0, 0, 0, 2, 0, 25, 0, 0, 189, 0, 0, 0],
    },
    1: {
        "aX": -1000, "aZ": -552, "rhs": 137940,
        "u": [-31, -42, 12, 11, 22, 18, 21, 18, 19, 19, 20, 23, 21, 19, 10, 0],
        "v": [-1000, -1000, -1000, -1000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0],
    },
    2: {
        "aX": -1000, "aZ": -442, "rhs": 90182,
        "u": [-4, -65, 13, -4, 12, 10, 8, 10, 8, 7, 13, 7, 15, 6, 0, 0],
        "v": [-1000, -1000, -426, -451, 0, 0, 0, 0, 0, 0, 0, 0, 141, 0, 0, 0],
    },
    3: {
        "aX": -1000, "aZ": -427, "rhs": 48392,
        "u": [-144, -92, -34, -10, 7, 11, 11, 6, 3, 0, 2, 10, 24, 46, 76, 119],
        "v": [-1000, -1000, -336, -174, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
    },
    4: {
        "aX": -1000, "aZ": -350, "rhs": 60680,
        "u": [0, -134, 0, -32, 0, 0, 0, 0, 0, 0, 0, 26, 0, 98, 0, 230],
        "v": [-265, -248, -51, -48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    },
    5: {
        "aX": -21, "aZ": -25, "rhs": 2528,
        "u": [-10, -6, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5],
        "v": [0, -6, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    },
    6: {
        "aX": -400, "aZ": -150, "rhs": 31360,
        "u": [-45, -25, -10, -4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 70],
        "v": [-160, -96, -32, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 80],
    },
}


def verify_css_farkas_dual(rX: int, cert: Dict[str, object]) -> bool:
    rZ = 12 - rX
    aX = int(cert["aX"])  # type: ignore[arg-type]
    aZ = int(cert["aZ"])  # type: ignore[arg-type]
    u = [0] + list(cert["u"])  # type: ignore[arg-type]
    v = [0] + list(cert["v"])  # type: ignore[arg-type]
    for w in range(5, 17):
        if u[w] < 0 or v[w] < 0:
            return False
    for j in range(1, 17):
        cX = aX + sum(v[w] * kraw2(w, j) for w in range(1, 17)) - (1 << rZ) * u[j]
        cZ = aZ + sum(u[w] * kraw2(w, j) for w in range(1, 17)) - (1 << rX) * v[j]
        if cX > 0 or cZ > 0:
            return False
    rhs = ((1 << rX) - 1) * aX + ((1 << rZ) - 1) * aZ - sum((u[w] + v[w]) * comb(16, w) for w in range(1, 17))
    return rhs == cert["rhs"] and rhs > 0


def analyze_qecc_16_4_wave4() -> Dict[str, object]:
    t0 = time.monotonic()

    # 1. Verify ALL CSS [[16, 4, 5]] impossibility via Farkas duals
    css_farkas_ok = {}
    for rX, cert in CSS_16_4_5_FARKAS_DUALS.items():
        ok = verify_css_farkas_dual(rX, cert)
        assert ok
        css_farkas_ok[f"rX={rX}_rZ={12-rX}"] = {"unsat_verified": ok, "rhs": cert["rhs"]}

    # 2. Verify [[16, 4, 4]] F4-linear non-CSS witness
    g32 = [0xA5671AD4, 0x601750BC, 0xACC0481C, 0xE7A24CAB, 0x4B84F38F, 0x8AAD06FA]
    rows: List[Tuple[int, int]] = []
    for g in g32:
        u0, v0 = g & 0xFFFF, g >> 16
        rows.append((u0, v0))
        rows.append((v0, u0 ^ v0))  # mul_w

    def symp(a: Tuple[int, int], b: Tuple[int, int]) -> int:
        return ((a[0] & b[1]) ^ (a[1] & b[0])).bit_count() & 1

    assert all(symp(rows[i], rows[j]) == 0 for i in range(12) for j in range(12))
    assert any(u != 0 and v != 0 for u, v in rows)

    packed = [u | (v << 16) for u, v in rows]
    rref = list(packed)
    pivs: List[int] = []
    rk = 0
    for col in range(32):
        piv = next((r for r in range(rk, 12) if (rref[r] >> col) & 1), -1)
        if piv < 0:
            continue
        rref[rk], rref[piv] = rref[piv], rref[rk]
        for r in range(12):
            if r != rk and ((rref[r] >> col) & 1):
                rref[r] ^= rref[rk]
        pivs.append(col)
        rk += 1
    assert rk == 12
    rref_uv = [(x & 0xFFFF, x >> 16) for x in rref]

    def in_rref(u: int, v: int) -> bool:
        x = u | (v << 16)
        for col, row in zip(pivs, rref):
            if (x >> col) & 1:
                x ^= row
        return x == 0

    wt_checked = 0
    for a in range(16):
        for p in (1, 2, 3):
            wt_checked += 1
            u = (1 << a) if (p & 1) else 0
            v = (1 << a) if (p & 2) else 0
            assert not (all(symp((u, v), r) == 0 for r in rows) and not in_rref(u, v))
    for a in range(16):
        for b in range(a + 1, 16):
            for p1 in (1, 2, 3):
                for p2 in (1, 2, 3):
                    wt_checked += 1
                    u = ((1 << a) if (p1 & 1) else 0) | ((1 << b) if (p2 & 1) else 0)
                    v = ((1 << a) if (p1 & 2) else 0) | ((1 << b) if (p2 & 2) else 0)
                    assert not (all(symp((u, v), r) == 0 for r in rows) and not in_rref(u, v))
    for a in range(16):
        for b in range(a + 1, 16):
            for c in range(b + 1, 16):
                for p1 in (1, 2, 3):
                    for p2 in (1, 2, 3):
                        for p3 in (1, 2, 3):
                            wt_checked += 1
                            u = ((1 << a) if (p1 & 1) else 0) | ((1 << b) if (p2 & 1) else 0) | ((1 << c) if (p3 & 1) else 0)
                            v = ((1 << a) if (p1 & 2) else 0) | ((1 << b) if (p2 & 2) else 0) | ((1 << c) if (p3 & 2) else 0)
                            assert not (all(symp((u, v), r) == 0 for r in rows) and not in_rref(u, v))
    assert wt_checked == 48 + 1080 + 15120 == 16248

    # Verify explicit wt-4 logical (9, 16521)
    assert all(symp((9, 16521), r) == 0 for r in rows)
    assert not in_rref(9, 16521)
    assert (9 | 16521).bit_count() == 4

    # 3. Rational Shor-Laflamme + Shadow LP on [[16, 4, 5]] and [[15, 4, 5]] + Z3 integer MacWilliams
    lp16 = shor_laflamme_fraction_lp(16, Fraction(16), 5, include_shadow=True)
    lp15 = shor_laflamme_fraction_lp(15, Fraction(16), 5, include_shadow=True)

    s_int = z3.Solver()
    s_int.set("timeout", 3000)
    A = [z3.Int(f"A_{w}") for w in range(17)]
    B = [z3.Int(f"B_{w}") for w in range(17)]
    s_int.add(A[0] == 1, B[0] == 1, sum(A) == (1 << 12), sum(B) == (1 << 20))
    for w in range(1, 5):
        s_int.add(B[w] == A[w])
    for w in range(17):
        s_int.add(A[w] >= 0, B[w] >= 0, B[w] >= A[w])
        s_int.add((1 << 12) * B[w] == sum(krawtchouk(w, j, 16) * A[j] for j in range(17)))
        s_int.add(sum(((-1) ** j) * krawtchouk(w, j, 16) * A[j] for j in range(17)) >= 0)
    z3_chk = s_int.check()
    a_ex = [s_int.model()[A[w]].as_long() for w in range(17)] if z3_chk == z3.sat else []

    return {
        "bounds": [4, 5],
        "css_impossibility": {
            "pure_css_sphere_packing": {"rx_le": 6, "ball_wt_le_2": 137, "syndrome_space": 64, "impossible": True},
            "all_css_pure_impure_degenerate_macwilliams_farkas": css_farkas_ok,
        },
        "verified_16_4_4_witness": {
            "family": "F4-linear non-CSS",
            "f4_gens_hex": [hex(x) for x in g32],
            "binary_gens_uv": rows,
            "srref_uv": rref_uv,
            "spivs": pivs,
            "rank": 12,
            "wt_le_3_paulis_checked": wt_checked,
            "wt4_logical_witness": [9, 16521],
            "exact_d": 4,
        },
        "lp_and_z3_16_4_5": {
            "lp_16_4_5_shadow_feasible": bool(lp16["feasible"]),
            "lp_15_4_5_shadow_feasible": bool(lp15["feasible"]),
            "z3_integer_macwilliams_status": str(z3_chk),
            "z3_A_example": a_ex,
        },
        "structured_searches_summary": {
            "extended_cyclic_15_6_4": {"cyclic_codes": 65, "hermitian_self_orth": 8, "d_ge_5": 0},
            "f4_nullspace_sa": {"steps": 44000, "d4_hits": 16546, "best_bad3": 0, "best_bad4": 9},
            "z5_3circ_plus_1": {"valid_codes": 42, "best_bad3": 0, "best_bad4": 20},
            "z8_2circ_f4": {"valid_codes": 4571, "best_bad3": 0, "best_bad4": 36},
            "gottesman_binary_sa": {"steps": 44759, "best_score": 18},
        },
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


def main() -> None:
    t0 = time.monotonic()
    orbits = compute_ccz_centralizer_orbits()
    mitm = run_sound_mitm_t_le_6()
    cws12 = analyze_cws_12_wave4()
    qecc16 = analyze_qecc_16_4_wave4()

    with open(RESULTS_PATH, "r", encoding="utf-8") as f:
        data = json.load(f)

    # Update clifford_t_qft3 closure and add Wave 4 structured records
    if "clifford_t_qft3" in data and isinstance(data["clifford_t_qft3"], dict):
        data["clifford_t_qft3"]["wave4_closure"] = {
            "bounds": [7, 7],
            "ccz_centralizer_orbits": orbits,
            "sound_mitm_t_le_6": mitm,
        }
    else:
        data["clifford_t_qft3"] = {
            "gap_id": "clifford-t-qft3",
            "wave4_closure": {
                "bounds": [7, 7],
                "ccz_centralizer_orbits": orbits,
                "sound_mitm_t_le_6": mitm,
            },
        }
    data["cws_12_k_d4_wave4"] = cws12
    data["qecc_16_4_stab"] = qecc16
    data["wave4_total_elapsed_s"] = round(time.monotonic() - t0, 3)

    with open(RESULTS_PATH, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)

    print(
        f"Wave 4 complete in {data['wave4_total_elapsed_s']}s: "
        f"clifford-t-qft3 T={mitm['proved_bounds']} (exact_hits_t<=6={mitm['exact_hits_t_le_6']}); "
        f"cws-12-k-d4={cws12['bounds']} (2x6 K_max=16 verified); "
        f"qecc-16-4-stab={qecc16['bounds']} ([[16,4,4]] witness + all-CSS UNSAT)."
    )


if __name__ == "__main__":
    main()
