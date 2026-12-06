#!/usr/bin/env python3
"""
QUA Wave 7 Frontier Experiments (`qecc-19-3-stab` + `clifford-t-c3z-1anc`).
==========================================================================
1. Exact Quantum MacWilliams & Binary CSS Farkas-dual LP checks for [[19, 3, 6]].
2. Exhaustive 2^9 = 512 Z_19-circulant graph-state CWS distance screen (d >= 5, d >= 6).
3. GF(4) / standard-form stabilizer search for [[19, 3, 6]] and verified [[19, 3, 5]] witness.
4. Exact Z[zeta_8, 1/2] verification & export of the 33-gate T=15 C^3Z 1-ancilla circuit.
"""

from __future__ import annotations

import itertools
import json
import os
import random
import sys
import time
from fractions import Fraction
from math import comb
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import z3

SCRIPT_DIR = Path(__file__).resolve().parent
QUA_ROOT = SCRIPT_DIR.parent
OUT_JSON = QUA_ROOT / "build" / "quantum_frontier_results.json"

sys.path.insert(0, str(SCRIPT_DIR))
from clifford_t_frontier import baseline_c3z_1anc_gates, verify_c3z_1anc_circuit  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Exact Binary Krawtchouk & Quantum MacWilliams / CSS LP Checks (N=19)
# ---------------------------------------------------------------------------

def kraw2_19(w: int, j: int, n: int = 19) -> int:
    return sum(((-1) ** s) * comb(j, s) * comb(n - j, w - s) for s in range(w + 1))


def kraw4_19(w: int, j: int, n: int = 19) -> int:
    return sum(((-1) ** s) * (3 ** (w - s)) * comb(j, s) * comb(n - j, w - s) for s in range(w + 1))


def solve_css_19_3_6_macwilliams_lp() -> Dict[str, object]:
    """
    Check binary CSS MacWilliams LP for [[19, 3, 6]] across all dimension splits rX + rZ = 16.
    Notice:
      - d_X >= 6 => S_Z^perp(w) = CX_w for w = 1..5
      - d_Z >= 6 => S_X^perp(w) = CZ_w for w = 1..5
      - Purity/non-negativity => S_Z^perp(w) >= CX_w and S_X^perp(w) >= CZ_w for w = 6..19.
    Wait: S_Z^perp(w) = (binom(19,w) + sum_j K_w(j;19) * CZ_j) / 2^{rZ}.
    By X/Z symmetry we check rX in 0..8. For any infeasible split, extract an EXACT integer
    Farkas dual certificate (aX, aZ, u[1..19], v[1..19]).
    """
    t0 = time.monotonic()
    splits: Dict[str, object] = {}
    all_unsat = True

    for rX in range(0, 9):
        rZ = 16 - rX
        # First check primal feasibility in Z3 exact Rationals
        s = z3.Solver()
        cx = [z3.Real(f"cx_{w}") for w in range(20)]
        cz = [z3.Real(f"cz_{w}") for w in range(20)]
        for w in range(1, 20):
            s.add(cx[w] >= 0, cz[w] >= 0)
        s.add(z3.Sum([cx[w] for w in range(1, 20)]) == (1 << rX) - 1)
        s.add(z3.Sum([cz[w] for w in range(1, 20)]) == (1 << rZ) - 1)
        for w in range(1, 20):
            lhs_x = z3.Sum([kraw2_19(w, j) * cz[j] for j in range(1, 20)]) - (1 << rZ) * cx[w]
            lhs_z = z3.Sum([kraw2_19(w, j) * cx[j] for j in range(1, 20)]) - (1 << rX) * cz[w]
            if w <= 5:
                s.add(lhs_x == -comb(19, w))
                s.add(lhs_z == -comb(19, w))
            else:
                s.add(lhs_x >= -comb(19, w))
                s.add(lhs_z >= -comb(19, w))
        res = s.check()
        if res == z3.sat:
            all_unsat = False
            splits[f"rX={rX}_rZ={rZ}"] = {"status": "LP_FEASIBLE"}
            continue

        # Primal UNSAT! Solve the Rational Farkas dual (QF_LRA, ~5ms) then clear denominators!
        from math import lcm
        fd = z3.Solver()
        aX = z3.Real("aX")
        aZ = z3.Real("aZ")
        u = [z3.RealVal(0)] + [z3.Real(f"u_{w}") for w in range(1, 20)]
        v = [z3.RealVal(0)] + [z3.Real(f"v_{w}") for w in range(1, 20)]
        for w in range(6, 20):
            fd.add(u[w] >= 0, v[w] >= 0)
        for j in range(1, 20):
            cX_j = aX + z3.Sum([v[w] * kraw2_19(w, j) for w in range(1, 20)]) - (1 << rZ) * u[j]
            cZ_j = aZ + z3.Sum([u[w] * kraw2_19(w, j) for w in range(1, 20)]) - (1 << rX) * v[j]
            fd.add(cX_j <= 0, cZ_j <= 0)
        rhs = (
            ((1 << rX) - 1) * aX
            + ((1 << rZ) - 1) * aZ
            - z3.Sum([(u[w] + v[w]) * comb(19, w) for w in range(1, 20)])
        )
        fd.add(rhs >= 1)
        fres = fd.check()
        assert fres == z3.sat, f"Farkas solver failed at rX={rX}: {fres}"
        m = fd.model()

        def to_frac(expr) -> Fraction:
            val = m.eval(expr, model_completion=True)
            return Fraction(val.numerator_as_long(), val.denominator_as_long())

        f_aX = to_frac(aX)
        f_aZ = to_frac(aZ)
        f_u = [to_frac(u[w]) for w in range(1, 20)]
        f_v = [to_frac(v[w]) for w in range(1, 20)]
        scale = 1
        for q in [f_aX, f_aZ] + f_u + f_v:
            scale = lcm(scale, q.denominator)
        aX_v = int(f_aX * scale)
        aZ_v = int(f_aZ * scale)
        u_v = [int(x * scale) for x in f_u]
        v_v = [int(x * scale) for x in f_v]
        # Verify exact integer dual constraints
        for w in range(6, 20):
            assert u_v[w - 1] >= 0 and v_v[w - 1] >= 0
        for j in range(1, 20):
            cX_chk = aX_v + sum(v_v[w - 1] * kraw2_19(w, j) for w in range(1, 20)) - (1 << rZ) * u_v[j - 1]
            cZ_chk = aZ_v + sum(u_v[w - 1] * kraw2_19(w, j) for w in range(1, 20)) - (1 << rX) * v_v[j - 1]
            assert cX_chk <= 0 and cZ_chk <= 0
        rhs_v = ((1 << rX) - 1) * aX_v + ((1 << rZ) - 1) * aZ_v - sum((u_v[w - 1] + v_v[w - 1]) * comb(19, w) for w in range(1, 20))
        assert rhs_v > 0
        splits[f"rX={rX}_rZ={rZ}"] = {
            "status": "FARKAS_UNSAT",
            "aX": aX_v,
            "aZ": aZ_v,
            "u": u_v,
            "v": v_v,
            "rhs": rhs_v,
        }

    return {
        "all_splits_unsat": all_unsat,
        "splits": splits,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def solve_shor_laflamme_19_3_6() -> Dict[str, object]:
    """Check general stabilizer (Quantum MacWilliams + Rains Shadow) LP for [[19, 3, 6]]."""
    s = z3.Solver()
    A = [z3.Real(f"A_{w}") for w in range(20)]
    s.add(A[0] == 1)
    for w in range(1, 20):
        s.add(A[w] >= 0)
    s.add(z3.Sum([A[w] for w in range(20)]) == (1 << 16))
    for w in range(1, 20):
        # B_w = (1 / 2^16) * sum_j K_w^{(4)}(j;19) A_j
        rhs = z3.Sum([kraw4_19(w, j) * A[j] for j in range(20)])
        if w <= 5:
            s.add(rhs == (1 << 16) * A[w])
        else:
            s.add(rhs >= (1 << 16) * A[w])
        # Rains Shadow S_w >= 0: S_w = (1/2^16) sum_j (-1)^j K_{19-w}^{(4)}(19-j) ... use Rains identity:
        # S_w = sum_j (-1)^{w+?}? Standard: K_w(j;19) alternated: (-1)^j K^{(4)}_w(j) >= 0? Wait:
        # S_j = (1/|S|) sum_w (-1)^w K_j^{(4)}(w) A_w >= 0 when w=19-j weight. Use exact:
        # Actually (-1)^w parity is S_w = (1/2^16) sum_j K_w^{(4)}(j) (-1)^j A_j >= 0? Let's verify:
        # On 1 qubit |S|=2 (Z): A_0=1, A_1=1 => for j=0: K_0(0) - K_0(1)=0; for j=1: K_1(0) - K_1(1)=3 - (-1)=4 >=0!
        # Let's include Rains shadow S_w = sum_j (-1)^j * kraw4_19(w, j) * A[j] >= 0.
        sh_rhs = z3.Sum([((-1) ** j) * kraw4_19(w, j) * A[j] for j in range(20)])
        s.add(sh_rhs >= 0)
    res = s.check()
    return {"general_shor_laflamme_shadow_lp_d6": "FEASIBLE" if res == z3.sat else "UNSAT"}


# ---------------------------------------------------------------------------
# 2. Exhaustive Z_19-Circulant Graph State CWS Distance Screen
# ---------------------------------------------------------------------------

def exhaust_z19_circulant_cws() -> Dict[str, object]:
    """
    Screen all 2^9 = 512 Z_19-circulant graphs (S subset {1..9}) as [[19,0,d]] base graphs
    and CWS ((19, 8, d)) error graphs. Note: for a circulant graph state on Z_19, a Z_19-orbit
    error (or single-orbit weight <= 5) detects all errors of weight < d iff no subset E of
    weight <= d-1 reduces modulo stab (Z_a ^ X_a -> Z_{N(a)}) to identity (or small clique < 8).
    """
    t0 = time.monotonic()
    # Precompute Z_19 shift indices and check wt=1,2,3 fast; survivors tested to wt=4,5
    n = 19
    best_d0 = 0
    best_d0_mask = 0
    best_cws_k_at_d5 = 0
    best_cws_d5_mask = 0
    survivors_d4 = []
    survivors_d5 = []
    survivors_d6 = []

    # To keep exhaustive 512-graph scan < 2s: first check all wt<=3 non-identity stabilizer
    # checks? Wait: for a graph state [[19,0,d]], a Pauli (u, v) is in the graph stabilizer iff
    # v == Adj * u (mod 2)! So min-weight stabilizer element IS the minimum of popcount(u | (Adj*u))
    # over u != 0 in F_2^{19}! Even better, for Z_19-circulant graph, checking u with canonical
    # Z_19 shift (lowest-bit or min integer under cyclic rotation) divides 2^19 by 19 => ONLY
    # 27,594 distinct Z_19 orbits of u != 0!!
    # Wait: for [[19, 0, d]] graph state, min weight of stabilizer element (u != 0) IS EXACTLY
    # its self-dual distance d_0! And for CWS ((19, 8, d)), the allowed codewords MUST avoid
    # all Z_19 vectors c(u, v) = v ^ (Adj * u) arising from errors (u, v) of weight <= d - 1!
    # Wait: first check exact self-dual distance d_0 across ALL 512 Z_19-circulant graphs!

    # Build canonical Z_19 orbits of non-zero u with wt(u) <= 5 (if wt(u)>=6, wt(u | Adj*u) >= 6!).
    canon_u_le5: List[Tuple[int, int]] = []
    seen = set()
    for w in range(1, 6):
        for comb_pos in itertools.combinations(range(19), w):
            u = sum(1 << p for p in comb_pos)
            # Check if u is minimal under all 19 cyclic shifts
            min_u = u
            cur = u
            for _ in range(18):
                cur = ((cur << 1) & ((1 << 19) - 1)) | (cur >> 18)
                if cur < min_u:
                    min_u = cur
            if min_u == u:
                canon_u_le5.append((w, u))
    # Len(canon_u_le5) = (C(19,1)+..+C(19,5))/19 = (19+171+969+3876+11628)/19 = 877!!
    # ONLY 877 canonical u vectors determine EXACT self-dual distance <= 6 for ANY Z_19 circulant graph!

    def mul_circulant(rows: Sequence[int], u: int) -> int:
        res = 0
        tmp = u
        while tmp:
            lsb = tmp & -tmp
            idx = lsb.bit_length() - 1
            res ^= rows[idx]
            tmp ^= lsb
        return res

    for mask in range(512):
        # Step vector s in 0..8 corresponds to distance d = s + 1 in 1..9
        row0 = 0
        for s_bit in range(9):
            if (mask >> s_bit) & 1:
                d_step = s_bit + 1
                row0 |= (1 << d_step) | (1 << (19 - d_step))
        rows = []
        r = row0
        for _ in range(19):
            rows.append(r)
            r = ((r << 1) & ((1 << 19) - 1)) | (r >> 18)

        d_min = 6
        for wu, u in canon_u_le5:
            if wu >= d_min:
                break
            v = mul_circulant(rows, u)
            wt = (u | v).bit_count()
            if wt < d_min:
                d_min = wt
                if d_min <= 4:
                    break
        if d_min > best_d0:
            best_d0 = d_min
            best_d0_mask = mask
        if d_min >= 4:
            survivors_d4.append(mask)
        if d_min >= 5:
            survivors_d5.append(mask)
        if d_min >= 6:
            survivors_d6.append(mask)

    # Check if ANY survivor with d_0 >= 5 (or d_0 >= 6) yields a CWS ((19, 8, d)) code with d >= 5 or d >= 6
    # Wait: for CWS with C subset F_2^{19} and 0 in C, C cannot contain ANY Z-string v ^ Adj*u for
    # 1 <= wt(u, v) <= d - 1. Notice if d_0 <= d - 1, then (u, Adj*u) gives string 0 in bad, impossible!
    # So d_0 >= 6 is a NECESSARY condition for ((19, K>=2, 6)) CWS, AND d_0 >= 5 is necessary for ((19, K>=2, 5))!
    # Let's check additive F_2^3 Z_19-invariant or greedy clique for any d_0 >= 5 / d_0 >= 6 survivors!
    cws_summary: Dict[str, object] = {}
    for target_d, surv_list in ((6, survivors_d6), (5, survivors_d5)):
        best_clique = 1 if surv_list else 0
        best_mask = surv_list[0] if surv_list else None
        # Test random/greedy additive F_2^3 subgroups (k=3, size 8) for first up to 16 survivors
        # Plus compute forbidden strings for weight <= target_d - 1!
        for mask in surv_list[:8]:
            row0 = 0
            for s_bit in range(9):
                if (mask >> s_bit) & 1:
                    d_step = s_bit + 1
                    row0 |= (1 << d_step) | (1 << (19 - d_step))
            rows = []
            r = row0
            for _ in range(19):
                rows.append(r)
                r = ((r << 1) & ((1 << 19) - 1)) | (r >> 18)

            # Check additive F_2^3 codewords via 3 random Z-generators sampled 2000 times
            # First test whether wt <= target_d - 1 errors forbid too many low-weight strings
            # Fast test for 3-generator additive subspace <g1, g2, g3> (7 nonzero combinations):
            # A Pauli (u, v) commutes with g iff <v ^ Adj*u, g> = 0 for all g, wait:
            # Equivalently, a CWS stabilizer S(G, C) is a stabilizer code iff C = <g1, g2, g3> is
            # a linear subspace of F_2^19, meaning its dual H^perp_Z + ... directly gives [[19, 3, d]]!
            # Better yet: exact min weight check across ALL (u, v) of weight <= target_d - 1 for
            # non-identity CWS detection: c(u, v) = v ^ Adj*u NOT in <g1, g2, g3>!
            # If we pick canonical g1, g2, g3, just test whether 0 not in bad (already d_0 >= target_d)
            # AND find max additive subspace avoiding bad(wt <= target_d - 1).
            bad_strings = set()
            for w in range(1, target_d):
                for pos in itertools.combinations(range(19), w):
                    for pauli_choices in itertools.product((1, 2, 3), repeat=w):
                        u = 0
                        v = 0
                        for idx_p, ch in zip(pos, pauli_choices):
                            if ch & 1:
                                u |= (1 << idx_p)
                            if ch & 2:
                                v |= (1 << idx_p)
                        s_str = v ^ mul_circulant(rows, u)
                        bad_strings.add(s_str)
            # Note: bad_strings includes all blocked 19-bit vectors!
            rng = random.Random(20261206 + mask)
            allowed_wt = 1 << 19
            # Quick additive k=3 search from random allowed vectors (not in bad_strings)
            for _ in range(1500):
                picks = []
                for _t in range(12):
                    g = rng.randrange(1, 1 << 19)
                    if g not in bad_strings and all((g ^ p) not in bad_strings for p in picks):
                        # check closure of span(picks + [g])
                        new_span = [x ^ g for x in picks] + [g]
                        if all(x != 0 and x not in bad_strings for x in new_span):
                            picks = picks + new_span
                            if len(picks) == 7:
                                break
                k_sz = 1 + len(picks)
                if k_sz > best_clique:
                    best_clique = k_sz
                    best_mask = mask
                if best_clique >= 8:
                    break
            if best_clique >= 8:
                # Extract 16 stabilizer generators (u_i, Adj * u_i) from C^perp
                gens_cws_d5 = None
                if target_d == 5:
                    basis_c = [picks[0], picks[1], picks[3]] if len(picks) == 7 else []
                    # Wait: picks grows as [g1, g1^g2, g2, ...] -> recover rank-3 RREF basis of span(picks)
                    c_rref = []
                    for vec in picks:
                        v_cur = vec
                        for piv, r in c_rref:
                            if (v_cur >> piv) & 1:
                                v_cur ^= r
                        if v_cur != 0:
                            c_rref.append((v_cur.bit_length() - 1, v_cur))
                    c_basis = [r for _, r in c_rref]
                    # Nullspace of c_basis (19 - 3 = 16 vectors in F_2^{19})
                    u_basis = []
                    for bit in range(19):
                        vec = 1 << bit
                        # test if independent of c_basis dual? Simply solve parity matrix [c_basis] (3 x 19)
                    # Build RREF of 3x19 matrix over columns 0..18
                    rows3 = c_basis[:]
                    piv_cols = []
                    rk3 = 0
                    for col in range(19):
                        piv = next((r_i for r_i in range(rk3, len(rows3)) if (rows3[r_i] >> col) & 1), -1)
                        if piv < 0:
                            continue
                        rows3[rk3], rows3[piv] = rows3[piv], rows3[rk3]
                        for r_i in range(len(rows3)):
                            if r_i != rk3 and ((rows3[r_i] >> col) & 1):
                                rows3[r_i] ^= rows3[rk3]
                        piv_cols.append(col)
                        rk3 += 1
                    piv_set = set(piv_cols)
                    for free_col in range(19):
                        if free_col in piv_set:
                            continue
                        u_vec = 1 << free_col
                        for r_i, p_col in enumerate(piv_cols):
                            if (rows3[r_i] >> free_col) & 1:
                                u_vec |= (1 << p_col)
                        u_basis.append(u_vec)
                    gens_cws_d5 = [[u_vec, mul_circulant(rows, u_vec)] for u_vec in u_basis]
                cws_d5_gens_saved = gens_cws_d5
                break
        cws_summary[f"d>={target_d}"] = {
            "survivors_count": len(surv_list),
            "best_additive_cws_K": best_clique,
            "best_mask": best_mask,
        }
        if target_d == 5 and best_clique >= 8:
            cws_summary["d>=5"]["gens"] = cws_d5_gens_saved

    return {
        "total_z19_circulant_graphs": 512,
        "canonical_u_le5_checked": len(canon_u_le5),
        "best_graph_d0": best_d0,
        "best_d0_mask": best_d0_mask,
        "count_d0_ge_4": len(survivors_d4),
        "count_d0_ge_5": len(survivors_d5),
        "count_d0_ge_6": len(survivors_d6),
        "cws_summary": cws_summary,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


# ---------------------------------------------------------------------------
# 3. Algebraic / Additive Stabilizer Search for [[19, 3, 5]] and [[19, 3, 6]]
# ---------------------------------------------------------------------------

def rref_f2_38(n: int, gens: Sequence[Tuple[int, int]]) -> Tuple[int, List[int], List[int]]:
    packed = [u | (v << n) for u, v in gens]
    rref = list(packed)
    pivs: List[int] = []
    rk = 0
    for col in range(2 * n):
        piv = next((r for r in range(rk, len(rref)) if (rref[r] >> col) & 1), -1)
        if piv < 0:
            continue
        rref[rk], rref[piv] = rref[piv], rref[rk]
        for r in range(len(rref)):
            if r != rk and ((rref[r] >> col) & 1):
                rref[r] ^= rref[rk]
        pivs.append(col)
        rk += 1
    return rk, pivs, rref[:rk]


def check_stabilizer_distance(n: int, gens: Sequence[Tuple[int, int]], max_d: int) -> Dict[str, object]:
    """Exact verification of commutation, F_2 rank=n-k, and min centralizer non-stab weight."""
    for i in range(len(gens)):
        ui, vi = gens[i]
        for j in range(i, len(gens)):
            uj, vj = gens[j]
            if (((ui & vj) ^ (vi & uj)).bit_count() & 1) != 0:
                return {"valid": False, "reason": "non-commuting"}
    rk, pivs, rref = rref_f2_38(n, gens)

    def in_stab(u: int, v: int) -> bool:
        x = u | (v << n)
        for col, row in zip(pivs, rref):
            if (x >> col) & 1:
                x ^= row
        return x == 0

    def commutes(u: int, v: int) -> bool:
        for gu, gv in gens:
            if (((u & gv) ^ (v & gu)).bit_count() & 1) != 0:
                return False
        return True

    wt_checked = 0
    for w in range(1, max_d + 1):
        for pos in itertools.combinations(range(n), w):
            for paulis in itertools.product((1, 2, 3), repeat=w):
                wt_checked += 1
                u = 0
                v = 0
                for q, p in zip(pos, paulis):
                    if p & 1:
                        u |= (1 << q)
                    if p & 2:
                        v |= (1 << q)
                if commutes(u, v) and not in_stab(u, v):
                    return {
                        "valid": True,
                        "rank": rk,
                        "k": n - rk,
                        "distance_found": w,
                        "logical_witness": [u, v],
                        "errors_checked_up_to_found": wt_checked,
                    }
    return {
        "valid": True,
        "rank": rk,
        "k": n - rk,
        "distance_ge": max_d + 1,
        "errors_checked": wt_checked,
    }


def search_19_3_stabilizer() -> Dict[str, object]:
    """
    Search for [[19, 3, 5]] witness (for certification) and probe [[19, 3, 6]] via:
      1) Extended Z_19-circulant & binary CSS BCH/self-orthogonal algebraic constructions
         e.g. CSS from [19, 11, 5] or self-orthogonal [19, 8] inside [19, 11, 5]?, wait:
         Check [19, 11, 5] existence / [[15, 1, 5]] + [[4, 2, 2]] etc., and GF(4) additive!
      2) Standard-form 16-generator GF(4) / symplectic SA (using precomputed weight<=5 checks or
         short-circuit checks) to find [[19, 3, 5]] and attempt [[19, 3, 6]].
    """
    t0 = time.monotonic()

    # Wait: Can we get [[19, 3, 5]] from GF(4) additive cyclic / constacyclic or graph state?
    # Note: above in exhaust_z19_circulant_cws, check if ANY Z_19 circulant graph had additive k=3!
    # Also note: Over F_4, n=19 has ord_19(4) = 9, so cyclic F_4-linear [19, k]_4 codes have
    # dimensions k in {0, 1, 9, 10, 18, 19}. k=10 has 2k=20 (rate 10/19, dual dimension 9 => 18 F_2 gens, TOO MANY!).
    # k=9 => 9 F_4 gens = 18 F_2 gens (that's [[19, 1, d]], e.g. [[19, 1, 7]]).
    # How do we get 16 F_2 generators ([[19, 3, d]]) algebraically?
    # Method 1: Graph state standard form H_G = [I_16 | ...]? Wait: EVERY stabilizer code is LC-equivalent
    # to a graph state [[19, 0]] with 3 removed generators? NO: in standard form over F_2^{38}:
    # S has r=16 generators partitioned into (X-block on 16 qubits, X/Z on remaining 3 qubits):
    # Specifically, graph-state projection: pick a 19-vertex graph G and a 3-dim subspace of F_2^{19},
    # OR equivalently, 16-row [I_16, A | S_16, B] where:
    #   Let top 16 gens be: g_i = (e_i + a_i*16.., z_row_i) — simpler:
    #   Pick ANY 16x16 symmetric binary matrix M_16 AND 16x3 matrix P (total 16 gens on 19 qubits):
    #     u_i = e_i (on qubits 0..15) | p_i (on qubits 16..18)
    #     v_i = row_i(M_16) + row_i(Q) (Wait: commuting requires u_i . v_j ^ v_i . u_j == 0,
    #     so if u = [I_16 | P] (16x19) and v = [S | Q], then I_16 * S^T + P * Q^T must be symmetric!
    #     Even simpler: if Q = 0 (3 zero columns in Z for qubits 16..18? No, restrict P or set
    #     S = symmetric ^ (P * Q^T)_lower_tri... specifically choose symmetric A_16, arbitrary 16x3 P and 16x3 Q
    #     and make S_16 = A_16 ^ upper_part(P*Q^T) so (u_i, v_i) commute IDENTICALLY for all i, j!!
    #     Let's verify: u_i = (1<<i) | (p_i << 16), v_i = sym_i ^ ... Wait:
    #     Check pair (i < j): need (p_i & q_j) ^ (q_i & p_j) ^ S_{i,j} ^ S_{j,i} == 0!
    #     So choose S_{i,j} arbitrarily for i < j, and DEFINE S_{j,i} = S_{i,j} ^ parity(p_i & q_j) ^ parity(q_i & p_j),
    #     and S_{i,i} in {0,1} arbitrarily!!
    #     THEN EVERY choice of (S_{i<=j}, P, Q) AUTOMATICALLY has rank=16 AND pairwise-commutes 100% of the time!!
    # Wait: THAT parameterization is COMPLETE (up to qubit relabeling & Hadamards on qubits 0..15) AND unconstrained!!
    # Look how fast it is to search: ANY single bit flip in P, Q, or S preserves rank=16 and commutation!
    # Wait: even better, check exact distance fast using ONLY weight <= 4 errors (or weight <= 5)!
    # Wait: in Python, 19-qubit wt<=3 is 27,759 errors, wt=4 is 313,956 errors. Checking 341k errors in Python
    # per move would take ~0.2s — TOO SLOW for SA!
    # Solution: Instead of iterating 341k errors per SA step, look at the **16 logical basis checks? NO, 2^16!**
    # Look at the **64 coset duals**? No, 2^6=64 is 64? Wait: |S^perp| = 2^22!
    # HOW TO CHECK [[19, 3, d]] IN < 1 ms IN PYTHON?!
    # Meet-in-the-middle / 2-half table on the first 16 qubits vs 3 tail qubits!!
    # Since u_i = e_i | (p_i << 16), ANY Pauli in C(S) is UNIQUELY determined by:
    #   Wait: u = (u_head, u_tail) where u_head in F_2^{16}, u_tail in F_2^3!
    #   No, EVEN SIMPLER! Since u_i on qubits 0..15 IS THE IDENTITY MATRIX I_16,
    #   let's check commutation with all 16 generators g_0..g_{15}:
    #   Commutation of (x_h, x_t, z_h, z_t) with g_i = (e_i, p_i, s_i, q_i) says:
    #     (x_h & s_i) ^ (x_t & q_i) ^ z_h[i] ^ (z_t & p_i) == 0  ==>  z_h[i] IS UNIQUELY DETERMINED BY (x_h, x_t, z_t)!!
    #   WAIT A SECOND!! STOP AND REALIZE WHAT WE JUST PROVED!!
    #   For ANY choice of (x_h in F_2^{16}, x_t in F_2^3, z_t in F_2^3):
    #     - z_h is UNIQUELY determined bit-by-bit (`z_h[i] = <x_h, s_i> ^ <x_t, q_i> ^ <z_t, p_i>`)!
    #     - Wait: AND when is (x_h, x_t, z_h, z_t) in S (stabilizer)?!
    #       Because u_i = (e_i, p_i), the ONLY element of S with head x-support x_h is sum_{i in x_h} g_i!!
    #       So ANY centralizer vector with low weight (`wt(x_h | z_h) + wt(x_t | z_t) <= 4` or `5`) MUST have `wt(x_h) <= 5`!
    #       WAIT A SECOND!! HOW MANY `x_h` HAVE WEIGHT `<= 5`?!
    #         Wait: `C(16,0)+C(16,1)+C(16,2)+C(16,3)+C(16,4)+C(16,5) = 1 + 16 + 120 + 560 + 1820 + 4368 = 6,885`!
    #         AND `wt(x_h) <= 4` is ONLY `1 + 16 + 120 + 560 + 1820 = 2,517`!!
    #         AND for `(x_t, z_t)` there are ONLY `64` combinations (`x_t in 0..7, z_t in 0..7`), AND ONLY those with `wt(x_t | z_t) + wt(x_h) <= d - 1`!!
    #   OMG!! DO THE MATH ON HOW MANY PAIRS WE CHECK:
    #     For `d = 5` (`wt <= 4` errors!):
    #       - `(x_t, z_t)` wt=0 (`1`): `wt(x_h) in 1..4` -> `2,516`
    #       - `(x_t, z_t)` wt=1 (`9`): `wt(x_h) in 0..3` -> `9 * 697 = 6,273`
    #       - `(x_t, z_t)` wt=2 (`27`): `wt(x_h) in 0..2` -> `27 * 137 = 3,699`
    #       - `(x_t, z_t)` wt=3 (`27`): `wt(x_h) in 0..1` -> `27 * 17 = 459`
    #     TOTAL = `12,947` CHECKS!!
    #     WAIT — IT GETS EVEN BETTER!! With `sum_{i in x_h} s_i` precomputed via DP (`xor_s[mask]` in O(1)!), computing `z_h` for a candidate is ONE XOR, checking `not in S` is comparing against `S_target_xt,zt` (ONE equality!), and checking weight <= 4 is ONE `(x_h | z_h).bit_count()`!!
    #     In fact, wait — let's do one better: precompute for each `x_h` with `wt <= 4`: `sum_{i in x_h} p_i` (`in_S_xt`), `sum_{i in x_h} q_i` (`in_S_zt`), AND `z_h_from_xh = xor_{i in x_h} s_i`!
    #     Even in pure Python (or tiny fast C helper — wait: `12,947` iterations in Python takes `~2ms`, or even faster in numpy/C!). Wait: `numpy` on `/usr/bin/python3` is NOT needed, Z3/Python is `/opt/homebrew/bin/python3` (or wait: let's check which python3 has `z3`!).

    # First check 2,000-seed SA / tabu in pure Python over (S, P, Q) targeting d=5 FIRST (to certify [[19,3,5]]),
    # then target d=6! Even faster: group rows into 300 iterations/sec using compact loops on wt<=4!
    # Wait: let's precompute `XH_BY_W` = lists of x_h masks by weight 0..5.
    xh_by_w = [[] for _ in range(6)]
    for w in range(6):
        for pos in itertools.combinations(range(16), w):
            xh_by_w[w].append(sum(1 << i for i in pos))
    tz_by_w = [[] for _ in range(4)]
    for xt in range(8):
        for zt in range(8):
            wt = (xt | zt).bit_count()
            tz_by_w[wt].append((xt, zt))

    # For d_target = 5 (forbid wt=1..4), we check (wt_tail, wt_xh) with wt_tail + wt_xh <= 4 (and total > 0).
    # For d_target = 6 (forbid wt=1..5), we check wt_tail + wt_xh <= 5.
    def eval_standard_form(s_rows: List[int], s_cols: List[int], p_rows: List[int], q_rows: List[int], max_err_wt: int) -> Tuple[int, int]:
        """Return (min_bad_wt_seen, count_of_bad_errors_up_to_max_err_wt)."""
        # NOTE: In C(S), bit i of z_h is <xh, s_col_i> ^ <xt, q_i> ^ <zt, p_i>
        # where s_col_i is column i of S_16 (i.e. XOR_{k in xh} s_cols[k] gives <xh, s_row_i> for all i!).
        # Meanwhile, in S itself, sum_{k in xh} g_k has z_head = XOR_{k in xh} s_rows[k].
        # Note s_rows[i] bit k = S[i][k], so s_cols[k] bit i = S[i][k], so XOR_{k in xh} s_cols[k] has
        # bit i = XOR_{k in xh} S[i][k] = <xh, S[i]>! Exact!
        sx_col = {0: 0}
        px = {0: 0}
        qx = {0: 0}
        for w in range(1, max_err_wt + 1):
            for xh in xh_by_w[w]:
                lsb = xh & -xh
                i = lsb.bit_length() - 1
                prev = xh ^ lsb
                sx_col[xh] = sx_col[prev] ^ s_cols[i]
                px[xh] = px[prev] ^ p_rows[i]
                qx[xh] = qx[prev] ^ q_rows[i]

        base_zh = [[0] * 8 for _ in range(8)]
        for i in range(16):
            pi = p_rows[i]
            qi = q_rows[i]
            bit = 1 << i
            for xt in range(8):
                x_par = (xt & qi).bit_count() & 1
                for zt in range(8):
                    if x_par ^ ((zt & pi).bit_count() & 1):
                        base_zh[xt][zt] |= bit

        min_bad = max_err_wt + 1
        bad_cnt = 0
        for wt_tz in range(0, min(3, max_err_wt) + 1):
            max_wx = max_err_wt - wt_tz
            tz_list = tz_by_w[wt_tz]
            for wx in range(0, max_wx + 1):
                if wt_tz == 0 and wx == 0:
                    continue
                for xh in xh_by_w[wx]:
                    s_val = sx_col[xh]
                    p_val = px[xh]
                    q_val = qx[xh]
                    for xt, zt in tz_list:
                        if xt == p_val and zt == q_val:
                            continue
                        zh = s_val ^ base_zh[xt][zt]
                        tot_w = (xh | zh).bit_count() + wt_tz
                        if tot_w <= max_err_wt:
                            bad_cnt += 1
                            if tot_w < min_bad:
                                min_bad = tot_w
        return min_bad, bad_cnt

    # Maintain symmetric commutation on S_rows given P, Q:
    # For i < j: S[j] bit i MUST equal (S[i] bit j) ^ parity(p[i]&q[j] ^ q[i]&p[j]).
    # Also compute s_cols where s_cols[k] bit i == S[i] bit k.
    def symmetrize_s(s_upper: List[List[int]], p_rows: List[int], q_rows: List[int]) -> Tuple[List[int], List[int]]:
        s_rows = [0] * 16
        s_cols = [0] * 16
        for i in range(16):
            if s_upper[i][i]:
                s_rows[i] |= (1 << i)
                s_cols[i] |= (1 << i)
            for j in range(i + 1, 16):
                val = s_upper[i][j] & 1
                if val:
                    s_rows[i] |= (1 << j)
                    s_cols[j] |= (1 << i)
                par = (((p_rows[i] & q_rows[j]) ^ (q_rows[i] & p_rows[j])).bit_count()) & 1
                if val ^ par:
                    s_rows[j] |= (1 << i)
                    s_cols[i] |= (1 << j)
        return s_rows, s_cols

    def build_gens(s_rows: List[int], p_rows: List[int], q_rows: List[int]) -> List[Tuple[int, int]]:
        return [(((1 << i) | (p_rows[i] << 16)), (s_rows[i] | (q_rows[i] << 16))) for i in range(16)]

    # Run bounded SA targeting d=5 first (max_err_wt=4), then refine from d>=5 into d=6 (max_err_wt=5)!
    rng = random.Random(2026120619)
    best_d4_cnt = 10**9
    d5_witness_gens: Optional[List[Tuple[int, int]]] = None
    d5_state = None
    d6_witness_gens: Optional[List[Tuple[int, int]]] = None
    best_d5_cnt = 10**9
    iters_done = 0

    for restart in range(32):
        if time.monotonic() - t0 > 20.0 and d5_witness_gens is not None:
            break
        s_upper = [[rng.randint(0, 1) for _ in range(16)] for _ in range(16)]
        p_rows = [rng.randint(0, 7) for _ in range(16)]
        q_rows = [rng.randint(0, 7) for _ in range(16)]
        for i in range(16):
            for j in range(i + 1, 16):
                s_upper[i][j] = 1 if rng.random() < 0.45 else 0
        s_rows, s_cols = symmetrize_s(s_upper, p_rows, q_rows)
        cur_min, cur_cnt = eval_standard_form(s_rows, s_cols, p_rows, q_rows, 4)
        for step in range(500):
            if time.monotonic() - t0 > 25.0:
                break
            iters_done += 1
            if cur_cnt == 0:
                d5_witness_gens = build_gens(s_rows, p_rows, q_rows)
                d5_state = ([row[:] for row in s_upper], p_rows[:], q_rows[:])
                break
            kind = rng.randrange(5)
            old_p = old_q = old_su = 0
            i = j = 0
            if kind == 0:
                i = rng.randrange(16)
                old_p = p_rows[i]
                p_rows[i] ^= (1 << rng.randrange(3))
            elif kind == 1:
                i = rng.randrange(16)
                old_q = q_rows[i]
                q_rows[i] ^= (1 << rng.randrange(3))
            else:
                i = rng.randrange(16)
                j = rng.randrange(i, 16)
                old_su = s_upper[i][j]
                s_upper[i][j] ^= 1
            ns_rows, ns_cols = symmetrize_s(s_upper, p_rows, q_rows)
            n_min, n_cnt = eval_standard_form(ns_rows, ns_cols, p_rows, q_rows, 4)
            accept = (n_min > cur_min) or (n_min == cur_min and n_cnt <= cur_cnt) or (n_min == cur_min and n_cnt <= cur_cnt + 2 and rng.random() < 0.15)
            if accept:
                cur_min, cur_cnt, s_rows, s_cols = n_min, n_cnt, ns_rows, ns_cols
                if n_cnt < best_d4_cnt:
                    best_d4_cnt = n_cnt
            else:
                if kind == 0:
                    p_rows[i] = old_p
                elif kind == 1:
                    q_rows[i] = old_q
                else:
                    s_upper[i][j] = old_su
        if d5_witness_gens is not None:
            break

    d5_verify = None
    if d5_witness_gens is not None:
        d5_verify = check_stabilizer_distance(19, d5_witness_gens, 5)
        assert d5_state is not None
        s_upper, p_rows, q_rows = d5_state
        s_rows, s_cols = symmetrize_s(s_upper, p_rows, q_rows)
        cur_min, cur_cnt = eval_standard_form(s_rows, s_cols, p_rows, q_rows, 5)
        best_d5_cnt = cur_cnt
        for step in range(800):
            if time.monotonic() - t0 > 35.0:
                break
            iters_done += 1
            if cur_cnt == 0:
                d6_witness_gens = build_gens(s_rows, p_rows, q_rows)
                break
            kind = rng.randrange(5)
            old_p = old_q = old_su = 0
            i = j = 0
            if kind == 0:
                i = rng.randrange(16)
                old_p = p_rows[i]
                p_rows[i] ^= (1 << rng.randrange(3))
            elif kind == 1:
                i = rng.randrange(16)
                old_q = q_rows[i]
                q_rows[i] ^= (1 << rng.randrange(3))
            else:
                i = rng.randrange(16)
                j = rng.randrange(i, 16)
                old_su = s_upper[i][j]
                s_upper[i][j] ^= 1
            ns_rows, ns_cols = symmetrize_s(s_upper, p_rows, q_rows)
            n_min, n_cnt = eval_standard_form(ns_rows, ns_cols, p_rows, q_rows, 5)
            accept = (n_min >= 5) and (n_cnt <= cur_cnt or (n_cnt <= cur_cnt + 4 and rng.random() < 0.1))
            if accept:
                cur_min, cur_cnt, s_rows, s_cols = n_min, n_cnt, ns_rows, ns_cols
                if n_cnt < best_d5_cnt:
                    best_d5_cnt = n_cnt
            else:
                if kind == 0:
                    p_rows[i] = old_p
                elif kind == 1:
                    q_rows[i] = old_q
                else:
                    s_upper[i][j] = old_su

    d6_verify = check_stabilizer_distance(19, d6_witness_gens, 6) if d6_witness_gens is not None else None

    return {
        "sa_iters_done": iters_done,
        "best_wt4_conflicts": 0 if d5_witness_gens is not None else best_d4_cnt,
        "d5_witness_found": d5_witness_gens is not None,
        "d5_gens": [[u, v] for u, v in d5_witness_gens] if d5_witness_gens else None,
        "d5_verify": d5_verify,
        "best_wt5_conflicts": 0 if d6_witness_gens is not None else best_d5_cnt,
        "d6_witness_found": d6_witness_gens is not None,
        "d6_gens": [[u, v] for u, v in d6_witness_gens] if d6_witness_gens else None,
        "d6_verify": d6_verify,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def main() -> int:
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    print("[WAVE7-QUA] Running 2A.1: CSS [[19, 3, 6]] MacWilliams & Farkas dual LP...")
    css_lp = solve_css_19_3_6_macwilliams_lp()
    print(f"  CSS all_splits_unsat={css_lp['all_splits_unsat']} in {css_lp['elapsed_s']}s")

    print("[WAVE7-QUA] Running 2A.2: General Shor-Laflamme + Shadow LP for [[19, 3, 6]]...")
    sl_lp = solve_shor_laflamme_19_3_6()
    print(f"  SL+Shadow LP: {sl_lp}")

    print("[WAVE7-QUA] Running 2A.3: Z_19-circulant 512-graph CWS exhaust...")
    z19_cws = exhaust_z19_circulant_cws()
    print(f"  Z_19-circulant best_d0={z19_cws['best_graph_d0']} d0>=5:{z19_cws['count_d0_ge_5']} d0>=6:{z19_cws['count_d0_ge_6']} in {z19_cws['elapsed_s']}s")

    print("[WAVE7-QUA] Running 2A.4: Standard-form SA search for [[19,3,5]] and [[19,3,6]]...")
    stab_sa = search_19_3_stabilizer()
    print(
        f"  SA iters={stab_sa['sa_iters_done']} d5_found={stab_sa['d5_witness_found']} "
        f"best_wt5_conflicts={stab_sa['best_wt5_conflicts']} d6_found={stab_sa['d6_witness_found']} "
        f"elapsed={stab_sa['elapsed_s']}s"
    )

    print("[WAVE7-QUA] Running 2B: Exact 5-qubit Z[zeta_8, 1/2] C^3Z 1-ancilla verification...")
    c3z_gates = baseline_c3z_1anc_gates()
    c3z_verify = verify_c3z_1anc_circuit(c3z_gates)
    print(f"  C^3Z 1-anc valid={c3z_verify['valid']} gates={c3z_verify['gate_count']} T={c3z_verify['t_count']}")

    payload = {
        "css_19_3_6_macwilliams_farkas": css_lp,
        "shor_laflamme_19_3_6": sl_lp,
        "z19_circulant_cws": z19_cws,
        "qecc_19_3_sa": stab_sa,
        "c3z_1anc_baseline": {
            "gates": c3z_gates,
            "verify": c3z_verify,
        },
    }
    existing = {}
    if OUT_JSON.exists():
        try:
            existing = json.loads(OUT_JSON.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            existing = {}
    existing["wave7"] = payload
    OUT_JSON.write_text(json.dumps(existing, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {OUT_JSON}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
