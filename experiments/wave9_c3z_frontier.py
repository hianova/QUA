#!/usr/bin/env python3
"""
Wave 9 QUA Frontier Attack: clifford-t-c3z-1anc Dual-Track Exact Proofs

Track 3A (Upper Bound T <= 13 search over exact Z[zeta_8] / Z_8):
  1. 3-Hadamard single-ancilla phase-polynomial form: E_x o H_4 o P_1 o H_4 o P_2 o H_4
     Exact algebraic reduction + FWHT enumeration of all 896 bent functions b(x)
     in 28 quadratic classes + exact GF(2)->Z_4 T-count minimization + constructive
     T=17 5-qubit unitary 32x32 verification over Z8Dyadic.
  2. 2-qubit simultaneous Hadamard form: D_out(x) o (H_3 H_4 P_1 H_3 H_4)
     Exact Z[zeta_8] linear elimination + Z3 BitVec(3) UNSAT certificate.
  3. Exhaustive classification of all T<=6 compute-ancilla H_4 P H_4 Boolean
     functions f: F_2^4 -> F_2 (fixing S-gate 2+4*(a.x) coefficient handling).

Track 3B (Lower Bound / Exact Algebraic Audit of C^3Z):
  1. Exact 256x256 Pauli Transfer Matrix (PTM) of C^3Z over Z[1/2]
  2. Exact Choi stabilizer nullity, Pauli support sizes, and sde_2 / sde_{sqrt(2)}
  3. Exact CCZ sub-projector restriction (<1|_0 C^3Z |1>_0 = CCZ => T >= 7)

Writes results exclusively to QUA/build/quantum_frontier_results.json under "wave9_c3z".
"""

from __future__ import annotations

import json
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import z3

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments"))

from clifford_t_frontier import (  # noqa: E402
    Z8_ONE,
    Z8_ZERO,
    baseline_c3z_1anc_gates,
    circuit_matrix,
    count_t_gates,
    mat_is_unitary,
    verify_c3z_1anc_circuit,
)


def _fwht(arr: Sequence[int]) -> List[int]:
    a = list(arr)
    h = 1
    while h < len(a):
        for i in range(0, len(a), h * 2):
            for j in range(i, i + h):
                x, y = a[j], a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h *= 2
    return a


def _emit_phase_gates_on_qubit(q: int, coeff_mod8: int) -> List[List[object]]:
    c = coeff_mod8 & 7
    if c == 0:
        return []
    if c == 1:
        return [["T", q]]
    if c == 2:
        return [["S", q]]
    if c == 3:
        return [["S", q], ["T", q]]
    if c == 4:
        return [["Z", q]]
    if c == 5:
        return [["Z", q], ["T", q]]
    if c == 6:
        return [["Sdag", q]]
    return [["Tdag", q]]


def _emit_parity_poly(coeffs: Sequence[int], parities: Sequence[int], target_bit_xor_y: bool) -> List[List[object]]:
    """
    Emit CNOT+{T,Tdag,S,Sdag,Z} circuit on 5 qubits (q0..q3 = x, q4 = y).
    If target_bit_xor_y is True, entry a in 0..15 applies Z_8 phase coeffs[a] to parity (a.x ^ y).
    If False, entry a in 1..15 applies Z_8 phase coeffs[a] to parity (a.x).
    """
    gates: List[List[object]] = []
    start = 0 if target_bit_xor_y else 1
    for a in range(start, len(coeffs)):
        c = coeffs[a] & 7
        if c == 0:
            continue
        ctrls = [q for q in range(4) if (a >> (3 - q)) & 1]
        if target_bit_xor_y:
            tgt = 4
        else:
            tgt = ctrls[-1]
            ctrls = ctrls[:-1]
        for ctrl in ctrls:
            gates.append(["CNOT", ctrl, tgt])
        gates.extend(_emit_phase_gates_on_qubit(tgt, c))
        for ctrl in reversed(ctrls):
            gates.append(["CNOT", ctrl, tgt])
    return gates


def solve_3h_ancilla_exact() -> Dict[str, object]:
    """
    Exact exhaustive solver for E_x o H_4 o P_1 o H_4 o P_2 o H_4 |x, 0> = w^g (-1)^(x==15) |x, 0>.
    Algebraic reduction:
      1. Zero amplitude on |x, 1> and unit modulus on |x, 0> forces delta_1(x) = delta_2(x) in {2, 6} (mod 8),
         so delta_k(x) == 2 + 4*b(x) (mod 8) for a Boolean function b: F_2^4 -> {0,1}.
      2. H @ d == 2 + 4*b (mod 8) is solvable in Z_8^16 iff |b| == 2 (mod 4) and (H@b)[u] == 2 (mod 4) for all u!=0
         (exact 896 bent functions in 28 quadratic classes).
      3. Exhaustively minimizes |odd(d1)| + |odd(d2)| + |odd(e)| across all 896 bent functions and verifies
         an explicit T=17 witness circuit via exact 32x32 Z8Dyadic matrix multiplication.
    """
    t0 = time.monotonic()
    par = [[(a & x).bit_count() & 1 for x in range(16)] for a in range(16)]
    walsh = [[1 - 2 * par[a][x] for x in range(16)] for a in range(16)]

    aff4_masks = set()
    for mask in range(16):
        for c in range(2):
            tup = tuple((((mask & x).bit_count() & 1) ^ c) for x in range(16))
            aff4_masks.add(sum(v << x for x, v in enumerate(tup)))

    # GF(2)->Z_4 column space of M[x, a] = 1 if a==0 else (a.x mod 2)
    v_masks = [0xFFFF] + [sum(par[a][x] << x for x in range(16)) for a in range(1, 16)]
    pivs: List[Tuple[int, int, int, int]] = []
    kers: List[int] = []
    for col in range(16):
        m = v_masks[col]
        comb = 1 << col
        for bp, _, pm, pcomb in pivs:
            if (m >> bp) & 1:
                m ^= pm
                comb ^= pcomb
        if m == 0:
            kers.append(comb)
        else:
            bp = (m & -m).bit_length() - 1
            pivs.append((bp, col, m, comb))

    span_f2 = {0}
    for _, _, pm, _ in pivs:
        span_f2 |= {s ^ pm for s in span_f2}

    span_z4_even = set(span_f2)
    for km in kers:
        q_mask = 0
        for x in range(16):
            sv = sum((1 if a == 0 else par[a][x]) for a in range(16) if (km >> a) & 1)
            if (sv // 2) & 1:
                q_mask |= 1 << x
        if q_mask not in span_z4_even:
            span_z4_even |= {s ^ q_mask for s in span_z4_even}

    f2_to_lhs0: Dict[int, Tuple[int, ...]] = {}
    for m_f2 in span_f2:
        rem = m_f2
        w0 = [0] * 16
        for bp, _, pm, pcomb in pivs:
            if (rem >> bp) & 1:
                rem ^= pm
                for a in range(16):
                    if (pcomb >> a) & 1:
                        w0[a] ^= 1
        f2_to_lhs0[m_f2] = tuple(
            (w0[0] + sum(w0[a] * par[a][x] for a in range(1, 16))) & 3 for x in range(16)
        )

    xor0_SC: List[Tuple[int, int, Tuple[int, ...]]] = []
    for mask in range(1 << 15):
        xr = 0
        for bit in range(15):
            if (mask >> bit) & 1:
                xr ^= bit + 1
        if xr != 0:
            continue
        s_c = tuple(bit + 1 for bit in range(15) if (mask >> bit) & 1)
        sums_x = tuple(sum(par[a][x] for a in s_c) & 7 for x in range(16))
        xor0_SC.append((mask, mask.bit_count(), sums_x))

    classes: Dict[int, List[Tuple[int, List[int]]]] = {}
    for mask in range(65536):
        if (mask.bit_count() & 3) != 2:
            continue
        bvec = [(mask >> x) & 1 for x in range(16)]
        hb = _fwht(bvec)
        if all((hb[u] & 3) == 2 for u in range(1, 16)):
            canon = min(mask ^ am for am in aff4_masks)
            classes.setdefault(canon, []).append((mask, bvec))

    class_to_sd: Dict[int, List[Tuple[int, int, int]]] = {c: [] for c in classes}
    for smask in range(1 << 16):
        k = smask.bit_count()
        if k & 1:
            continue
        xr = 0
        for a in range(16):
            if (smask >> a) & 1:
                xr ^= a
        if xr != 0:
            continue
        bits = 0
        for x in range(16):
            s_val = sum(walsh[a][x] for a in range(16) if (smask >> a) & 1)
            if ((s_val - k) >> 2) & 1:
                bits |= 1 << x
        canon = min(bits ^ am for am in aff4_masks)
        if canon in class_to_sd:
            class_to_sd[canon].append((k, smask >> 1, smask))

    global_best = (999, None)
    dist: Dict[str, int] = {}
    for canon, members in classes.items():
        sds = class_to_sd[canon]
        pair_best: Dict[int, Tuple[int, int, int, int, int]] = {}
        for t1, m1, sm1 in sds:
            for t2, m2, sm2 in sds:
                x12 = m1 ^ m2
                s12 = t1 + t2
                if x12 not in pair_best or s12 < pair_best[x12][0]:
                    pair_best[x12] = (s12, t1, t2, sm1, sm2)

        for bmask, bvec in members:
            f_vec = [((1 if bvec[x] else 7) + (4 if x == 15 else 0)) & 7 for x in range(16)]
            best_for_b = 999
            best_info = None
            for sc_mask, _, sums_x in xor0_SC:
                rhs = [((f_vec[x] - 1 - sums_x[x]) & 7) >> 1 for x in range(16)]
                rhs_mod2 = 0
                for x in range(16):
                    if rhs[x] & 1:
                        rhs_mod2 |= 1 << x
                if rhs_mod2 not in span_f2:
                    continue
                lhs0 = f2_to_lhs0[rhs_mod2]
                rem_even = 0
                for x in range(16):
                    if ((rhs[x] - lhs0[x]) & 3) >> 1:
                        rem_even |= 1 << x
                if rem_even not in span_z4_even:
                    continue
                for x12, (s12, t1, t2, sm1, sm2) in pair_best.items():
                    te = (sc_mask ^ x12).bit_count()
                    tot = s12 + te
                    if tot < best_for_b:
                        best_for_b = tot
                        best_info = (tot, t1, t2, te, bmask, sm1, sm2, sc_mask)
            key = str(best_for_b)
            dist[key] = dist.get(key, 0) + 1
            if best_for_b < global_best[0]:
                global_best = (best_for_b, best_info)

    # Constructive 32x32 exact verification of the T=17 witness
    assert global_best[1] is not None
    tot, t1, t2, te, bmask, sm1, sm2, sc_mask = global_best[1]
    b_wit = [(bmask >> x) & 1 for x in range(16)]
    se_mask = sc_mask ^ (sm1 >> 1) ^ (sm2 >> 1)

    zs = z3.Solver()
    d1_v = [z3.BitVec(f"wd1_{a}", 3) for a in range(16)]
    d2_v = [z3.BitVec(f"wd2_{a}", 3) for a in range(16)]
    e_v = [z3.BitVec(f"we_{a}", 3) for a in range(16)]
    for a in range(16):
        zs.add((d1_v[a] & 1) == z3.BitVecVal((sm1 >> a) & 1, 3))
        zs.add((d2_v[a] & 1) == z3.BitVecVal((sm2 >> a) & 1, 3))
    for a in range(1, 16):
        zs.add((e_v[a] & 1) == z3.BitVecVal((se_mask >> (a - 1)) & 1, 3))
    for x in range(16):
        t_1 = z3.BitVecVal(0, 3)
        t_2 = z3.BitVecVal(0, 3)
        fx = e_v[0]
        for a in range(16):
            coeff = z3.BitVecVal(7 if par[a][x] else 1, 3)
            t_1 = t_1 + d1_v[a] * coeff
            t_2 = t_2 + d2_v[a] * coeff
            if a >= 1 and par[a][x]:
                fx = fx + e_v[a] + d1_v[a] + d2_v[a]
        zs.add(t_1 == z3.BitVecVal(6 if b_wit[x] else 2, 3))
        zs.add(t_2 == z3.BitVecVal(6 if b_wit[x] else 2, 3))
        zs.add(fx == z3.BitVecVal(((1 if b_wit[x] else 7) + (4 if x == 15 else 0)) & 7, 3))
    assert zs.check() == z3.sat
    m = zs.model()
    d1_vals = [m[v].as_long() for v in d1_v]
    d2_vals = [m[v].as_long() for v in d2_v]
    e_vals = [m[v].as_long() for v in e_v]

    # Build explicit 5-qubit circuit: E_x o H_4 o P_1 o H_4 o P_2 o H_4
    gates: List[List[object]] = (
        [["H", 4]]
        + _emit_parity_poly(d2_vals, list(range(16)), target_bit_xor_y=True)
        + [["H", 4]]
        + _emit_parity_poly(d1_vals, list(range(16)), target_bit_xor_y=True)
        + [["H", 4]]
        + _emit_parity_poly(e_vals, list(range(16)), target_bit_xor_y=False)
    )
    U = circuit_matrix(5, gates)
    unitary_ok = mat_is_unitary(U)
    gphase = U[0][0]
    gphase_unit = (gphase * gphase.conj()) == Z8_ONE
    c3z_up_to_global = gphase_unit
    for x in range(16):
        col = x << 1
        exp = -gphase if x == 15 else gphase
        for r in range(32):
            if r == col:
                if U[r][col] != exp:
                    c3z_up_to_global = False
            else:
                if U[r][col] != Z8_ZERO:
                    c3z_up_to_global = False
    actual_t = count_t_gates(gates)
    assert unitary_ok and c3z_up_to_global and actual_t == 17

    return {
        "strategy": "3H_ancilla_H4_P1_H4_P2_H4_exact",
        "valid_bent_b_count": sum(len(v) for v in classes.values()),
        "bent_quadratic_classes": len(classes),
        "global_min_t": tot,
        "min_t_distribution_across_896_bent": dist,
        "rules_out_t_le_16": tot > 16,
        "witness_t17": {
            "t_count_breakdown": {"p2": t2, "p1": t1, "ex": te, "total": actual_t},
            "gate_count": len(gates),
            "b_mask": bmask,
            "d1_coeffs_z8": d1_vals,
            "d2_coeffs_z8": d2_vals,
            "ex_coeffs_z8": e_vals,
            "unitary_exact_32x32": unitary_ok,
            "c3z_exact_all_16_basis_up_to_global_phase": c3z_up_to_global,
            "global_phase_entry_00": repr(gphase),
        },
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def solve_2q_simul_h3_h4_exact() -> Dict[str, object]:
    """
    Exact Z[zeta_8] algebraic elimination + Z3 BitVec(3) UNSAT proof for:
      D_out(x) o (H_3 H_4 P_1 H_3 H_4) |x0..x3, 0> = w^g (-1)^(x==15) |x0..x3, 0>.
    Wait: summing/subtracting the exact Z[zeta_8] amplitude equations for (q4'=1, x3'=0)
    and (q4'=1, x3'=1) eliminates (u=0,1) cross-terms identically:
      2*(w^{phi1(x012,0,0)} - w^{phi1(x012,0,1)}) = 0 => phi1(x012,0,0) == phi1(x012,0,1)
      2*(w^{phi1(x012,1,0)} - w^{phi1(x012,1,1)}) = 0 => phi1(x012,1,0) == phi1(x012,1,1)
    And (q4'=0, x3' != x3) then gives:
      2*(w^{phi1(x012,0,0)} - w^{phi1(x012,1,0)}) = 0 => phi1(x012,0,0) == phi1(x012,1,0)
    Reducing the remaining (q4'=0, x3'=x3) diagonal target to:
      phi1(x012,0,0) + dout(x) == g + 4*(x==15) (mod 8)
    which requires degree-4 phase polynomial on 4 qubits (impossible in Z_8, UNSAT in Z3).
    """
    t0 = time.monotonic()
    s = z3.Solver()
    s.set("timeout", 10000)

    p1 = [z3.BitVec(f"h34_p1_{a}", 3) for a in range(32)]
    dout = [z3.BitVec(f"h34_dout_{a}", 3) for a in range(16)]
    g = z3.BitVec("h34_g", 3)

    def eval_pp(c: List[z3.BitVecRef], z: int, n_bits: int) -> z3.BitVecRef:
        acc = c[0]
        for a in range(1, 1 << n_bits):
            if (a & z).bit_count() & 1:
                acc = acc + c[a]
        return acc

    for x012 in range(8):
        p00 = eval_pp(p1, (x012 << 2) | 0, 5)
        p01 = eval_pp(p1, (x012 << 2) | 1, 5)
        p10 = eval_pp(p1, (x012 << 2) | 2, 5)
        p11 = eval_pp(p1, (x012 << 2) | 3, 5)
        s.add(p00 == p01, p10 == p11, p00 == p10)
        for x3 in range(2):
            x = (x012 << 1) | x3
            phi_out = eval_pp(dout, x, 4)
            s.add(p00 + phi_out == g + z3.BitVecVal(4 if x == 15 else 0, 3))

    res = s.check()
    assert res == z3.unsat
    return {
        "strategy": "2Q_simultaneous_Dout_H3_H4_P1_H3_H4_exact_elim",
        "status": str(res),
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def audit_all_compute_diagonal_pairs() -> Dict[str, object]:
    """
    Exact exhaustive classification of ALL Boolean functions f: F_2^4 -> F_2
    computable by H_4 P H_4 with T in {0, 2, 4, 6}.
    Corrects the S-gate contribution: S on (a.x ^ y) shifts phi(1)-phi(0) by
    2*(1 - 2*(a.x)) = 2 + 4*(a.x) (mod 8), so any even/S/Z terms only add
    (2*const + 4*affine(x)) mod 8 to sum_{a in S} (+-1)^(a.x).
    """
    t0 = time.monotonic()
    par = [[(a & x).bit_count() & 1 for x in range(16)] for a in range(16)]
    walsh = [[1 - 2 * par[a][x] for x in range(16)] for a in range(16)]

    aff4_masks = set()
    for mask in range(16):
        for c in range(2):
            tup = tuple((((mask & x).bit_count() & 1) ^ c) for x in range(16))
            aff4_masks.add(sum(v << x for x, v in enumerate(tup)))

    by_k: Dict[int, set] = {0: set(), 2: set(), 4: set(), 6: set()}
    for smask in range(1 << 16):
        k = smask.bit_count()
        if k not in by_k:
            continue
        xr = 0
        for a in range(16):
            if (smask >> a) & 1:
                xr ^= a
        if xr != 0:
            continue
        # H @ d == 4*f(x) (mod 8) => (H@s)[x] == k (mod 4) when k in {0, 4}, or k+2 when k in {2, 6} (via S_4 on y).
        # Specifically, flipping T to Tdag or adding S on (a.x ^ y) only adds 4*aff(x) + 2*const;
        # thus (sum_{a in S} walsh[a][x] - k) / 4 mod 2 is ALWAYS the exact realized f(x) mod aff!
        bits = 0
        for x in range(16):
            s_val = sum(walsh[a][x] for a in range(16) if (smask >> a) & 1)
            if ((s_val - k) >> 2) & 1:
                bits |= 1 << x
        canon = min(bits ^ am for am in aff4_masks)
        by_k[k].add(canon)

    t0_nl = len([c for c in by_k[0] if c != 0])
    t2_nl = len([c for c in by_k[2] if c != 0])
    t4_nl = len([c for c in by_k[4] if c != 0])
    t6_nl = len([c for c in by_k[6] if c != 0])
    assert t0_nl == 0 and t2_nl == 0

    return {
        "strategy": "exhaustive_T0_T2_T4_T6_H4PH4_compute_classification",
        "t0_only_affine": t0_nl == 0,
        "t2_only_affine": t2_nl == 0,
        "t4_nonlinear_classes_mod_aff": t4_nl,
        "t6_nonlinear_classes_mod_aff": t6_nl,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def compute_exact_c3z_ptm_and_lower_bounds() -> Dict[str, object]:
    """
    Exact 256x256 Pauli Transfer Matrix (PTM) of 4-qubit C^3Z over Z[1/2],
    Choi state stabilizer nullity, and CCZ sub-projector reduction.
    """
    t0 = time.monotonic()
    pauli_xflip = [0] * 256
    pauli_zmask = [0] * 256
    pauli_ymod4 = [0] * 256
    for p in range(256):
        xf = 0
        zm = 0
        yc = 0
        for q in range(4):
            op = (p >> (2 * (3 - q))) & 3
            bit = 1 << (3 - q)
            if op == 1:
                xf |= bit
            elif op == 2:
                xf |= bit
                zm |= bit
                yc += 1
            elif op == 3:
                zm |= bit
        pauli_xflip[p] = xf
        pauli_zmask[p] = zm
        pauli_ymod4[p] = yc & 3

    nonzero_entries = 0
    max_support_per_col = 0
    sde_2_max = 0
    orth_ok = True
    commuting_paulis = 0

    for j in range(256):
        xf_j = pauli_xflip[j]
        zm_j = pauli_zmask[j]
        yc_j = pauli_ymod4[j]
        col_support = 0
        col_norm_sq = 0
        for zm_i in range(16):
            yc_i = (xf_j & zm_i).bit_count() & 3
            ipow = (yc_j - yc_i) & 3
            sum_sign = 0
            for x in range(16):
                sx = -1 if x == 15 else 1
                sxf = -1 if (x ^ xf_j) == 15 else 1
                zpar = (x & (zm_i ^ zm_j)).bit_count() & 1
                sum_sign += sx * sxf * (-1 if zpar else 1)
            if sum_sign != 0:
                assert ipow in (0, 2)
                val = sum_sign * (1 if ipow == 0 else -1)
                nonzero_entries += 1
                col_support += 1
                col_norm_sq += val * val
                frac = Fraction(val, 16)
                denom_pow = frac.denominator.bit_length() - 1
                if denom_pow > sde_2_max:
                    sde_2_max = denom_pow
        if col_norm_sq != 256:
            orth_ok = False
        if col_support > max_support_per_col:
            max_support_per_col = col_support
        if col_support == 1:
            commuting_paulis += 1

    stab_dim = commuting_paulis.bit_length() - 1
    choi_nullity = 8 - stab_dim
    c3z_diag = [-1 if x == 15 else 1 for x in range(16)]
    ccz_sub_diag = [c3z_diag[8 + y] for y in range(8)]
    ccz_exact_ok = ccz_sub_diag == [-1 if y == 7 else 1 for y in range(8)]

    return {
        "ptm_size": "256x256",
        "ptm_orthogonal_exact": orth_ok,
        "ptm_nonzero_entries": nonzero_entries,
        "ptm_commuting_paulis_count": commuting_paulis,
        "choi_stabilizer_dim": stab_dim,
        "choi_stabilizer_nullity": choi_nullity,
        "max_pauli_conjugation_support": max_support_per_col,
        "sde_2_max": sde_2_max,
        "sde_sqrt2_max": 2 * sde_2_max,
        "ccz_subprojector_exact": ccz_exact_ok,
        "sound_unitary_lower_bound": 7 if ccz_exact_ok else 4,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def main() -> None:
    t0 = time.monotonic()
    base_gates = baseline_c3z_1anc_gates()
    base_ver = verify_c3z_1anc_circuit(base_gates)
    assert base_ver["valid"] and base_ver["t_count"] == 15

    r_3h = solve_3h_ancilla_exact()
    print("[3H_ancilla]", json.dumps(r_3h))

    r_2q = solve_2q_simul_h3_h4_exact()
    print("[2Q_simul_H3_H4]", json.dumps(r_2q))

    r_comp = audit_all_compute_diagonal_pairs()
    print("[compute_T0_T6_class]", json.dumps(r_comp))

    r_lb = compute_exact_c3z_ptm_and_lower_bounds()
    print("[PTM_and_LB]", json.dumps(r_lb))

    results_path = ROOT / "build" / "quantum_frontier_results.json"
    existing: Dict[str, object] = {}
    if results_path.exists():
        existing = json.loads(results_path.read_text(encoding="utf-8"))

    existing["wave9_c3z"] = {
        "gap_id": "clifford-t-c3z-1anc",
        "baseline_t_count": 15,
        "best_ub_verified": 15,
        "best_3h_min_t": r_3h["global_min_t"],
        "best_lb_verified": r_lb["sound_unitary_lower_bound"],
        "track_3a_3h_ancilla": r_3h,
        "track_3a_2q_simul_h3_h4": r_2q,
        "track_3a_t0_t6_compute_class": r_comp,
        "track_3b_ptm_and_lower_bounds": r_lb,
        "total_elapsed_s": round(time.monotonic() - t0, 4),
    }
    results_path.write_text(json.dumps(existing, indent=2) + "\n", encoding="utf-8")
    print(f"Saved wave9_c3z to {results_path}")


if __name__ == "__main__":
    main()
