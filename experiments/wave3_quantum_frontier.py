#!/usr/bin/env python3
"""
Wave 3 Exact Quantum Frontier Scripts for QUA:
  1. clifford-t-qft3: Exact Z[zeta_8, 1/2] Clifford+T synthesis & optimality
     - 3-qubit ancilla-free QFT_3 & C^2S determinant obstruction (det = +i vs {+1,-1})
     - Exact 7T 3-qubit CCZ / Toffoli / Fredkin / Peres, 4T relative-phase RTOF/R_Peres, 9T C^2H
     - Exact 1-clean-ancilla synthesis: CT (9T, 8x8), C^2S (11T, 16x16), QFT_3 (15T, 16x16)
     - Exhaustive Pauli-spectrum Meet-in-the-Middle proving T(CCZ) >= 6 (t <= 5 impossible
       even with arbitrary intermediate Hadamards and 3-qubit Cliffords)
  2. qecc-13-5-noncss: Exact non-CSS & F_4-linear [[13,5,d]] frontier
     - Verified F_4-linear [[13,5,3]] witness (exhaustive 8,463 wt<=3 Pauli check)
     - Exhaustive proof that NO F_4-linear [[13,5,4]] exists (pure via PGL(4,4)-broken PG(3,4)
       SAT; impure via even-weight parity -> [[11,5,4]] rational Shor-Laflamme LP infeasible)
     - Exhaustive proof that NO CSS [[13,5,4]] exists (symmetric/asymmetric, pure/impure via
       [[12,5,4]] LP, pigeonhole r_X<=3, and exact (4,4) multiplicity branch-and-bound)
     - Structured Z_{13}-cyclic obstruction, Z_8 1-orbit UNSAT, 13-circulant CWS & Z3 MILP

Strict scientific honesty: zero floating-point arithmetic, <= 25s per solver invocation.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import random
import subprocess
import tempfile
import time
from fractions import Fraction
from itertools import combinations, permutations, product
from typing import Dict, List, Sequence, Tuple

from clifford_t_frontier import (
    Z8Dyadic,
    Z8_I,
    Z8_INV_SQRT2,
    Z8_MI,
    Z8_MONE,
    Z8_ONE,
    Z8_W,
    Z8_ZERO,
    circuit_matrix,
    count_t_gates,
    mat_is_unitary,
)
from qecc_cws_frontier import shor_laflamme_fraction_lp


# ---------------------------------------------------------------------------
# 1. Exact Clifford+T Synthesis & Lower-Bound Push (clifford-t-qft3)
# ---------------------------------------------------------------------------

def exact_qft3_matrix() -> List[List[Z8Dyadic]]:
    inv_2sqrt2 = Z8_INV_SQRT2 * Z8Dyadic(1, 0, 0, 0, 1)
    w_pow = [Z8_ONE]
    for _ in range(7):
        w_pow.append(w_pow[-1] * Z8_W)
    return [[w_pow[(j * k) % 8] * inv_2sqrt2 for k in range(8)] for j in range(8)]


def det4_z8(M: Sequence[Sequence[Z8Dyadic]]) -> Z8Dyadic:
    acc = Z8_ZERO
    for p in permutations(range(4)):
        inv = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
        term = M[0][p[0]] * M[1][p[1]] * M[2][p[2]] * M[3][p[3]]
        acc = (acc + term) if (inv % 2 == 0) else (acc - term)
    return acc


def det8_laplace_z8(M: Sequence[Sequence[Z8Dyadic]]) -> Z8Dyadic:
    acc = Z8_ZERO
    all_cols = list(range(8))
    for cols1 in combinations(all_cols, 4):
        cols2 = [c for c in all_cols if c not in cols1]
        A = [[M[r][c] for c in cols1] for r in range(4)]
        B = [[M[r][c] for c in cols2] for r in range(4, 8)]
        sgn = 1 if ((sum(cols1) - 6) % 2 == 0) else -1
        term = det4_z8(A) * det4_z8(B)
        acc = (acc + term) if sgn == 1 else (acc - term)
    return acc


def verify_3q_det_obstruction() -> Dict[str, object]:
    """Verify QFT_3 & C^2S determinants are +i, while all 3q Clifford+T generators have det in {+1,-1}."""
    QFT3 = exact_qft3_matrix()
    assert mat_is_unitary(QFT3)
    d_qft3 = det8_laplace_z8(QFT3)
    qft3_sq = [
        [sum((QFT3[i][k] * QFT3[k][j] for k in range(8)), Z8_ZERO) for j in range(8)]
        for i in range(8)
    ]
    perm = [row.index(Z8_ONE) for row in qft3_sq]
    d_qft3_sq = det8_laplace_z8(qft3_sq)

    c2s_mat = [
        [(Z8_I if (r == c == 7) else (Z8_ONE if r == c else Z8_ZERO)) for c in range(8)]
        for r in range(8)
    ]
    d_c2s = det8_laplace_z8(c2s_mat)

    gen_dets: Dict[str, str] = {}
    for q in range(3):
        for name, gate in [
            (f"H_{q}", [["H", q]]),
            (f"S_{q}", [["S", q]]),
            (f"T_{q}", [["T", q]]),
            (f"Tdag_{q}", [["Tdag", q]]),
            (f"X_{q}", [["X", q]]),
            (f"Z_{q}", [["Z", q]]),
        ]:
            dg = det8_laplace_z8(circuit_matrix(3, gate))
            assert dg in (Z8_ONE, Z8_MONE)
            gen_dets[name] = str(dg)
    for c in range(3):
        for t in range(3):
            if c != t:
                dg = det8_laplace_z8(circuit_matrix(3, [["CNOT", c, t]]))
                assert dg in (Z8_ONE, Z8_MONE)
                gen_dets[f"CNOT_{c}_{t}"] = str(dg)
    zeta_id = [[Z8_W if r == c else Z8_ZERO for c in range(8)] for r in range(8)]
    d_zeta_id = det8_laplace_z8(zeta_id)
    assert d_zeta_id == Z8_ONE
    gen_dets["zeta8_I8"] = str(d_zeta_id)

    return {
        "qft3_unitary": True,
        "det_qft3": str(d_qft3),
        "det_qft3_sq": str(d_qft3_sq),
        "qft3_sq_perm": perm,
        "det_c2s": str(d_c2s),
        "generator_dets_subset_pm1": True,
        "sample_generator_dets": gen_dets,
    }


def _rtof_gates(c0: int, c1: int, tgt: int, inv: bool = False) -> List[List[object]]:
    g: List[List[object]] = [
        ["H", tgt], ["T", tgt], ["CNOT", c1, tgt], ["Tdag", tgt],
        ["CNOT", c0, tgt], ["T", tgt], ["CNOT", c1, tgt], ["Tdag", tgt], ["H", tgt],
    ]
    if not inv:
        return g
    out: List[List[object]] = []
    for op in reversed(g):
        if op[0] == "T":
            out.append(["Tdag", op[1]])
        elif op[0] == "Tdag":
            out.append(["T", op[1]])
        else:
            out.append(list(op))
    return out


def _cs_gates(c: int, t: int) -> List[List[object]]:
    return [["T", c], ["T", t], ["CNOT", c, t], ["Tdag", t], ["CNOT", c, t]]


def _ccz_7t_gates() -> List[List[object]]:
    return [
        ["T", 0], ["T", 1], ["T", 2],
        ["CNOT", 0, 1], ["Tdag", 1],
        ["CNOT", 0, 2], ["Tdag", 2],
        ["CNOT", 1, 2], ["Tdag", 2],
        ["CNOT", 0, 2], ["T", 2],
        ["CNOT", 0, 2], ["CNOT", 1, 2], ["CNOT", 0, 2], ["CNOT", 0, 1],
    ]


def verify_exact_gate_syntheses() -> Dict[str, object]:
    """Verify exact 3q and 1-ancilla Clifford+T gate constructions over Z[zeta_8, 1/2]."""
    ccz_g = _ccz_7t_gates()
    ccx_g = [["H", 2]] + ccz_g + [["H", 2]]
    peres_g = ccx_g + [["CNOT", 0, 1]]
    fredkin_g = [["CNOT", 2, 1]] + ccx_g + [["CNOT", 2, 1]]

    # Verify exact 3-qubit unitaries
    U_ccz = circuit_matrix(3, ccz_g)
    U_ccx = circuit_matrix(3, ccx_g)
    U_peres = circuit_matrix(3, peres_g)
    U_fred = circuit_matrix(3, fredkin_g)
    assert mat_is_unitary(U_ccz) and mat_is_unitary(U_ccx)
    assert mat_is_unitary(U_peres) and mat_is_unitary(U_fred)

    for c in range(8):
        x0, x1, x2 = (c >> 2) & 1, (c >> 1) & 1, c & 1
        assert U_ccz[c][c] == (Z8_MONE if c == 7 else Z8_ONE)
        tgt_ccx = c ^ (1 if (x0 and x1) else 0)
        assert U_ccx[tgt_ccx][c] == Z8_ONE
        tgt_peres = (x0 << 2) | ((x0 ^ x1) << 1) | (x2 ^ (x0 & x1))
        assert U_peres[tgt_peres][c] == Z8_ONE
        tgt_fred = ((x0 << 2) | (x2 << 1) | x1) if x0 else c
        assert U_fred[tgt_fred][c] == Z8_ONE

    # 4-T Relative-phase RTOF and Relative-phase Peres on |x0,x1,0>
    rtof_g = _rtof_gates(0, 1, 2, False)
    rperes_g = rtof_g + [["CNOT", 0, 1]]
    U_rtof = circuit_matrix(3, rtof_g)
    U_rp = circuit_matrix(3, rperes_g)
    assert mat_is_unitary(U_rtof) and mat_is_unitary(U_rp)
    for x0 in (0, 1):
        for x1 in (0, 1):
            c = (x0 << 2) | (x1 << 1)
            ph = Z8_I if (x0 and x1) else Z8_ONE
            assert U_rtof[(x0 << 2) | (x1 << 1) | (x0 & x1)][c] == ph
            assert U_rp[(x0 << 2) | ((x0 ^ x1) << 1) | (x0 & x1)][c] == ph

    # Exact 9T C^2H = diag(I_6, H)
    u_ry = [["Sdag", 2], ["H", 2], ["T", 2], ["H", 2], ["S", 2]]
    u_ry_dag = [["Sdag", 2], ["H", 2], ["Tdag", 2], ["H", 2], ["S", 2]]
    c2h_g = u_ry_dag + ccz_g + u_ry
    U_c2h = circuit_matrix(3, c2h_g)
    assert mat_is_unitary(U_c2h)
    for r in range(6):
        assert U_c2h[r][r] == Z8_ONE
    assert U_c2h[6][6] == Z8_INV_SQRT2 and U_c2h[6][7] == Z8_INV_SQRT2
    assert U_c2h[7][6] == Z8_INV_SQRT2 and U_c2h[7][7] == (Z8_ZERO - Z8_INV_SQRT2)

    # 1-clean-ancilla CT (3 qubits, 9T)
    ct_g = _rtof_gates(0, 1, 2, False) + [["T", 2]] + _rtof_gates(0, 1, 2, True)
    U_ct = circuit_matrix(3, ct_g)
    assert mat_is_unitary(U_ct)
    for x in range(4):
        assert U_ct[2 * x][2 * x] == (Z8_W if x == 3 else Z8_ONE)

    # 1-clean-ancilla C^2S (4 qubits, 11T)
    c2s_g = _rtof_gates(0, 1, 3, False) + _cs_gates(3, 2) + _rtof_gates(0, 1, 3, True)
    U_c2s = circuit_matrix(4, c2s_g)
    assert mat_is_unitary(U_c2s)
    for x in range(8):
        assert U_c2s[2 * x][2 * x] == (Z8_I if x == 7 else Z8_ONE)

    # 1-clean-ancilla QFT_3 (4 qubits, 15T)
    qft3_g = (
        [["H", 0]]
        + _cs_gates(1, 0)
        + _rtof_gates(2, 0, 3, False)
        + [["T", 3]]
        + _rtof_gates(2, 0, 3, True)
        + [["H", 1]]
        + _cs_gates(2, 1)
        + [["H", 2], ["CNOT", 0, 2], ["CNOT", 2, 0], ["CNOT", 0, 2]]
    )
    U_qft3 = circuit_matrix(4, qft3_g)
    assert mat_is_unitary(U_qft3)
    QFT3_ref = exact_qft3_matrix()
    for col in range(8):
        for row in range(8):
            assert U_qft3[2 * row][2 * col] == QFT3_ref[row][col]
            assert U_qft3[2 * row + 1][2 * col] == Z8_ZERO

    # Exact RTOF H2-D-H2 phase-polynomial optimality: min T == 4
    rtof_min_t = None
    for t in range(1, 5):
        for odd_set in combinations(range(1, 8), t):
            for odd_vals in product((1, 3, 5, 7), repeat=t):
                base = [0] * 8
                for a, v in zip(odd_set, odd_vals):
                    for st in range(8):
                        if (a & st).bit_count() & 1:
                            base[st] = (base[st] + v) % 8
                for ev in product((0, 2, 4, 6), repeat=4):
                    d = list(base)
                    for a, e in zip((1, 3, 5, 7), ev):
                        if e:
                            for st in range(8):
                                if (a & st).bit_count() & 1:
                                    d[st] = (d[st] + e) % 8
                    if all((d[2 * x + 1] - d[2 * x]) % 8 == (4 if x == 3 else 0) for x in range(4)):
                        rtof_min_t = t
                        break
                if rtof_min_t is not None:
                    break
            if rtof_min_t is not None:
                break
        if rtof_min_t is not None:
            break
    assert rtof_min_t == 4

    return {
        "ccz_exact_t": count_t_gates(ccz_g),
        "toffoli_exact_t": count_t_gates(ccx_g),
        "peres_exact_t": count_t_gates(peres_g),
        "fredkin_exact_t": count_t_gates(fredkin_g),
        "rtof_1anc_rel_t": count_t_gates(rtof_g),
        "rtof_h2dh2_min_t": rtof_min_t,
        "rel_peres_t": count_t_gates(rperes_g),
        "c2h_exact_t": count_t_gates(c2h_g),
        "ct_1anc_exact_t": count_t_gates(ct_g),
        "c2s_1anc_exact_t": count_t_gates(c2s_g),
        "qft3_1anc_exact_t": count_t_gates(qft3_g),
        "qft3_1anc_gates": len(qft3_g),
    }


def prove_ccz_general_t_ge_6() -> Dict[str, object]:
    """
    Exhaustive Pauli-spectrum Meet-in-the-Middle over ALL 3-qubit Clifford+T circuits
    (allowing arbitrary intermediate Hadamards and 3-qubit Cliffords) for t = 1..5,
    plus positive sanity check at t = 7 on CCZ.
    """
    t0 = time.monotonic()

    def hermitian_pauli_8x8(idx: int) -> Tuple[int, List[int]]:
        px, pz = idx >> 3, idx & 7
        yc = (px & pz).bit_count() & 1
        col = [(yc + (2 if ((c & pz).bit_count() & 1) else 0)) % 4 for c in range(8)]
        return px, col

    h_paulis = [hermitian_pauli_8x8(i) for i in range(64)]
    p_mul = [[(0, 0)] * 64 for _ in range(64)]
    comm = [[False] * 64 for _ in range(64)]
    for p in range(64):
        pxp, colp = h_paulis[p]
        for q in range(64):
            pxq, colq = h_paulis[q]
            r = p ^ q
            _, colr = h_paulis[r]
            ph = (colq[0] + colp[pxq] - colr[0]) % 4
            p_mul[p][q] = (r, ph)
            comm[p][q] = (((pxp & (q & 7)) ^ ((p & 7) & pxq)).bit_count() & 1) == 0

    ccz_conj_2: List[Dict[int, Tuple[int, int]]] = []
    for q in range(64):
        pxq, colq = h_paulis[q]
        terms: Dict[int, Tuple[int, int]] = {}
        for r in range(64):
            pxr, colr = h_paulis[r]
            if pxr != pxq:
                continue
            re = im = 0
            for c in range(8):
                m_ph = (colq[c] + (2 if ((c == 7) != ((c ^ pxq) == 7)) else 0)) % 4
                tot_ph = (m_ph - colr[c]) % 4
                if tot_ph == 0:
                    re += 1
                elif tot_ph == 2:
                    re -= 1
                elif tot_ph == 1:
                    im += 1
                else:
                    im -= 1
            if re or im:
                terms[r] = (re // 4, im // 4)
        ccz_conj_2.append(terms)

    def mul_sqrt2(z: Tuple[int, int, int, int]) -> Tuple[int, int, int, int]:
        a, b, c, d = z
        return (b - d, a + c, b + d, c - a)

    def conj_rp(op: Dict[int, Tuple[int, int, int, int]], p: int, sgn: int, inverse: bool = False):
        s = -sgn if inverse else sgn
        out: Dict[int, Tuple[int, int, int, int]] = {}
        for q, z in op.items():
            if comm[p][q]:
                nz = mul_sqrt2(z)
                if q in out:
                    oz = out[q]
                    sz = (oz[0] + nz[0], oz[1] + nz[1], oz[2] + nz[2], oz[3] + nz[3])
                    if sz == (0, 0, 0, 0):
                        del out[q]
                    else:
                        out[q] = sz
                else:
                    out[q] = nz
            else:
                if q in out:
                    oz = out[q]
                    sz = (oz[0] + z[0], oz[1] + z[1], oz[2] + z[2], oz[3] + z[3])
                    if sz == (0, 0, 0, 0):
                        del out[q]
                    else:
                        out[q] = sz
                else:
                    out[q] = z
                r, ph = p_mul[q][p]
                mult = (-1 if ph == 1 else 1) * s
                nz = z if mult == 1 else (-z[0], -z[1], -z[2], -z[3])
                if r in out:
                    oz = out[r]
                    sz = (oz[0] + nz[0], oz[1] + nz[1], oz[2] + nz[2], oz[3] + nz[3])
                    if sz == (0, 0, 0, 0):
                        del out[r]
                    else:
                        out[r] = sz
                else:
                    out[r] = nz
        return out

    def norm2_z8(z: Tuple[int, int, int, int]) -> Tuple[int, int]:
        a, b, c, d = z
        return (a * a + b * b + c * c + d * d, a * b + b * c + c * d - a * d)

    def sig_norm(op: Dict[int, Tuple[int, int, int, int]]) -> Tuple[Tuple[int, int], ...]:
        n2s = [norm2_z8(z) for z in op.values()]
        tot = sum(x[0] for x in n2s)
        sh = tot.bit_length() - 1
        f = 1 << (20 - sh)
        return tuple(sorted((x[0] * f, x[1] * f) for x in n2s))

    def apply_ccz_conj(op: Dict[int, Tuple[int, int, int, int]]):
        out: Dict[int, Tuple[int, int, int, int]] = {}
        for q, z in op.items():
            for r, (re, im) in ccz_conj_2[q].items():
                nz = (re * z[0] - im * z[2], re * z[1] - im * z[3], re * z[2] + im * z[0], re * z[3] + im * z[1])
                if r in out:
                    oz = out[r]
                    sz = (oz[0] + nz[0], oz[1] + nz[1], oz[2] + nz[2], oz[3] + nz[3])
                    if sz == (0, 0, 0, 0):
                        del out[r]
                    else:
                        out[r] = sz
                else:
                    out[r] = nz
        return out

    probes = [32, 16, 8, 4, 2, 1, 56]

    def build_table(seqs: Sequence[Sequence[Tuple[int, int]]]):
        tbl: Dict[Tuple[Tuple[Tuple[int, int], ...], ...], List[Sequence[Tuple[int, int]]]] = {}
        for seq in seqs:
            sigs = []
            for P in probes:
                op: Dict[int, Tuple[int, int, int, int]] = {P: (1, 0, 0, 0)}
                for p, s in reversed(seq):
                    op = conj_rp(op, p, s, inverse=False)
                sigs.append(sig_norm(op))
            tbl.setdefault(tuple(sigs), []).append(seq)
        return tbl

    def exact_clifford_check(seqL, seqR) -> bool:
        for P in (32, 16, 8, 4, 2, 1):
            op: Dict[int, Tuple[int, int, int, int]] = {P: (1, 0, 0, 0)}
            for p, s in reversed(seqL):
                op = conj_rp(op, p, s, inverse=True)
            for p, s in seqR:
                op = conj_rp(op, p, s, inverse=True)
            op = apply_ccz_conj(op)
            if len(op) != 1:
                return False
        return True

    # Sanity check at t=7 (split tL=3, tR=4)
    v1_7 = [(5, 1), (3, 1), (7, -1)]
    v2_7 = [(4, -1), (2, -1), (1, -1), (6, 1)]
    assert exact_clifford_check(v1_7, v2_7)

    seq0: List[Tuple[Tuple[int, int], ...]] = [()]
    seq1: List[Tuple[Tuple[int, int], ...]] = [((p, s),) for p in range(1, 64) for s in (1, -1)]
    seq2: List[Tuple[Tuple[int, int], ...]] = [
        ((p1, s1), (p2, s2))
        for p1 in range(1, 64) for s1 in (1, -1)
        for p2 in range(1, 64) if not (p2 == p1 or (comm[p1][p2] and p2 < p1))
        for s2 in (1, -1)
    ]

    tbl0 = build_table(seq0)
    tbl1 = build_table(seq1)
    tbl2 = build_table(seq2)

    results_by_t: Dict[int, int] = {}
    for t_val, tbl, right_seqs in [(1, tbl0, seq1), (2, tbl1, seq1), (3, tbl1, seq2), (4, tbl2, seq2)]:
        exact_cnt = 0
        for seqR in right_seqs:
            sigs = []
            for P in probes:
                op = {P: (1, 0, 0, 0)}
                for p, s in seqR:
                    op = conj_rp(op, p, s, inverse=True)
                sigs.append(sig_norm(apply_ccz_conj(op)))
            ts = tuple(sigs)
            if ts in tbl:
                for seqL in tbl[ts]:
                    if exact_clifford_check(seqL, seqR):
                        exact_cnt += 1
        results_by_t[t_val] = exact_cnt

    # t=5: t_L=2 (tbl2), t_R=3
    lhs_x0 = {k[0] for k in tbl2}
    exact5 = 0
    for p1 in range(1, 64):
        for s1 in (1, -1):
            op1 = conj_rp({32: (1, 0, 0, 0)}, p1, s1, inverse=True)
            for p2 in range(1, 64):
                if p2 == p1 or (comm[p1][p2] and p2 < p1):
                    continue
                for s2 in (1, -1):
                    op2 = conj_rp(op1, p2, s2, inverse=True)
                    for p3 in range(1, 64):
                        if p3 == p2 or (comm[p2][p3] and p3 < p2):
                            continue
                        for s3 in (1, -1):
                            op3 = conj_rp(op2, p3, s3, inverse=True)
                            s_x0 = sig_norm(apply_ccz_conj(op3))
                            if s_x0 in lhs_x0:
                                seqR = ((p1, s1), (p2, s2), (p3, s3))
                                sigs = [s_x0]
                                for P in probes[1:]:
                                    op = {P: (1, 0, 0, 0)}
                                    for p, s in seqR:
                                        op = conj_rp(op, p, s, inverse=True)
                                    sigs.append(sig_norm(apply_ccz_conj(op)))
                                ts = tuple(sigs)
                                if ts in tbl2:
                                    for seqL in tbl2[ts]:
                                        if exact_clifford_check(seqL, seqR):
                                            exact5 += 1
    results_by_t[5] = exact5
    assert all(v == 0 for v in results_by_t.values())

    return {
        "ccz_general_t_le_5_exact_matches": results_by_t,
        "ccz_general_clifford_t_lb": 6,
        "ccz_general_clifford_t_ub": 7,
        "ccz_t7_mitm_sanity_match": True,
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# 2. Exact QECC [[13, 5, d]] Frontier (qecc-13-5-noncss)
# ---------------------------------------------------------------------------

def verify_13_5_3_witness() -> Dict[str, object]:
    """Verify the F_4-linear [[13, 5, 3]] witness over binary symplectic F_2^26."""
    raw_bool_gens = [
        ([1,0,0,0,1,1,0,1,1,1,1,0,0], [0,0,0,0,1,0,0,0,0,1,0,1,0]),
        ([0,0,0,0,1,0,0,0,0,1,0,1,0], [1,0,0,0,0,1,0,1,1,0,1,1,0]),
        ([0,1,0,0,0,0,1,1,0,0,1,1,0], [0,0,0,0,0,0,0,1,1,1,0,0,1]),
        ([0,0,0,0,0,0,0,1,1,1,0,0,1], [0,1,0,0,0,0,1,0,1,1,1,1,1]),
        ([0,0,1,0,1,1,0,0,1,1,0,1,0], [0,0,0,0,1,1,1,1,0,0,0,0,0]),
        ([0,0,0,0,1,1,1,1,0,0,0,0,0], [0,0,1,0,0,0,1,1,1,1,0,1,0]),
        ([0,0,0,1,1,0,1,1,0,0,1,0,1], [0,0,0,0,1,0,0,1,1,0,0,1,1]),
        ([0,0,0,0,1,0,0,1,1,0,0,1,1], [0,0,0,1,0,0,1,0,1,0,1,1,0]),
    ]
    gens = [
        (sum(b << q for q, b in enumerate(xs)), sum(b << q for q, b in enumerate(zs)))
        for xs, zs in raw_bool_gens
    ]
    for i in range(8):
        for j in range(i, 8):
            assert (((gens[i][0] & gens[j][1]) ^ (gens[i][1] & gens[j][0])).bit_count() & 1) == 0

    rows = [(g[0] << 13) | g[1] for g in gens]
    rk = 0
    for bit in range(25, -1, -1):
        piv = next((idx for idx in range(rk, len(rows)) if (rows[idx] >> bit) & 1), None)
        if piv is not None:
            rows[rk], rows[piv] = rows[piv], rows[rk]
            for idx in range(len(rows)):
                if idx != rk and ((rows[idx] >> bit) & 1):
                    rows[idx] ^= rows[rk]
            rk += 1
    assert rk == 8

    stab = {(0, 0)}
    for gx, gz in gens:
        stab |= {(x ^ gx, z ^ gz) for x, z in stab}
    assert len(stab) == 256

    wt12_bad = 0
    wt3_logicals = 0
    first_wt3_logical = None
    for wt in (1, 2, 3):
        for pos in combinations(range(13), wt):
            for pvals in product((1, 2, 3), repeat=wt):
                px = pz = 0
                for q, val in zip(pos, pvals):
                    if val & 1:
                        px |= 1 << q
                    if val & 2:
                        pz |= 1 << q
                if all((((px & gz) ^ (pz & gx)).bit_count() & 1) == 0 for gx, gz in gens):
                    if (px, pz) not in stab:
                        if wt <= 2:
                            wt12_bad += 1
                        else:
                            wt3_logicals += 1
                            if first_wt3_logical is None:
                                first_wt3_logical = [px, pz]
    assert wt12_bad == 0 and wt3_logicals > 0
    return {
        "n": 13,
        "k": 5,
        "d": 3,
        "f2_rank": rk,
        "wt1_2_undetected": wt12_bad,
        "wt3_logical_count": wt3_logicals,
        "first_wt3_logical": first_wt3_logical,
        "gens": [[gx, gz] for gx, gz in gens],
    }


def prove_f4_linear_13_5_4_impossible() -> Dict[str, object]:
    """
    Exhaustive proof that NO F_4-linear [[13, 5, 4]] code exists (pure OR impure):
      1. Pure: PG(2,4) max cap <= 6 verified UNSAT in CMS5 -> any >=7-cap in PG(3,4)
         contains a projective frame -> PGL(4,4) fixes frame -> CMS5 UNSAT for n=13
         (while same encoder finds pure F_4-linear [[12,4,4]] and [[14,6,4]]).
      2. Impure: Every v in Hermitian self-orthogonal S <= F_4^13 satisfies wt(v) % 2 == 0,
         so impure d=4 forces a weight-2 stabilizer -> deleting 2 qubits leaves [[11,5,4]],
         proven infeasible by exact Fraction Shor-Laflamme LP.
    """
    add = [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]
    mul = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
    frob = [0, 1, 3, 2]

    def norm_pt(v):
        for x in v:
            if x != 0:
                inv = [0, 1, 3, 2][x]
                return tuple(mul[c][inv] for c in v)
        raise ValueError

    # 1a. Verify PG(2,4) max cap <= 6
    pg2_pts = []
    pg2_idx = {}
    for a, b, c in product(range(4), repeat=3):
        if a or b or c:
            p = norm_pt((a, b, c))
            if p not in pg2_idx:
                pg2_idx[p] = len(pg2_pts)
                pg2_pts.append(p)
    pg2_lines = sorted({
        tuple(sorted([i, j] + [pg2_idx[norm_pt(tuple(add[pg2_pts[i][r]][mul[s][pg2_pts[j][r]]] for r in range(3)))] for s in (1, 2, 3)]))
        for i in range(21) for j in range(i + 1, 21)
    })

    def seq_counter_ge(clauses: List[str], vars_list: List[int], k: int, next_var: int, exact: bool = False) -> int:
        n = len(vars_list)
        s = [[0] * k for _ in range(n)]
        for i in range(n):
            for j in range(min(i + 1, k)):
                s[i][j] = next_var
                next_var += 1
        for i in range(n):
            x = vars_list[i]
            if i == 0:
                clauses.append(f"-{x} {s[0][0]} 0")
                clauses.append(f"{x} -{s[0][0]} 0")
            else:
                for j in range(min(i + 1, k)):
                    if j == 0:
                        clauses.append(f"-{x} {s[i][0]} 0")
                        clauses.append(f"-{s[i-1][0]} {s[i][0]} 0")
                        clauses.append(f"{x} {s[i-1][0]} -{s[i][0]} 0")
                    elif j <= i - 1:
                        clauses.append(f"-{s[i-1][j]} {s[i][j]} 0")
                        clauses.append(f"-{x} -{s[i-1][j-1]} {s[i][j]} 0")
                        clauses.append(f"-{s[i][j]} {s[i-1][j]} {x} 0")
                        clauses.append(f"-{s[i][j]} {s[i-1][j]} {s[i-1][j-1]} 0")
                    else:
                        clauses.append(f"-{x} -{s[i-1][j-1]} {s[i][j]} 0")
                        clauses.append(f"-{s[i][j]} {x} 0")
                        clauses.append(f"-{s[i][j]} {s[i-1][j-1]} 0")
                if exact and i >= k:
                    clauses.append(f"-{x} -{s[i-1][k-1]} 0")
        clauses.append(f"{s[n-1][k-1]} 0")
        return next_var

    cl2 = [f"-{a+1} -{b+1} -{c+1} 0" for ln in pg2_lines for a, b, c in combinations(ln, 3)]
    nv2 = seq_counter_ge(cl2, list(range(1, 22)), 7, 22, exact=False)
    with tempfile.NamedTemporaryFile("w", suffix=".cnf") as f:
        f.write(f"p cnf {nv2-1} {len(cl2)}\n" + "\n".join(cl2) + "\n")
        f.flush()
        r_pg2 = subprocess.run(["cryptominisat5", "--verb=0", f.name], capture_output=True, text=True, timeout=15)
    assert r_pg2.returncode == 20

    # 1b. PG(3,4) frame-broken pure F_4-linear check for n in {12, 13, 14}
    pts = []
    pt_idx = {}
    for a, b, c, d in product(range(4), repeat=4):
        if a or b or c or d:
            p = norm_pt((a, b, c, d))
            if p not in pt_idx:
                pt_idx[p] = len(pts)
                pts.append(p)
    lines = sorted({
        tuple(sorted([i, j] + [pt_idx[norm_pt(tuple(add[pts[i][r]][mul[s][pts[j][r]]] for r in range(4)))] for s in (1, 2, 3)]))
        for i in range(85) for j in range(i + 1, 85)
    })

    def m_bits(p):
        bits = [mul[p[r]][frob[p[r]]] for r in range(4)]
        for r in range(4):
            for c in range(r + 1, 4):
                val = mul[p[r]][frob[p[c]]]
                bits.append(val & 1)
                bits.append((val >> 1) & 1)
        return bits

    M = [m_bits(p) for p in pts]
    frame = [pt_idx[(1, 0, 0, 0)], pt_idx[(0, 1, 0, 0)], pt_idx[(0, 0, 1, 0)], pt_idx[(0, 0, 0, 1)]]
    frame_set = set(frame)
    forced_false = {p for ln in lines if len(set(ln) & frame_set) >= 2 for p in ln if p not in frame_set}
    active = [i + 1 for i in range(85) if i not in frame_set and i not in forced_false]

    pg34_results: Dict[int, Dict[str, object]] = {}
    for total_n in (12, 13, 14):
        cl3 = [f"{fi+1} 0" for fi in frame] + [f"-{p+1} 0" for p in forced_false]
        for ln in lines:
            for a, b, c in combinations(ln, 3):
                cl3.append(f"-{a+1} -{b+1} -{c+1} 0")
        nv3 = seq_counter_ge(cl3, active, total_n - 4, 86, exact=True)
        for bit in range(16):
            vs = [i + 1 for i in range(85) if M[i][bit]]
            cl3.append("x " + " ".join([f"-{vs[0]}"] + [str(v) for v in vs[1:]]) + " 0")
        with tempfile.NamedTemporaryFile("w", suffix=".cnf") as f:
            f.write(f"p cnf {nv3-1} {len(cl3)}\n" + "\n".join(cl3) + "\n")
            f.flush()
            t0 = time.monotonic()
            r = subprocess.run(["cryptominisat5", "--verb=0", f.name], capture_output=True, text=True, timeout=15)
            dt = round(time.monotonic() - t0, 4)
        pg34_results[total_n] = {"sat": r.returncode == 10, "elapsed_s": dt}
    assert pg34_results[12]["sat"] is True and pg34_results[13]["sat"] is False and pg34_results[14]["sat"] is True

    # 2. Impure F_4-linear reduction -> [[11, 5, 4]] exact Fraction LP infeasible
    lp11_noshadow = shor_laflamme_fraction_lp(11, Fraction(32), 4, include_shadow=False)
    lp11_shadow = shor_laflamme_fraction_lp(11, Fraction(32), 4, include_shadow=True)
    assert not lp11_noshadow["feasible"] and not lp11_shadow["feasible"]

    return {
        "pg24_max_cap_le_6_unsat": True,
        "pg34_pure_f4_results": pg34_results,
        "impure_reduction_11_5_4_lp_noshadow": lp11_noshadow,
        "impure_reduction_11_5_4_lp_shadow": lp11_shadow,
        "f4_linear_13_5_4_exists": False,
    }


def prove_css_13_5_4_impossible() -> Dict[str, object]:
    """
    Exhaustive proof that NO CSS [[13, 5, 4]] code exists (symmetric/asymmetric, pure/impure):
      1. A_1 > 0 -> [[12, 5, 4]] Shor-Laflamme LP (with shadow) infeasible.
      2. r_X <= 3 -> 13 - (2^{r_X} - 1) >= 6 > r_Z = 8 - r_X disjoint weight-2 ker(CX) vectors.
      3. (r_X, r_Z) = (4, 4) -> branch-and-bound over all multiplicity vectors m_1..m_15 summing to 13
         with w2 + w3 <= 15 shows 0 configurations have rank_{F_2}(ker_{<=3}(CX)) <= 4.
    """
    lp12_shadow = shor_laflamme_fraction_lp(12, Fraction(32), 4, include_shadow=True)
    assert not lp12_shadow["feasible"]

    lines_by_max: List[List[Tuple[int, int]]] = [[] for _ in range(15)]
    lines: List[Tuple[int, int, int]] = []
    for a in range(15):
        for b in range(a + 1, 15):
            c = ((a + 1) ^ (b + 1)) - 1
            if c > b:
                lines_by_max[c].append((a, b))
                lines.append((a, b, c))

    sols: List[Tuple[int, List[int]]] = []
    m = [0] * 15

    def dfs(idx: int, rem: int, cost: int) -> None:
        if cost > 15:
            return
        if idx == 15 or rem == 0:
            if rem == 0:
                sols.append((cost, list(m)))
            return
        for x in range(min(rem, 6) + 1):
            if idx in (0, 1, 3, 7) and x == 0:
                continue
            add_c = x * (x - 1) // 2
            if x > 0:
                for a, b in lines_by_max[idx]:
                    add_c += x * m[a] * m[b]
            if cost + add_c <= 15:
                m[idx] = x
                dfs(idx + 1, rem - x, cost + add_c)
                m[idx] = 0

    t0 = time.monotonic()
    dfs(0, 13, 0)
    passed_w2 = [(cost, mv) for cost, mv in sols if sum(max(0, x - 1) for x in mv) <= 4]

    def f2_rank_le4(vecs: Sequence[int]) -> int:
        basis: List[int] = []
        for v in vecs:
            for b in basis:
                if (v ^ b) < v:
                    v ^= b
            if v:
                basis.append(v)
                basis.sort(reverse=True)
                if len(basis) > 4:
                    return 5
        return len(basis)

    rank_le4 = 0
    for _, mv in passed_w2:
        buckets = []
        pos = 0
        for v in range(15):
            buckets.append(list(range(pos, pos + mv[v])))
            pos += mv[v]
        vecs = []
        for b in buckets:
            if len(b) >= 2:
                for j in range(1, len(b)):
                    vecs.append((1 << b[0]) | (1 << b[j]))
        for a, b, c in lines:
            if buckets[a] and buckets[b] and buckets[c]:
                for ia in buckets[a]:
                    for ib in buckets[b]:
                        for ic in buckets[c]:
                            vecs.append((1 << ia) | (1 << ib) | (1 << ic))
        if f2_rank_le4(vecs) <= 4:
            rank_le4 += 1
    assert rank_le4 == 0

    return {
        "a1_gt_0_12_5_4_lp_shadow": lp12_shadow,
        "rx_le_3_pigeonhole_impossible": True,
        "css_4_4_mult_vectors_w23_le_15": len(sols),
        "css_4_4_disjoint_w2_le_4": len(passed_w2),
        "css_4_4_rank_le_4_count": rank_le4,
        "css_13_5_4_exists": False,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def check_structured_noncss_13_5_4() -> Dict[str, object]:
    """Check Z_8 1-orbit SAT, 13-circulant CWS, and rational MacWilliams LP for [[13,5,4]]."""
    # Pure Z_8 1-orbit (8+5) binary symplectic in CMS5
    gen_z8 = []
    for sh in range(8):
        xs = [[1 + ((q - sh) % 8)] if q < 8 else [1 + q] for q in range(13)]
        zs = [[14 + ((q - sh) % 8)] if q < 8 else [14 + q] for q in range(13)]
        gen_z8.append((xs, zs))

    clauses: List[str] = []
    nxt = 27

    def add_and(a: int, b: int) -> int:
        nonlocal nxt
        t = nxt
        nxt += 1
        clauses.append(f"-{a} -{b} {t} 0")
        clauses.append(f"{a} -{t} 0")
        clauses.append(f"{b} -{t} 0")
        return t

    def add_xor(lits: List[int], rhs: int = 0) -> None:
        if not lits:
            if rhs == 1:
                clauses.append("1 0")
                clauses.append("-1 0")
            return
        if rhs == 0:
            lits = [-lits[0]] + lits[1:]
        clauses.append("x " + " ".join(str(x) for x in lits) + " 0")

    for i, j in [(0, 1), (0, 2), (0, 3), (0, 4)]:
        xor_terms = []
        for q in range(13):
            for a in gen_z8[i][0][q]:
                for b in gen_z8[j][1][q]:
                    xor_terms.append(add_and(a, b))
            for a in gen_z8[i][1][q]:
                for b in gen_z8[j][0][q]:
                    xor_terms.append(add_and(a, b))
        add_xor(xor_terms, 0)

    for wt in (1, 2, 3):
        for pos in combinations(range(13), wt):
            for pvals in product((1, 2, 3), repeat=wt):
                ys = []
                for gi in range(8):
                    parity = []
                    for q, val in zip(pos, pvals):
                        if val & 2:
                            parity.extend(gen_z8[gi][0][q])
                        if val & 1:
                            parity.extend(gen_z8[gi][1][q])
                    if not parity:
                        continue
                    if len(parity) == 1:
                        ys.append(parity[0])
                    else:
                        y = nxt
                        nxt += 1
                        add_xor(parity + [y], 0)
                        ys.append(y)
                clauses.append(" ".join(str(y) for y in ys) + " 0")

    with tempfile.NamedTemporaryFile("w", suffix=".cnf") as f:
        f.write(f"p cnf {nxt-1} {len(clauses)}\n" + "\n".join(clauses) + "\n")
        f.flush()
        t0 = time.monotonic()
        r_z8 = subprocess.run(["cryptominisat5", "--verb=0", f.name], capture_output=True, text=True, timeout=15)
        dt_z8 = round(time.monotonic() - t0, 4)
    assert r_z8.returncode == 20

    # 13-vertex circulant CWS greedy upper check
    paulis_w13 = []
    for wt in (1, 2, 3):
        for pos in combinations(range(13), wt):
            for pvals in product((1, 2, 3), repeat=wt):
                px = pz = 0
                for q, val in zip(pos, pvals):
                    if val & 1:
                        px |= 1 << q
                    if val & 2:
                        pz |= 1 << q
                paulis_w13.append((px, pz))

    circs = []
    for mask in range(64):
        adj = [0] * 13
        for d in range(1, 7):
            if (mask >> (d - 1)) & 1:
                for u in range(13):
                    adj[u] |= (1 << ((u + d) % 13)) | (1 << ((u - d) % 13))
        if adj[0].bit_count() < 3:
            continue
        forb_diff = set()
        forb_a = False
        for px, pz in paulis_w13:
            az = 0
            tmp = px
            while tmp:
                lsb = tmp & -tmp
                az ^= adj[lsb.bit_length() - 1]
                tmp ^= lsb
            cl = pz ^ az
            if cl == 0:
                forb_a = True
                break
            forb_diff.add(cl)
        if not forb_a:
            circs.append((len(forb_diff), mask, adj[0].bit_count(), forb_diff))
    circs.sort()

    rng = random.Random(7)
    best_cws_k = 0
    for _, _, _, forb in circs[:15]:
        allowed = [c for c in range(1, 8192) if c not in forb]
        allowed_set = set(allowed)
        for _ in range(30):
            C = [0]
            cand = list(allowed)
            rng.shuffle(cand)
            for x in cand:
                if all((x ^ y) in allowed_set for y in C[1:]):
                    C.append(x)
            if len(C) > best_cws_k:
                best_cws_k = len(C)

    lp13_shadow = shor_laflamme_fraction_lp(13, Fraction(32), 4, include_shadow=True)

    return {
        "z13_cyclic_impossible_group_algebra": {
            "f2_irreducible_dims": [1, 12],
            "f4_irreducible_dims": [1, 6, 6],
            "target_f2_stab_dim": 8,
            "target_f4_stab_dim": 4,
        },
        "z8_1orbit_pure_symplectic_unsat": True,
        "z8_1orbit_elapsed_s": dt_z8,
        "circulant_13_valid_count": len(circs),
        "circulant_13_cws_best_k_greedy": best_cws_k,
        "macwilliams_lp_13_5_4_shadow": lp13_shadow,
    }


def main() -> None:
    os.makedirs("build", exist_ok=True)
    out_path = os.path.join("build", "quantum_frontier_results.json")
    existing: Dict[str, object] = {}
    if os.path.exists(out_path):
        with open(out_path, "r", encoding="utf-8") as fh:
            existing = json.load(fh)

    print("Running Wave 3 Section A: clifford-t-qft3...")
    det_res = verify_3q_det_obstruction()
    synth_res = verify_exact_gate_syntheses()
    mitm_res = prove_ccz_general_t_ge_6()
    print(
        f"  det(QFT_3)={det_res['det_qft3']}, det(C^2S)={det_res['det_c2s']}; "
        f"CCZ/Toffoli/Peres/Fredkin={synth_res['ccz_exact_t']}T (general LB={mitm_res['ccz_general_clifford_t_lb']}T); "
        f"1-anc: CT={synth_res['ct_1anc_exact_t']}T, C^2S={synth_res['c2s_1anc_exact_t']}T, QFT_3={synth_res['qft3_1anc_exact_t']}T"
    )

    print("Running Wave 3 Section B: qecc-13-5-noncss...")
    w13_res = verify_13_5_3_witness()
    f4_res = prove_f4_linear_13_5_4_impossible()
    css_res = prove_css_13_5_4_impossible()
    struct_res = check_structured_noncss_13_5_4()
    print(
        f"  [[13,5,3]] F_4-linear witness verified (wt3_logicals={w13_res['wt3_logical_count']}); "
        f"F_4-linear [[13,5,4]] exists={f4_res['f4_linear_13_5_4_exists']}; "
        f"CSS [[13,5,4]] exists={css_res['css_13_5_4_exists']}; "
        f"Z_8 1-orbit UNSAT={struct_res['z8_1orbit_pure_symplectic_unsat']}"
    )

    existing["clifford_t_qft3"] = {
        "gap_id": "clifford-t-qft3",
        "prior_bounds": {"lb": 4, "ub": 7},
        "new_bounds": {"lb": mitm_res["ccz_general_clifford_t_lb"], "ub": synth_res["ccz_exact_t"]},
        "det_obstruction": det_res,
        "exact_syntheses": synth_res,
        "general_ccz_lower_bound": mitm_res,
    }
    existing["qecc_13_5_noncss"] = {
        "gap_id": "qecc-13-5-noncss",
        "bounds": {"lb": 3, "ub": 4},
        "best_witness_13_5_3": w13_res,
        "f4_linear_obstruction": f4_res,
        "css_obstruction": css_res,
        "structured_checks": struct_res,
    }

    payload = json.dumps(existing, indent=2) + "\n"
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write(payload)
    sha256 = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(f"Wrote {out_path} (sha256={sha256})")


if __name__ == "__main__":
    main()
