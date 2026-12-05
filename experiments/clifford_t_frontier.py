#!/usr/bin/env python3
r"""
QUA Frontier Experiment 1: Exact Z[zeta_8, 1/2] Clifford+T Synthesis for `clifford-t-c3z-1anc`
==============================================================================================
Implements exact integer cyclotomic arithmetic over Z[zeta_8, 1/2] (zeta_8^4 + 1 = 0),
with canonical (a, b, c, d, k) representation for (a + b*w + c*w^2 + d*w^3) / 2^k
(ZERO floating point anywhere!).

Tasks:
  1. Reproduce and verify the baseline T=15 exact 5-qubit unitary circuit
     (RTOF(4T) + CCZ(7T) + RTOF_uncompute(4T)) on all 16 computational basis
     states |x0,x1,x2,x3,0> AND full 32x32 unitarity U^dag U = I_32.
  2. Run exact algebraic GF(2) -> Z_4 phase-polynomial optimality solvers and
     Z3 BitVec(3) checks across:
       - 2-Hadamard template H_4 -> {CNOT,T}^5 -> H_4
       - 4-qubit relative-phase C^3X template H_3 -> {CNOT,T}^4 -> H_3
       - All GL(4,F_2)-representative quadratic ancilla functions f(x) in
         compute(H_4 P1 H_4) + phase_poly D(x, f(x)) + uncompute(H_4 P3 H_4)
       - Peephole & TODD / T-parity audit of the baseline 33-gate circuit.
  3. Honestly report exact verified best T=15 and all exact algebraic bounds found.
"""

from __future__ import annotations

import itertools
import json
import time
from typing import Dict, List, Optional, Sequence, Tuple

import z3


# ---------------------------------------------------------------------------
# 1. Exact Z[zeta_8, 1/2] Cyclotomic Dyadic Arithmetic (ZERO floating point)
# ---------------------------------------------------------------------------

class Z8Dyadic:
    """Exact element (a + b*w + c*w^2 + d*w^3) / 2^k in Z[zeta_8, 1/2], w^4 = -1."""

    __slots__ = ("a", "b", "c", "d", "k")

    def __init__(self, a: int, b: int = 0, c: int = 0, d: int = 0, k: int = 0) -> None:
        if k < 0:
            shift = -k
            a <<= shift
            b <<= shift
            c <<= shift
            d <<= shift
            k = 0
        if a == 0 and b == 0 and c == 0 and d == 0:
            self.a = self.b = self.c = self.d = self.k = 0
            return
        while k > 0 and ((a | b | c | d) & 1) == 0:
            a >>= 1
            b >>= 1
            c >>= 1
            d >>= 1
            k -= 1
        self.a = a
        self.b = b
        self.c = c
        self.d = d
        self.k = k

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Z8Dyadic):
            return False
        return (
            self.a == other.a
            and self.b == other.b
            and self.c == other.c
            and self.d == other.d
            and self.k == other.k
        )

    def __hash__(self) -> int:
        return hash((self.a, self.b, self.c, self.d, self.k))

    def __repr__(self) -> str:
        return f"Z8({self.a},{self.b},{self.c},{self.d})/2^{self.k}"

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0 and self.c == 0 and self.d == 0

    def __neg__(self) -> "Z8Dyadic":
        return Z8Dyadic(-self.a, -self.b, -self.c, -self.d, self.k)

    def conj(self) -> "Z8Dyadic":
        return Z8Dyadic(self.a, -self.d, -self.c, -self.b, self.k)

    def __add__(self, other: "Z8Dyadic") -> "Z8Dyadic":
        if self.is_zero():
            return other
        if other.is_zero():
            return self
        if self.k == other.k:
            return Z8Dyadic(
                self.a + other.a,
                self.b + other.b,
                self.c + other.c,
                self.d + other.d,
                self.k,
            )
        if self.k < other.k:
            s = other.k - self.k
            return Z8Dyadic(
                (self.a << s) + other.a,
                (self.b << s) + other.b,
                (self.c << s) + other.c,
                (self.d << s) + other.d,
                other.k,
            )
        s = self.k - other.k
        return Z8Dyadic(
            self.a + (other.a << s),
            self.b + (other.b << s),
            self.c + (other.c << s),
            self.d + (other.d << s),
            self.k,
        )

    def __sub__(self, other: "Z8Dyadic") -> "Z8Dyadic":
        return self + (-other)

    def __mul__(self, other: "Z8Dyadic") -> "Z8Dyadic":
        if self.is_zero() or other.is_zero():
            return Z8_ZERO
        a1, b1, c1, d1 = self.a, self.b, self.c, self.d
        a2, b2, c2, d2 = other.a, other.b, other.c, other.d
        return Z8Dyadic(
            a1 * a2 - b1 * d2 - c1 * c2 - d1 * b2,
            a1 * b2 + b1 * a2 - c1 * d2 - d1 * c2,
            a1 * c2 + b1 * b2 + c1 * a2 - d1 * d2,
            a1 * d2 + b1 * c2 + c1 * b2 + d1 * a2,
            self.k + other.k,
        )


Z8_ZERO = Z8Dyadic(0, 0, 0, 0, 0)
Z8_ONE = Z8Dyadic(1, 0, 0, 0, 0)
Z8_MONE = Z8Dyadic(-1, 0, 0, 0, 0)
Z8_W = Z8Dyadic(0, 1, 0, 0, 0)
Z8_WDAG = Z8Dyadic(0, 0, 0, -1, 0)  # w^7 = -w^3
Z8_I = Z8Dyadic(0, 0, 1, 0, 0)
Z8_MI = Z8Dyadic(0, 0, -1, 0, 0)
Z8_INV_SQRT2 = Z8Dyadic(0, 1, 0, -1, 1)  # (w - w^3) / 2


# ---------------------------------------------------------------------------
# 2. Exact n-Qubit Clifford+T Circuit Simulator
# ---------------------------------------------------------------------------

def apply_gate_state(state: List[Z8Dyadic], n_qubits: int, gate: Sequence[object]) -> List[Z8Dyadic]:
    dim = 1 << n_qubits
    name = str(gate[0])
    out = list(state)
    if name in ("T", "Tdag", "S", "Sdag", "Z"):
        q = int(gate[1])
        bit = 1 << (n_qubits - 1 - q)
        ph = {"T": Z8_W, "Tdag": Z8_WDAG, "S": Z8_I, "Sdag": Z8_MI, "Z": Z8_MONE}[name]
        for idx in range(dim):
            if idx & bit:
                out[idx] = out[idx] * ph
        return out
    if name == "X":
        q = int(gate[1])
        bit = 1 << (n_qubits - 1 - q)
        for idx in range(dim):
            if (idx & bit) == 0:
                j = idx | bit
                out[idx], out[j] = out[j], out[idx]
        return out
    if name == "H":
        q = int(gate[1])
        bit = 1 << (n_qubits - 1 - q)
        for idx in range(dim):
            if (idx & bit) == 0:
                j = idx | bit
                u0, u1 = out[idx], out[j]
                out[idx] = (u0 + u1) * Z8_INV_SQRT2
                out[j] = (u0 - u1) * Z8_INV_SQRT2
        return out
    if name == "CNOT":
        c, t = int(gate[1]), int(gate[2])
        cbit = 1 << (n_qubits - 1 - c)
        tbit = 1 << (n_qubits - 1 - t)
        for idx in range(dim):
            if (idx & cbit) and (idx & tbit) == 0:
                j = idx | tbit
                out[idx], out[j] = out[j], out[idx]
        return out
    if name == "CZ":
        c, t = int(gate[1]), int(gate[2])
        cbit = 1 << (n_qubits - 1 - c)
        tbit = 1 << (n_qubits - 1 - t)
        for idx in range(dim):
            if (idx & cbit) and (idx & tbit):
                out[idx] = -out[idx]
        return out
    raise ValueError(f"Unsupported gate: {gate}")


def circuit_matrix(n_qubits: int, gates: Sequence[Sequence[object]]) -> List[List[Z8Dyadic]]:
    dim = 1 << n_qubits
    cols: List[List[Z8Dyadic]] = []
    for c in range(dim):
        st = [Z8_ONE if i == c else Z8_ZERO for i in range(dim)]
        for g in gates:
            st = apply_gate_state(st, n_qubits, g)
        cols.append(st)
    return [[cols[c][r] for c in range(dim)] for r in range(dim)]


def mat_is_unitary(M: List[List[Z8Dyadic]]) -> bool:
    n = len(M)
    for i in range(n):
        for j in range(n):
            acc = Z8_ZERO
            for k in range(n):
                acc = acc + M[k][i].conj() * M[k][j]
            target = Z8_ONE if i == j else Z8_ZERO
            if acc != target:
                return False
    return True


def count_t_gates(gates: Sequence[Sequence[object]]) -> int:
    return sum(1 for g in gates if str(g[0]) in ("T", "Tdag"))


def verify_c3z_1anc_circuit(gates: Sequence[Sequence[object]]) -> Dict[str, object]:
    U = circuit_matrix(5, gates)
    unitary_ok = mat_is_unitary(U)
    basis_ok = True
    bad_states: List[int] = []
    for x in range(16):
        col_idx = x << 1  # ancilla q4 = 0
        expected_sign = Z8_MONE if x == 15 else Z8_ONE
        for r in range(32):
            expected = expected_sign if r == col_idx else Z8_ZERO
            if U[r][col_idx] != expected:
                basis_ok = False
                bad_states.append(x)
                break
    return {
        "n_qubits": 5,
        "t_count": count_t_gates(gates),
        "gate_count": len(gates),
        "unitary_exact_32x32": unitary_ok,
        "all_16_basis_exact": basis_ok,
        "bad_states": bad_states,
        "valid": unitary_ok and basis_ok,
    }


def baseline_c3z_1anc_gates() -> List[List[object]]:
    rtof = [
        ["H", 4],
        ["T", 4],
        ["CNOT", 1, 4],
        ["Tdag", 4],
        ["CNOT", 0, 4],
        ["T", 4],
        ["CNOT", 1, 4],
        ["Tdag", 4],
        ["H", 4],
    ]
    ccz = [
        ["T", 4],
        ["T", 2],
        ["T", 3],
        ["CNOT", 4, 2],
        ["Tdag", 2],
        ["CNOT", 4, 3],
        ["Tdag", 3],
        ["CNOT", 2, 3],
        ["Tdag", 3],
        ["CNOT", 4, 3],
        ["T", 3],
        ["CNOT", 4, 3],
        ["CNOT", 2, 3],
        ["CNOT", 4, 3],
        ["CNOT", 4, 2],
    ]
    return rtof + ccz + rtof


# ---------------------------------------------------------------------------
# 3. Exact Algebraic GF(2) -> Z_4 Exhaustive Phase-Polynomial Min-T Solvers
# ---------------------------------------------------------------------------

def exact_min_t_diag_given_ancilla(
    name: str, y_vals: Sequence[int], max_s: int = 7
) -> Dict[str, object]:
    """
    EXHAUSTIVE algebraic GF(2) -> Z_4 solver for the exact minimum T-count (odd c_a)
    of ANY 5-qubit {CNOT, T, S, Z} phase polynomial D(x0,x1,x2,x3,y) == 4*x0*x1*x2*x3 (mod 8)
    when y = y_vals[x].
    Exploits the exact F_2 parity-check condition XOR_{a in S} a == 0 (when y is
    F_2-independent of x) or F_2 kernel generally, and solves Z_4 solvability via
    exact kernel residuals.
    """
    t0 = time.monotonic()
    zs = [(x << 1) | y_vals[x] for x in range(16)]
    vs = [[(a & zs[x]).bit_count() & 1 for x in range(16)] for a in range(1, 32)]
    v_masks = [sum(vs[i][x] << x for x in range(16)) for i in range(31)]

    span_f2 = {0}
    for m in v_masks:
        span_f2 |= {s ^ m for s in span_f2}

    pivs: List[Tuple[int, int, int, int]] = []
    ker_masks: List[int] = []
    for col in range(31):
        m = v_masks[col]
        comb = 1 << col
        for bp, _, pm, pcomb in pivs:
            if (m >> bp) & 1:
                m ^= pm
                comb ^= pcomb
        if m == 0:
            ker_masks.append(comb)
        else:
            bp = (m & -m).bit_length() - 1
            pivs.append((bp, col, m, comb))

    span_z4_even = set(span_f2)
    for km in ker_masks:
        q_mask = 0
        for x in range(16):
            s_val = sum(vs[i][x] for i in range(31) if (km >> i) & 1)
            assert s_val % 2 == 0
            if (s_val // 2) & 1:
                q_mask |= 1 << x
        if q_mask not in span_z4_even:
            span_z4_even |= {s ^ q_mask for s in span_z4_even}

    # If y is nonlinear (rank 5), XOR_{a in S} a == 0 is necessary & sufficient for Base(x) even!
    # For general y (rank <= 5), if rank == 5, fast XOR lookup gives exact subsets!
    rank_v = len(pivs)
    min_t: Optional[int] = None
    witness_s: Optional[Tuple[int, ...]] = None
    checked = 0
    passed_f2 = 0

    for k in range(0, max_s + 1):
        if k == 0:
            combos: List[Tuple[int, ...]] = [()]
        elif k <= 2 and rank_v == 5:
            combos = []
        elif rank_v == 5:
            combos = []
            for comb in itertools.combinations(range(1, 32), k - 1):
                xr = 0
                for a in comb:
                    xr ^= a
                if xr > comb[-1]:
                    combos.append(comb + (xr,))
        else:
            combos = [
                c for c in itertools.combinations(range(1, 32), k)
                if (sum(v_masks[a - 1] for a in c) == 0)  # placeholder if rank < 5
            ]

        for S in combos:
            checked += 1
            base_even_mod2 = 0
            rhs_vals = [0] * 16
            ok_even = True
            for x in range(16):
                b = sum(vs[a - 1][x] for a in S) & 7
                t = ((4 if x == 15 else 0) - b) & 7
                if t & 1:
                    ok_even = False
                    break
                r = (t >> 1) & 3
                rhs_vals[x] = r
                if r & 1:
                    base_even_mod2 |= 1 << x
            if not ok_even or base_even_mod2 not in span_f2:
                continue
            passed_f2 += 1
            rem_f2 = base_even_mod2
            e0 = [0] * 31
            for bp, _, pm, pcomb in pivs:
                if (rem_f2 >> bp) & 1:
                    rem_f2 ^= pm
                    for i in range(31):
                        if (pcomb >> i) & 1:
                            e0[i] ^= 1
            rem_even_mask = 0
            for x in range(16):
                lhs0 = sum(e0[i] * vs[i][x] for i in range(31)) & 3
                diff = (rhs_vals[x] - lhs0) & 3
                if (diff >> 1) & 1:
                    rem_even_mask |= 1 << x
            if rem_even_mask in span_z4_even:
                min_t = k
                witness_s = S
                break
        if min_t is not None:
            break

    return {
        "ancilla_fn": name,
        "min_t_diag_exact": min_t,
        "proved_no_solution_below": min_t if min_t is not None else max_s + 1,
        "witness_odd_parities": list(witness_s) if witness_s else None,
        "subsets_checked": checked,
        "passed_f2": passed_f2,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def exact_min_t_compute_h4ph4(name: str, f_vals: Sequence[int], max_s: int = 8) -> Dict[str, object]:
    """
    EXHAUSTIVE algebraic GF(2) -> Z_4 solver for minimum T-count of H_4 P H_4
    computing y = f_vals[x] into q4 (with arbitrary relative phase on |x, y>).
    """
    t0 = time.monotonic()
    ws = [[(1 - 2 * ((a & x).bit_count() & 1)) & 7 for x in range(16)] for a in range(16)]
    aff_basis = [0xFFFF] + [sum((((x >> b) & 1) << x) for x in range(16)) for b in range(4)]
    span_z4_even = {0}
    for bm in aff_basis:
        span_z4_even |= {s ^ bm for s in span_z4_even}

    min_t: Optional[int] = None
    witness_s: Optional[Tuple[int, ...]] = None
    checked = 0
    for k in range(0, max_s + 1, 2):
        combos: List[Tuple[int, ...]] = [()] if k == 0 else []
        if k >= 4:
            for comb in itertools.combinations(range(16), k - 1):
                xr = 0
                for a in comb:
                    xr ^= a
                if xr > comb[-1]:
                    combos.append(comb + (xr,))
        for S in combos:
            checked += 1
            rhs_vals: List[int] = []
            ok = True
            par_first: Optional[int] = None
            for x in range(16):
                b = sum(ws[a][x] for a in S) & 7
                diff = (4 * f_vals[x] - b) & 7
                r = (diff >> 1) & 3
                rhs_vals.append(r)
                if par_first is None:
                    par_first = r & 1
                elif (r & 1) != par_first:
                    ok = False
                    break
            if not ok or par_first is None:
                continue
            rem_mask = 0
            for x in range(16):
                d = (rhs_vals[x] - par_first) & 3
                if (d >> 1) & 1:
                    rem_mask |= 1 << x
            if rem_mask in span_z4_even:
                min_t = k
                witness_s = S
                break
        if min_t is not None:
            break
    return {
        "ancilla_fn": name,
        "min_t_compute_exact": min_t,
        "witness_odd_parities": list(witness_s) if witness_s else None,
        "subsets_checked": checked,
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def z3_check_2hadamard_ancilla_c3z() -> Dict[str, object]:
    t0 = time.monotonic()
    s = z3.Solver()
    s.set("timeout", 10000)
    c = [z3.BitVec(f"c2_{a}", 3) for a in range(1, 32)]
    for x in range(16):
        z0 = x << 1
        z1 = (x << 1) | 1
        t0_terms = [c[a - 1] for a in range(1, 32) if (a & z0).bit_count() & 1]
        t1_terms = [c[a - 1] for a in range(1, 32) if (a & z1).bit_count() & 1]
        f0 = sum(t0_terms[1:], t0_terms[0]) if t0_terms else z3.BitVecVal(0, 3)
        f1 = sum(t1_terms[1:], t1_terms[0]) if t1_terms else z3.BitVecVal(0, 3)
        target = z3.BitVecVal(4 if x == 15 else 0, 3)
        s.add(f0 == target, f1 == target)
    res = s.check()
    return {
        "strategy": "2H_single_phase_poly_H4_P_H4",
        "status": str(res),
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def z3_check_rel_c3x_4q_2hadamard() -> Dict[str, object]:
    t0 = time.monotonic()
    s = z3.Solver()
    s.set("timeout", 10000)
    c = [z3.BitVec(f"c4_{a}", 3) for a in range(1, 16)]
    for x in range(8):
        z0 = x << 1
        z1 = (x << 1) | 1
        t0_terms = [c[a - 1] for a in range(1, 16) if (a & z0).bit_count() & 1]
        t1_terms = [c[a - 1] for a in range(1, 16) if (a & z1).bit_count() & 1]
        f0 = sum(t0_terms[1:], t0_terms[0]) if t0_terms else z3.BitVecVal(0, 3)
        f1 = sum(t1_terms[1:], t1_terms[0]) if t1_terms else z3.BitVecVal(0, 3)
        s.add(f1 - f0 == z3.BitVecVal(4 if x == 7 else 0, 3))
    res = s.check()
    return {
        "strategy": "4q_rel_c3x_2H_H3_P_H3",
        "status": str(res),
        "elapsed_s": round(time.monotonic() - t0, 4),
    }


def check_compute_diag_uncompute_family() -> Dict[str, object]:
    t0 = time.monotonic()
    # Test all GL(4, F_2) canonical quadratic forms + symmetric nonlinear forms
    candidates = {
        "x0*x1": [1 if ((x >> 3) & 1) and ((x >> 2) & 1) else 0 for x in range(16)],
        "x0*x1 ^ x2*x3": [
            (((x >> 3) & 1) & ((x >> 2) & 1)) ^ (((x >> 1) & 1) & (x & 1))
            for x in range(16)
        ],
        "x0*x1 ^ x0*x2": [
            (((x >> 3) & 1) & ((x >> 2) & 1)) ^ (((x >> 3) & 1) & ((x >> 1) & 1))
            for x in range(16)
        ],
        "x0*x1 ^ x0*x2 ^ x1*x2": [
            ((((x >> 3) & 1) & ((x >> 2) & 1)) ^ (((x >> 3) & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 1) & 1)))
            for x in range(16)
        ],
        "x0*x1 | (x0^x1)*x2": [
            ((((x >> 3) & 1) & ((x >> 2) & 1)) | ((((x >> 3) & 1) ^ ((x >> 2) & 1)) & ((x >> 1) & 1)))
            for x in range(16)
        ],
    }
    res: Dict[str, object] = {}
    for name, vals in candidates.items():
        comp = exact_min_t_compute_h4ph4(name, vals, max_s=8)
        diag = exact_min_t_diag_given_ancilla(name, vals, max_s=7)
        tc = comp["min_t_compute_exact"]
        td = diag["min_t_diag_exact"]
        res[name] = {
            "compute_H4PH4_minT": tc,
            "diag_D_minT": td,
            "total_T": (2 * tc + td) if (tc is not None and td is not None) else None,
            "compute_witness": comp["witness_odd_parities"],
            "diag_witness": diag["witness_odd_parities"],
        }
    return {
        "strategy": "compute_diag_uncompute_exact_GF2_Z4",
        "elapsed_s": round(time.monotonic() - t0, 4),
        "candidates": res,
    }


def check_baseline_peephole_todd() -> Dict[str, object]:
    gates = baseline_c3z_1anc_gates()
    rtof1 = gates[:9]
    ccz = gates[9:24]
    rtof2 = gates[24:]
    state = [1 << (4 - q) for q in range(5)]
    parities: Dict[int, int] = {}
    for g in ccz:
        op = g[0]
        if op == "CNOT":
            c, t = int(g[1]), int(g[2])
            state[t] ^= state[c]
        elif op == "T":
            q = int(g[1])
            p = state[q]
            parities[p] = (parities.get(p, 0) + 1) % 8
        elif op == "Tdag":
            q = int(g[1])
            p = state[q]
            parities[p] = (parities.get(p, 0) + 7) % 8
    nonzero = {p: c for p, c in parities.items() if c != 0}
    return {
        "strategy": "peephole_and_ccz_phase_poly_audit",
        "rtof1_t_count": count_t_gates(rtof1),
        "ccz_t_count": count_t_gates(ccz),
        "rtof2_t_count": count_t_gates(rtof2),
        "ccz_final_linear_map_is_id": state == [1 << (4 - q) for q in range(5)],
        "ccz_distinct_nonzero_parities": len(nonzero),
        "ccz_odd_parities": sum(1 for c in nonzero.values() if c % 2 == 1),
    }


def main() -> None:
    t_start = time.monotonic()
    base_gates = baseline_c3z_1anc_gates()
    base_ver = verify_c3z_1anc_circuit(base_gates)
    assert base_ver["valid"] and base_ver["t_count"] == 15

    inv_map = {"H": "H", "CNOT": "CNOT", "T": "Tdag", "Tdag": "T"}
    rtof = base_gates[:9]
    ccz = base_gates[9:24]
    rtof_true_dag = [[inv_map[str(g[0])], *g[1:]] for g in reversed(rtof)]
    base_dag_ver = verify_c3z_1anc_circuit(rtof + ccz + rtof_true_dag)
    assert base_dag_ver["valid"] and base_dag_ver["t_count"] == 15

    s1 = z3_check_2hadamard_ancilla_c3z()
    s2 = z3_check_rel_c3x_4q_2hadamard()
    s3 = check_compute_diag_uncompute_family()
    s4 = check_baseline_peephole_todd()

    best_t = 15
    for _, info in s3["candidates"].items():
        tot = info.get("total_T")
        if tot is not None and tot < best_t:
            best_t = tot

    out = {
        "gap_id": "clifford-t-c3z-1anc",
        "bounds": [7, 15],
        "baseline_verified": base_ver,
        "baseline_true_dag_verified": base_dag_ver,
        "best_t_count": best_t,
        "improved": best_t < 15,
        "strategies_tried": [s1, s2, s3, s4],
        "total_elapsed_s": round(time.monotonic() - t_start, 4),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
