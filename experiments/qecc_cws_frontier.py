#!/usr/bin/env python3
"""
QUA Frontier Experiment 2: Non-Additive CWS `cws-12-k-d4` & `qecc-14-2-noncss`
==============================================================================
1. `cws-12-k-d4` (n=12, d=4, bounds=[16, 20]):
   - Exact binary Pauli weight <= 3 error translation (all 6570 errors) on
     12-vertex circulant, Cayley (Z_2xZ_6, D_6, A_4), double-circulant, and
     k-regular graph states.
   - Exact bitset Tomita MaxClique (for |V1| <= 350), SAT (`cadical` <= 20s) for
     medium |V1|, and multi-start randomized tabu clique search for large |V1|.
   - Exhaustive 6570-error detection verification for every candidate witness.
2. `qecc-14-2-noncss` (n=14, k=2, bounds=[4, 5]):
   - Exact `fractions.Fraction` Shor-Laflamme + Rains Shadow Quantum MacWilliams LP
     solver (Bland's rule exact rational Simplex + Z3 integer MacWilliams check).
   - Genuine sequential symplectic-complement sampling + hill-climbing search for
     non-CSS [[14, 2, 5]] stabilizer codes (exact 65536-coset centralizer distance).
"""

from __future__ import annotations

import itertools
import json
import math
import random
import shutil
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import z3


def popcnt(x: int) -> int:
    return x.bit_count()


def parity(x: int) -> int:
    return x.bit_count() & 1


def find_sat_solver() -> Optional[str]:
    for name in ("cadical", "kissat"):
        p = shutil.which(name)
        if p:
            return p
    return None


# ---------------------------------------------------------------------------
# 1. CWS ((12, K, 4)) Search
# ---------------------------------------------------------------------------

def build_pauli_errors_le3(n: int = 12) -> List[Tuple[int, int]]:
    errs: List[Tuple[int, int]] = []
    for wt in (1, 2, 3):
        for qubits in itertools.combinations(range(n), wt):
            for ops in itertools.product((1, 2, 3), repeat=wt):
                u = 0
                v = 0
                for q, op in zip(qubits, ops):
                    if op & 1:
                        u |= 1 << q
                    if op & 2:
                        v |= 1 << q
                errs.append((u, v))
    return errs


ERRS_12_LE3 = build_pauli_errors_le3(12)
assert len(ERRS_12_LE3) == 6570


def cws_translate_graph(adj: Sequence[int]) -> Tuple[List[int], List[bool]]:
    n = 12
    gamma = [0] * (1 << n)
    for u in range(1, 1 << n):
        lsb = u & -u
        idx = lsb.bit_length() - 1
        gamma[u] = gamma[u ^ lsb] ^ adj[idx]

    deg_masks: List[int] = []
    forb = [False] * (1 << n)
    for u, v in ERRS_12_LE3:
        cl = v ^ gamma[u]
        if cl == 0:
            deg_masks.append(u)
        else:
            forb[cl] = True
    return deg_masks, forb


def cws_allowed_vertices(deg_masks: Sequence[int], forb: Sequence[bool]) -> List[int]:
    basis: List[int] = []
    for u in deg_masks:
        x = u
        for b in basis:
            lsb = b & -b
            if x & lsb:
                x ^= b
        if x:
            basis.append(x)
    verts: List[int] = []
    for c in range(1, 4096):
        if forb[c]:
            continue
        if all((b & c).bit_count() & 1 == 0 for b in basis):
            verts.append(c)
    return verts


def verify_cws_exhaustive(adj: Sequence[int], cw: Sequence[int]) -> bool:
    if len(cw) != len(set(cw)) or len(cw) == 0:
        return False
    cw_set = set(cw)

    def gamma_fn(u: int) -> int:
        acc = 0
        for i, row in enumerate(adj):
            if (u >> i) & 1:
                acc ^= row
        return acc

    for u, v in ERRS_12_LE3:
        cl = v ^ gamma_fn(u)
        if cl == 0:
            p0 = parity(u & cw[0])
            if any(parity(u & c) != p0 for c in cw[1:]):
                return False
        else:
            if any((c ^ cl) in cw_set for c in cw):
                return False
    return True


def exact_max_clique_bitset(
    verts: Sequence[int], forb: Sequence[bool], time_limit_s: float = 2.0
) -> Tuple[int, List[int], bool]:
    m = len(verts)
    if m == 0:
        return 0, [], True
    adj_bits = [0] * m
    for i in range(m):
        vi = verts[i]
        row = 0
        for j in range(i + 1, m):
            if not forb[vi ^ verts[j]]:
                row |= 1 << j
        adj_bits[i] |= row
    for i in range(m):
        bits = adj_bits[i] >> (i + 1)
        j = i + 1
        while bits:
            if bits & 1:
                adj_bits[j] |= 1 << i
            bits >>= 1
            j += 1

    order = sorted(range(m), key=lambda i: adj_bits[i].bit_count(), reverse=True)
    inv_order = [0] * m
    for new_i, old_i in enumerate(order):
        inv_order[old_i] = new_i
    re_adj = [0] * m
    for old_i in range(m):
        ni = inv_order[old_i]
        mask = 0
        b = adj_bits[old_i]
        while b:
            lsb = b & -b
            oj = lsb.bit_length() - 1
            mask |= 1 << inv_order[oj]
            b ^= lsb
        re_adj[ni] = mask

    best = [0]
    best_set: List[List[int]] = [[]]
    timed_out = [False]
    t0 = time.monotonic()
    nodes = [0]

    def greedy_color_bound(cand_mask: int) -> Tuple[List[int], List[int]]:
        v_list: List[int] = []
        c_list: List[int] = []
        rem = cand_mask
        color = 0
        while rem:
            color += 1
            avail = rem
            while avail:
                lsb = avail & -avail
                v = lsb.bit_length() - 1
                v_list.append(v)
                c_list.append(color)
                rem ^= lsb
                avail &= ~((1 << v) | re_adj[v])
        return v_list, c_list

    cur_g = (1 << m) - 1
    g_clq: List[int] = []
    while cur_g:
        lsb = cur_g & -cur_g
        v = lsb.bit_length() - 1
        g_clq.append(v)
        cur_g &= re_adj[v]
    best[0] = len(g_clq)
    best_set[0] = g_clq

    cur_stack: List[int] = []

    def expand(cand: int) -> None:
        if timed_out[0]:
            return
        nodes[0] += 1
        if (nodes[0] & 2047) == 0 and (time.monotonic() - t0) > time_limit_s:
            timed_out[0] = True
            return
        if not cand:
            if len(cur_stack) > best[0]:
                best[0] = len(cur_stack)
                best_set[0] = list(cur_stack)
            return
        v_list, c_list = greedy_color_bound(cand)
        for idx in range(len(v_list) - 1, -1, -1):
            if timed_out[0]:
                return
            if len(cur_stack) + c_list[idx] <= best[0]:
                return
            v = v_list[idx]
            cur_stack.append(v)
            expand(cand & re_adj[v])
            cur_stack.pop()
            cand &= ~(1 << v)

    expand((1 << m) - 1)
    orig_clique = [verts[order[v]] for v in best_set[0]]
    return best[0], orig_clique, not timed_out[0]


def tabu_local_clique(
    verts: Sequence[int], forb: Sequence[bool], rng: random.Random, time_limit_s: float = 1.5
) -> Tuple[int, List[int]]:
    """Fast randomized greedy + (1,2)-swap local search for large graphs (|V1| > 350)."""
    m = len(verts)
    if m == 0:
        return 0, []
    adj_bits = [0] * m
    for i in range(m):
        vi = verts[i]
        row = 0
        for j in range(i + 1, m):
            if not forb[vi ^ verts[j]]:
                row |= 1 << j
        adj_bits[i] |= row
    for i in range(m):
        bits = adj_bits[i] >> (i + 1)
        j = i + 1
        while bits:
            if bits & 1:
                adj_bits[j] |= 1 << i
            bits >>= 1
            j += 1

    best_clq: List[int] = []
    t0 = time.monotonic()
    while time.monotonic() - t0 < time_limit_s:
        # Randomized greedy start
        start = rng.randrange(m)
        clq = [start]
        cand = adj_bits[start]
        while cand:
            # Pick random vertex from top-degree candidates
            c_list = []
            b = cand
            while b:
                lsb = b & -b
                c_list.append(lsb.bit_length() - 1)
                b ^= lsb
            v = rng.choice(c_list)
            clq.append(v)
            cand &= adj_bits[v]
        # (1, 2)-swap expansion: drop 1 vertex u in clq, check if >= 2 vertices extend clq \ {u}
        improved = True
        while improved and time.monotonic() - t0 < time_limit_s:
            improved = False
            clq_mask = 0
            for u in clq:
                clq_mask |= 1 << u
            for idx in range(len(clq)):
                u = clq[idx]
                rest_mask = (1 << m) - 1
                for w in clq:
                    if w != u:
                        rest_mask &= adj_bits[w]
                rest_mask &= ~clq_mask
                # Find 2 compatible vertices in rest_mask
                if rest_mask.bit_count() >= 2:
                    b = rest_mask
                    found_pair = None
                    while b:
                        lsb = b & -b
                        v1 = lsb.bit_length() - 1
                        pair_cand = rest_mask & adj_bits[v1]
                        if pair_cand:
                            v2 = (pair_cand & -pair_cand).bit_length() - 1
                            found_pair = (v1, v2)
                            break
                        b ^= lsb
                    if found_pair is not None:
                        clq.pop(idx)
                        clq.extend(found_pair)
                        improved = True
                        break
        if len(clq) > len(best_clq):
            best_clq = list(clq)
    return len(best_clq), [verts[i] for i in best_clq]


def sat_check_clique_ge(
    verts: Sequence[int],
    forb: Sequence[bool],
    target_size: int,
    solver_bin: str,
    timeout_s: float = 5.0,
) -> Optional[List[int]]:
    m = len(verts)
    if m < target_size:
        return []
    clauses: List[str] = []
    for i in range(m):
        vi = verts[i]
        for j in range(i + 1, m):
            if forb[vi ^ verts[j]]:
                clauses.append(f"-{i + 1} -{j + 1} 0\n")

    K = target_size
    next_var = m + 1
    s = [[0] * (K + 1) for _ in range(m + 1)]
    for i in range(1, m + 1):
        for j in range(1, min(i, K) + 1):
            s[i][j] = next_var
            next_var += 1
    for i in range(1, m + 1):
        clauses.append(f"-{i} {s[i][1]} 0\n")
        if i > 1:
            for j in range(1, min(i - 1, K) + 1):
                clauses.append(f"-{s[i - 1][j]} {s[i][j]} 0\n")
            for j in range(2, min(i, K) + 1):
                clauses.append(f"-{i} -{s[i - 1][j - 1]} {s[i][j]} 0\n")
                if j <= i - 1:
                    clauses.append(f"-{s[i][j]} {s[i - 1][j]} {i} 0\n")
                    clauses.append(f"-{s[i][j]} {s[i - 1][j]} {s[i - 1][j - 1]} 0\n")
                else:
                    clauses.append(f"-{s[i][j]} {i} 0\n")
                    clauses.append(f"-{s[i][j]} {s[i - 1][j - 1]} 0\n")
        if i == 1:
            clauses.append(f"-{s[1][1]} 1 0\n")
        else:
            clauses.append(f"-{s[i][1]} {s[i - 1][1]} {i} 0\n")
    clauses.append(f"{s[m][K]} 0\n")

    n_vars = next_var - 1
    header = f"p cnf {n_vars} {len(clauses)}\n"
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as tf:
        tf.write(header)
        tf.writelines(clauses)
        cnf_path = tf.name
    try:
        res = subprocess.run(
            [solver_bin, cnf_path],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        Path(cnf_path).unlink(missing_ok=True)
        return None
    Path(cnf_path).unlink(missing_ok=True)
    if res.returncode == 20:
        return []
    if res.returncode == 10:
        chosen: List[int] = []
        for line in res.stdout.splitlines():
            if line.startswith("v "):
                for tok in line[2:].split():
                    lit = int(tok)
                    if 1 <= lit <= m:
                        chosen.append(verts[lit - 1])
        return chosen
    return None


def make_circulant_12(conn_mask: int) -> List[int]:
    adj = [0] * 12
    for u in range(12):
        row = 0
        for d in range(6):
            if (conn_mask >> d) & 1:
                step = d + 1
                row |= (1 << ((u + step) % 12)) | (1 << ((u - step) % 12))
        row &= ~(1 << u)
        adj[u] = row
    return adj


def make_cayley_z2xz6(gens: Sequence[Tuple[int, int]]) -> List[int]:
    adj = [0] * 12
    for a in range(2):
        for b in range(6):
            u = a * 6 + b
            row = 0
            for da, db in gens:
                v = ((a ^ da) * 6) + ((b + db) % 6)
                w = ((a ^ da) * 6) + ((b - db) % 6)
                row |= (1 << v) | (1 << w)
            row &= ~(1 << u)
            adj[u] = row
    return adj


def make_cayley_d6(gens: Sequence[Tuple[int, int]]) -> List[int]:
    def mul(e1: Tuple[int, int], e2: Tuple[int, int]) -> Tuple[int, int]:
        r1, s1 = e1
        r2, s2 = e2
        return ((r1 + r2) % 6, s2) if s1 == 0 else ((r1 - r2) % 6, 1 - s2)

    def idx(e: Tuple[int, int]) -> int:
        return e[1] * 6 + e[0]

    adj = [0] * 12
    for s in (0, 1):
        for r in range(6):
            u = idx((r, s))
            row = 0
            for g in gens:
                v = idx(mul((r, s), g))
                g_inv = ((-g[0]) % 6, 0) if g[1] == 0 else g
                w = idx(mul((r, s), g_inv))
                row |= (1 << v) | (1 << w)
            row &= ~(1 << u)
            adj[u] = row
    return adj


def make_double_circulant_12(a_mask: int, b_mask: int, c_mask: int) -> List[int]:
    adj = [0] * 12
    for i in range(6):
        row = 0
        for d in (1, 2, 3):
            if (a_mask >> (d - 1)) & 1:
                row |= (1 << ((i + d) % 6)) | (1 << ((i - d) % 6))
        for d in range(6):
            if (b_mask >> d) & 1:
                row |= 1 << (6 + (i + d) % 6)
        row &= ~(1 << i)
        adj[i] = row
    for j in range(6):
        row = 0
        for d in (1, 2, 3):
            if (c_mask >> (d - 1)) & 1:
                row |= (1 << (6 + (j + d) % 6)) | (1 << (6 + (j - d) % 6))
        for i in range(6):
            if (adj[i] >> (6 + j)) & 1:
                row |= 1 << i
        row &= ~(1 << (6 + j))
        adj[6 + j] = row
    return adj


def search_cws_12_k_d4() -> Dict[str, object]:
    t0 = time.monotonic()
    solver_bin = find_sat_solver()
    rng = random.Random(20261206)
    candidates: List[Tuple[str, List[int]]] = []

    for m in range(1, 64):
        candidates.append((f"Z12_circ_{m}", make_circulant_12(m)))

    z2xz6_syms = [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)]
    for m in range(1, 1 << len(z2xz6_syms)):
        gens = [z2xz6_syms[i] for i in range(len(z2xz6_syms)) if (m >> i) & 1]
        candidates.append((f"Z2xZ6_cay_{m}", make_cayley_z2xz6(gens)))

    d6_syms = [(1, 0), (2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)]
    for m in range(1, 1 << len(d6_syms)):
        if m.bit_count() in (3, 4, 5, 6):
            gens = [d6_syms[i] for i in range(len(d6_syms)) if (m >> i) & 1]
            candidates.append((f"D6_cay_{m}", make_cayley_d6(gens)))

    for a in (0, 1, 2, 3, 5, 7):
        for b in (1, 3, 5, 7, 11, 21, 27, 42):
            for c in (0, 1, 2, 3, 5, 7):
                candidates.append((f"DC6_{a}_{b}_{c}", make_double_circulant_12(a, b, c)))

    # Add random k-regular graphs (k = 3,4,5,6)
    reg_checked = 0
    for deg in (3, 4, 5, 6):
        for trial in range(60):
            stubs = [v for v in range(12) for _ in range(deg)]
            for _ in range(15):
                rng.shuffle(stubs)
                adj = [0] * 12
                ok = True
                for i in range(0, len(stubs), 2):
                    u, v = stubs[i], stubs[i + 1]
                    if u == v or ((adj[u] >> v) & 1):
                        ok = False
                        break
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
                if ok:
                    reg_checked += 1
                    candidates.append((f"reg{deg}_{trial}", adj))
                    break

    scored: List[Tuple[int, int, str, List[int], List[bool], List[int]]] = []
    seen_adj = set()
    for name, adj in candidates:
        key = tuple(adj)
        if key in seen_adj:
            continue
        seen_adj.add(key)
        deg_masks, forb = cws_translate_graph(adj)
        verts = cws_allowed_vertices(deg_masks, forb)
        if len(verts) >= 15:
            scored.append((len(verts), -len(deg_masks), name, adj, forb, verts))

    scored.sort(reverse=True)
    # Also select small-m (<= 350) graphs with highest |V1| for exact MaxClique proofs!
    small_scored = [item for item in scored if item[0] <= 350]
    large_scored = [item for item in scored if item[0] > 350]

    best_K = 1
    best_witness: Optional[Dict[str, object]] = None
    exact_solved = 0
    sat_checked = 0
    top_graphs_summary: List[Dict[str, object]] = []

    # 1. Exact Tomita MaxClique on top 30 small-V1 graphs (fast, exact!)
    for m, _, name, adj, forb, verts in small_scored[:30]:
        if time.monotonic() - t0 > 10.0:
            break
        clq_sz, clq, proved = exact_max_clique_bitset(verts, forb, time_limit_s=1.0)
        K_found = 1 + clq_sz
        if proved:
            exact_solved += 1
        if K_found > best_K:
            cw = [0] + clq
            assert verify_cws_exhaustive(adj, cw)
            best_K = K_found
            best_witness = {"graph": name, "adj": adj, "K": K_found, "codewords": cw}
        if len(top_graphs_summary) < 6:
            top_graphs_summary.append({
                "graph": name,
                "allowed_verts": m,
                "K_found": K_found,
                "exact_proved": proved,
            })

    # 2. Tabu local search on top large-V1 graphs + cadical SAT on medium-V1 (350 < m <= 600)
    for m, _, name, adj, forb, verts in large_scored[:8]:
        if time.monotonic() - t0 > 18.0:
            break
        clq_sz, clq = tabu_local_clique(verts, forb, rng, time_limit_s=0.8)
        K_found = 1 + clq_sz
        if K_found > best_K:
            cw = [0] + clq
            assert verify_cws_exhaustive(adj, cw)
            best_K = K_found
            best_witness = {"graph": name, "adj": adj, "K": K_found, "codewords": cw}
        if len(top_graphs_summary) < 12:
            top_graphs_summary.append({
                "graph": name,
                "allowed_verts": m,
                "K_found": K_found,
                "exact_proved": False,
                "sat_status": "tabu_only",
            })

    med_scored = [item for item in large_scored if item[0] <= 600]
    for m, _, name, adj, forb, verts in med_scored[:3]:
        if time.monotonic() - t0 > 26.0 or solver_bin is None:
            break
        sat_clq = sat_check_clique_ge(verts, forb, max(16, best_K), solver_bin, timeout_s=4.0)
        sat_checked += 1
        if sat_clq:
            cw_sat = [0] + sat_clq
            assert verify_cws_exhaustive(adj, cw_sat)
            K_found = len(cw_sat)
            best_K = K_found
            best_witness = {"graph": name, "adj": adj, "K": K_found, "codewords": cw_sat}
            sat_res = "SAT"
        elif sat_clq == []:
            sat_res = f"UNSAT_K>={max(16, best_K)+1}"
        else:
            sat_res = "TIMEOUT"
        top_graphs_summary.append({
            "graph": name,
            "allowed_verts": m,
            "K_found": len(sat_clq) + 1 if sat_clq else None,
            "exact_proved": sat_clq == [],
            "sat_status": sat_res,
        })

    return {
        "gap_id": "cws-12-k-d4",
        "bounds": [16, 20],
        "best_K": best_K,
        "improved_gt_16": best_K > 16,
        "graphs_screened": len(seen_adj),
        "small_v1_candidates": len(small_scored),
        "large_v1_candidates": len(large_scored),
        "exact_max_clique_proved": exact_solved,
        "sat_invocations": sat_checked,
        "sat_solver": solver_bin,
        "top_graphs": top_graphs_summary,
        "best_witness": best_witness,
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


# ---------------------------------------------------------------------------
# 2. Exact `fractions.Fraction` Shor-Laflamme + Rains Shadow LP & `[[14,2,5]]`
# ---------------------------------------------------------------------------

def krawtchouk(j: int, i: int, n: int) -> int:
    tot = 0
    for r in range(j + 1):
        if r <= i and (j - r) <= (n - i):
            term = (3 ** (j - r)) * math.comb(i, r) * math.comb(n - i, j - r)
            tot += -term if (r & 1) else term
    return tot


def shor_laflamme_fraction_lp(
    n: int,
    K: Fraction,
    d: int,
    include_shadow: bool = True,
    pure_only: bool = False,
) -> Dict[str, object]:
    t0 = time.monotonic()
    scale = K / Fraction(1 << n)
    eq_rows: List[Tuple[List[Fraction], Fraction]] = []
    ge_rows: List[Tuple[List[Fraction], Fraction]] = []

    eq_rows.append(([Fraction(1)] * n, Fraction(1 << n) / K - Fraction(1)))

    for j in range(1, n + 1):
        row = [scale * krawtchouk(j, i, n) for i in range(1, n + 1)]
        row[j - 1] -= Fraction(1)
        const_val = scale * krawtchouk(j, 0, n)
        if j < d:
            if pure_only:
                r_a = [Fraction(0)] * n
                r_a[j - 1] = Fraction(1)
                eq_rows.append((r_a, Fraction(0)))
                r_b = [scale * krawtchouk(j, i, n) for i in range(1, n + 1)]
                eq_rows.append((r_b, -const_val))
            else:
                eq_rows.append((row, -const_val))
        else:
            ge_rows.append((row, -const_val))

    if include_shadow:
        for j in range(0, n + 1):
            row = [scale * ((-1) ** i) * krawtchouk(j, i, n) for i in range(1, n + 1)]
            const_val = scale * krawtchouk(j, 0, n)
            ge_rows.append((row, -const_val))

    all_rows: List[Tuple[List[Fraction], Fraction, int]] = []
    for coeffs, rhs in eq_rows:
        if rhs < 0:
            all_rows.append(([-c for c in coeffs], -rhs, 0))
        else:
            all_rows.append((list(coeffs), rhs, 0))
    for coeffs, rhs in ge_rows:
        if rhs < 0:
            all_rows.append(([-c for c in coeffs], -rhs, -1))
        else:
            all_rows.append((list(coeffs), rhs, 1))

    m = len(all_rows)
    n_ge = sum(1 for _, _, tp in all_rows if tp == 1)
    n_le = sum(1 for _, _, tp in all_rows if tp == -1)
    n_art = sum(1 for _, _, tp in all_rows if tp in (0, 1))

    total_cols = n + n_ge + n_le + n_art
    tableau: List[List[Fraction]] = [[Fraction(0)] * (total_cols + 1) for _ in range(m + 1)]
    basis = [0] * m
    ge_idx = le_idx = art_idx = 0
    art_cols: List[int] = []

    for r_i, (coeffs, rhs, tp) in enumerate(all_rows):
        for c_i in range(n):
            tableau[r_i][c_i] = coeffs[c_i]
        tableau[r_i][-1] = rhs
        if tp == -1:
            sc = n + n_ge + le_idx
            tableau[r_i][sc] = Fraction(1)
            basis[r_i] = sc
            le_idx += 1
        elif tp == 1:
            sc = n + ge_idx
            ac = n + n_ge + n_le + art_idx
            tableau[r_i][sc] = Fraction(-1)
            tableau[r_i][ac] = Fraction(1)
            basis[r_i] = ac
            art_cols.append(ac)
            ge_idx += 1
            art_idx += 1
        else:
            ac = n + n_ge + n_le + art_idx
            tableau[r_i][ac] = Fraction(1)
            basis[r_i] = ac
            art_cols.append(ac)
            art_idx += 1

    for ac in art_cols:
        tableau[m][ac] = Fraction(1)
    for r_i in range(m):
        if basis[r_i] in art_cols:
            for c_i in range(total_cols + 1):
                tableau[m][c_i] -= tableau[r_i][c_i]

    iters = 0
    while True:
        iters += 1
        enter = -1
        for c_i in range(total_cols):
            if tableau[m][c_i] < 0:
                enter = c_i
                break
        if enter < 0:
            break
        leave = -1
        best_ratio: Optional[Fraction] = None
        for r_i in range(m):
            a_ij = tableau[r_i][enter]
            if a_ij > 0:
                ratio = tableau[r_i][-1] / a_ij
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[r_i] < basis[leave]):
                    best_ratio = ratio
                    leave = r_i
        if leave < 0:
            break
        piv = tableau[leave][enter]
        for c_i in range(total_cols + 1):
            tableau[leave][c_i] /= piv
        for r_i in range(m + 1):
            if r_i != leave and tableau[r_i][enter] != 0:
                fac = tableau[r_i][enter]
                for c_i in range(total_cols + 1):
                    tableau[r_i][c_i] -= fac * tableau[leave][c_i]
        basis[leave] = enter

    obj_val = -tableau[m][-1]
    feasible = (obj_val == 0)
    elapsed = time.monotonic() - t0
    if feasible:
        A_sol = [Fraction(1)] + [Fraction(0)] * n
        for r_i in range(m):
            if basis[r_i] < n:
                A_sol[basis[r_i] + 1] = tableau[r_i][-1]
        B_sol = [scale * sum(Fraction(krawtchouk(j, i, n)) * A_sol[i] for i in range(n + 1)) for j in range(n + 1)]
        Sh_sol = [scale * sum(Fraction(((-1) ** i) * krawtchouk(j, i, n)) * A_sol[i] for i in range(n + 1)) for j in range(n + 1)]
        assert sum(A_sol) == Fraction(1 << n) / K
        assert all(A_sol[j] >= 0 and B_sol[j] >= A_sol[j] for j in range(n + 1))
        assert all(B_sol[j] == A_sol[j] for j in range(1, d))
        if include_shadow:
            assert all(Sh_sol[j] >= 0 for j in range(n + 1))
        return {
            "n": n,
            "K": str(K),
            "d": d,
            "include_shadow": include_shadow,
            "pure_only": pure_only,
            "feasible": True,
            "simplex_iters": iters,
            "elapsed_s": round(elapsed, 4),
            "A_sample": [str(x) for x in A_sol[:6]],
            "B_sample": [str(x) for x in B_sol[:6]],
        }
    return {
        "n": n,
        "K": str(K),
        "d": d,
        "include_shadow": include_shadow,
        "pure_only": pure_only,
        "feasible": False,
        "min_artificial_sum": str(obj_val),
        "simplex_iters": iters,
        "elapsed_s": round(elapsed, 4),
    }


def z3_stabilizer_14_2_5_int_macwilliams(timeout_ms: int = 10000) -> Dict[str, object]:
    t0 = time.monotonic()
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    n = 14
    A = [z3.IntVal(1)] + [z3.Int(f"A_{i}") for i in range(1, n + 1)]
    for i in range(1, n + 1):
        s.add(A[i] >= 0)
    s.add(z3.Sum(A) == 4096)
    for j in range(1, n + 1):
        bj_num = z3.Sum([krawtchouk(j, i, n) * A[i] for i in range(n + 1)])
        sh_num = z3.Sum([((-1) ** i) * krawtchouk(j, i, n) * A[i] for i in range(n + 1)])
        Bj = z3.Int(f"B_{j}")
        Shj = z3.Int(f"Sh_{j}")
        s.add(bj_num == 4096 * Bj, sh_num == 4096 * Shj, Shj >= 0)
        s.add(Bj == A[j] if j < 5 else Bj >= A[j])
    sh0_num = z3.Sum([((-1) ** i) * A[i] for i in range(n + 1)])
    Sh0 = z3.Int("Sh_0")
    s.add(sh0_num == 4096 * Sh0, Sh0 >= 0)
    res = s.check()
    out: Dict[str, object] = {
        "n": 14,
        "k": 2,
        "d": 5,
        "integer_stabilizer_macwilliams_status": str(res),
        "elapsed_s": round(time.monotonic() - t0, 4),
    }
    if res == z3.sat:
        m = s.model()
        out["A_example"] = [1] + [m.evaluate(A[i]).as_long() for i in range(1, n + 1)]
    return out


# ---------------------------------------------------------------------------
# 3. Genuine Symplectic Complement Sampling for Non-CSS [[14, 2, d]]
# ---------------------------------------------------------------------------

def gf2_nullspace(rows: Sequence[int], n_cols: int) -> List[int]:
    """Compute basis of GF(2) nullspace of rows (each bitmask of n_cols bits)."""
    hm = list(rows)
    hpivs: List[int] = []
    hr_idx = 0
    for col in range(n_cols):
        piv = -1
        for r in range(hr_idx, len(hm)):
            if (hm[r] >> col) & 1:
                piv = r
                break
        if piv < 0:
            continue
        hm[hr_idx], hm[piv] = hm[piv], hm[hr_idx]
        p = hm[hr_idx]
        for r in range(len(hm)):
            if r != hr_idx and ((hm[r] >> col) & 1):
                hm[r] ^= p
        hpivs.append(col)
        hr_idx += 1
    piv_set = set(hpivs)
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    basis: List[int] = []
    for fc in free_cols:
        v = 1 << fc
        for row, pc in zip(hm[:len(hpivs)], hpivs):
            if (row >> fc) & 1:
                v |= 1 << pc
        basis.append(v)
    return basis


def symplectic_dist_check_14_2(gens: Sequence[int], min_d: int = 4) -> int:
    """Exact 65536-vector centralizer distance for rank-12 commuting stabilizer on n=14."""
    n = 14
    mask14 = (1 << n) - 1
    # Check pairwise commutation and rank 12
    rref: List[Tuple[int, int]] = []
    mat = list(gens)
    for col in range(2 * n):
        piv = -1
        for r in range(len(rref), len(mat)):
            if (mat[r] >> col) & 1:
                piv = r
                break
        if piv < 0:
            continue
        ri = len(rref)
        mat[ri], mat[piv] = mat[piv], mat[ri]
        p = mat[ri]
        for r in range(len(mat)):
            if r != ri and ((mat[r] >> col) & 1):
                mat[r] ^= p
        rref.append((col, p))
    if len(rref) != 12:
        return -1

    # Symplectic dual rows: swap X (low 14 bits) and Z (high 14 bits)
    h_rows = [((g >> n) & mask14) | ((g & mask14) << n) for g in gens]
    perp_basis = gf2_nullspace(h_rows, 2 * n)
    if len(perp_basis) != 16:
        return -1

    log_basis: List[int] = []
    cur_rref = list(rref)
    for b in perp_basis:
        rem = b
        for pc, prow in cur_rref:
            if (rem >> pc) & 1:
                rem ^= prow
        if rem != 0:
            log_basis.append(b)
            lsb = rem & -rem
            cur_rref.append((lsb.bit_length() - 1, rem))
            if len(log_basis) == 4:
                break
    if len(log_basis) != 4:
        return -1

    s_vecs = [0] * 4096
    for mask in range(1, 4096):
        lsb = mask & -mask
        idx = lsb.bit_length() - 1
        s_vecs[mask] = s_vecs[mask ^ lsb] ^ gens[idx]

    log_vecs = [0] * 16
    for mask in range(1, 16):
        lsb = mask & -mask
        idx = lsb.bit_length() - 1
        log_vecs[mask] = log_vecs[mask ^ lsb] ^ log_basis[idx]

    best_d = n + 1
    for lm in range(1, 16):
        lv = log_vecs[lm]
        for sv in s_vecs:
            v = lv ^ sv
            w = ((v & mask14) | (v >> n)).bit_count()
            if w < best_d:
                best_d = w
                if best_d < min_d:
                    return best_d
    return best_d


def random_symplectic_14_2(rng: random.Random) -> List[int]:
    """Sample a guaranteed rank-12 pairwise-commuting stabilizer subspace of F_2^{28}."""
    n = 14
    mask14 = (1 << n) - 1
    gens: List[int] = []
    dual_rows: List[int] = []
    rref: List[Tuple[int, int]] = []
    for _step in range(12):
        # Nullspace of dual_rows has dimension 28 - step
        perp = gf2_nullspace(dual_rows, 2 * n)
        # Filter to vectors linearly independent of current gens
        rem_basis: List[int] = []
        for b in perp:
            x = b
            for pc, prow in rref:
                if (x >> pc) & 1:
                    x ^= prow
            if x != 0:
                rem_basis.append(b)
        # Pick random non-zero linear combination of perp (guaranteed to commute with all gens!)
        while True:
            vec = 0
            for b in perp:
                if rng.getrandbits(1):
                    vec ^= b
            rem = vec
            for pc, prow in rref:
                if (rem >> pc) & 1:
                    rem ^= prow
            if rem != 0:
                gens.append(vec)
                dual_rows.append(((vec >> n) & mask14) | ((vec & mask14) << n))
                lsb = rem & -rem
                rref.append((lsb.bit_length() - 1, rem))
                break
    return gens


def search_noncss_14_2_5() -> Dict[str, object]:
    t0 = time.monotonic()
    rng = random.Random(20261206)
    best_d = 0
    best_gens: Optional[List[Tuple[int, int]]] = None
    tested = 0
    dist_hist: Dict[int, int] = {}
    n = 14
    mask14 = (1 << n) - 1

    # 1. Sample guaranteed-valid rank-12 non-CSS stabilizer codes + local generator swap hill-climb
    while time.monotonic() - t0 < 15.0 and best_d < 5:
        gens = random_symplectic_14_2(rng)
        tested += 1
        d_val = symplectic_dist_check_14_2(gens, min_d=max(3, best_d))
        dist_hist[d_val] = dist_hist.get(d_val, 0) + 1
        if d_val > best_d:
            best_d = d_val
            best_gens = [(g & mask14, (g >> n) & mask14) for g in gens]
        # If d_val >= 3, try mutating 1 generator inside the remaining 16-dim orthogonal complement!
        if d_val >= 3 and best_d < 5:
            cur_gens = list(gens)
            cur_d = d_val
            for _mut in range(12):
                if time.monotonic() - t0 > 15.0:
                    break
                drop = rng.randrange(12)
                sub = [cur_gens[i] for i in range(12) if i != drop]
                dual_rows = [((g >> n) & mask14) | ((g & mask14) << n) for g in sub]
                perp = gf2_nullspace(dual_rows, 2 * n)
                cand_vec = 0
                for b in perp:
                    if rng.getrandbits(1):
                        cand_vec ^= b
                trial_gens = sub + [cand_vec]
                tested += 1
                nd = symplectic_dist_check_14_2(trial_gens, min_d=cur_d)
                if nd >= cur_d:
                    cur_gens = trial_gens
                    cur_d = nd
                    if nd > best_d:
                        best_d = nd
                        best_gens = [(g & mask14, (g >> n) & mask14) for g in cur_gens]
                        if best_d >= 5:
                            break

    return {
        "best_d_found": best_d,
        "stabilizer_codes_tested": tested,
        "dist_histogram": dist_hist,
        "best_gens": best_gens,
        "elapsed_s": round(time.monotonic() - t0, 3),
    }


def run_qecc_14_2_noncss() -> Dict[str, object]:
    lp_sanity = {
        "cws_5_6_2_feasible": shor_laflamme_fraction_lp(5, Fraction(6), 2, include_shadow=True)["feasible"],
        "cws_5_7_2_infeasible": not shor_laflamme_fraction_lp(5, Fraction(7), 2, include_shadow=True)["feasible"],
        "cws_10_24_3_feasible": shor_laflamme_fraction_lp(10, Fraction(24), 3, include_shadow=True)["feasible"],
        "cws_10_25_3_infeasible": not shor_laflamme_fraction_lp(10, Fraction(25), 3, include_shadow=True)["feasible"],
        "cws_12_20_4_feasible": shor_laflamme_fraction_lp(12, Fraction(20), 4, include_shadow=True)["feasible"],
        "cws_12_21_4_infeasible": not shor_laflamme_fraction_lp(12, Fraction(21), 4, include_shadow=True)["feasible"],
    }
    assert all(lp_sanity.values()), f"LP sanity check failed: {lp_sanity}"

    lp_14_4_5_general = shor_laflamme_fraction_lp(14, Fraction(4), 5, include_shadow=True, pure_only=False)
    lp_14_4_5_pure = shor_laflamme_fraction_lp(14, Fraction(4), 5, include_shadow=True, pure_only=True)
    z3_14_2_5 = z3_stabilizer_14_2_5_int_macwilliams()
    stab_search = search_noncss_14_2_5()
    lp_proves_ub4 = not lp_14_4_5_general["feasible"]

    return {
        "gap_id": "qecc-14-2-noncss",
        "bounds": [4, 5],
        "lp_sanity_checks": lp_sanity,
        "lp_14_4_5_general_with_shadow": lp_14_4_5_general,
        "lp_14_4_5_pure_with_shadow": lp_14_4_5_pure,
        "z3_integer_stabilizer_macwilliams": z3_14_2_5,
        "lp_proves_ub4": lp_proves_ub4,
        "stabilizer_search": stab_search,
        "best_distance_found": max(4, stab_search["best_d_found"]),
        "improved": stab_search["best_d_found"] >= 5 or lp_proves_ub4,
    }


def main() -> None:
    t0 = time.monotonic()
    cws_res = search_cws_12_k_d4()
    qecc_res = run_qecc_14_2_noncss()
    out = {
        "cws_12_k_d4": cws_res,
        "qecc_14_2_noncss": qecc_res,
        "total_elapsed_s": round(time.monotonic() - t0, 3),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
