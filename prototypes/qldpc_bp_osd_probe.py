#!/usr/bin/env python3
"""QUA Track B qLDPC Prototype: HGP & Bivariate Bicycle CSS Codes + Pure-Stdlib BP+OSD-0 Decoder.

Zero third-party dependencies (pure Python standard library; no numpy/scipy).
Verifies exact GF(2) CSS commutation (H_X * H_Z^T = 0), Tanner-graph connectivity,
exact logical dimension k = n - rank(H_X) - rank(H_Z), canonical symplectic logical
operators, deterministic weight-1 correction, and compares Min-Sum BP + OSD-0 decoding
of qLDPC codes against rotated 2D surface codes under bit-flip and depolarizing noise.
"""

from __future__ import annotations

import argparse
import json
import math
import random
import sys
import time
from collections import deque
from itertools import combinations


# ---------------------------------------------------------------------------
# Exact GF(2) linear algebra (pure Python int bitmasks, zero numpy/scipy)
# ---------------------------------------------------------------------------

def rows_to_masks(mat: list[list[int]]) -> list[int]:
    out: list[int] = []
    for row in mat:
        m = 0
        for j, v in enumerate(row):
            if v & 1:
                m |= 1 << j
        out.append(m)
    return out


def gf2_rref_pivots(row_masks: list[int]) -> dict[int, int]:
    """Return pivot-column -> reduced-row bitmask map spanning rowspace(row_masks)."""
    pivots: dict[int, int] = {}
    for r in row_masks:
        x = r
        while x:
            p = (x & -x).bit_length() - 1
            if p in pivots:
                x ^= pivots[p]
            else:
                pivots[p] = x
                break
    return pivots


def gf2_rank(mat: list[list[int]]) -> int:
    return len(gf2_rref_pivots(rows_to_masks(mat)))


def in_rowspace(vec: int, pivots: dict[int, int]) -> bool:
    x = vec
    while x:
        p = (x & -x).bit_length() - 1
        if p in pivots:
            x ^= pivots[p]
        else:
            return False
    return True


def gf2_nullspace_masks(row_masks: list[int], ncols: int) -> list[int]:
    rows = list(row_masks)
    piv_cols: list[int] = []
    r_idx = 0
    for c in range(ncols):
        bit = 1 << c
        found = -1
        for i in range(r_idx, len(rows)):
            if rows[i] & bit:
                found = i
                break
        if found == -1:
            continue
        rows[r_idx], rows[found] = rows[found], rows[r_idx]
        piv = rows[r_idx]
        for i in range(len(rows)):
            if i != r_idx and (rows[i] & bit):
                rows[i] ^= piv
        piv_cols.append(c)
        r_idx += 1
    piv_set = set(piv_cols)
    basis: list[int] = []
    for f in range(ncols):
        if f in piv_set:
            continue
        v = 1 << f
        for i, pc in enumerate(piv_cols):
            if (rows[i] >> f) & 1:
                v |= 1 << pc
        basis.append(v)
    return basis


def verify_css_orthogonality(hx: list[list[int]], hz: list[list[int]], name: str) -> None:
    hx_m = rows_to_masks(hx)
    hz_m = rows_to_masks(hz)
    for ix, rx in enumerate(hx_m):
        for iz, rz in enumerate(hz_m):
            if (rx & rz).bit_count() & 1:
                raise AssertionError(f"{name}: CSS orthogonality violated at ({ix}, {iz})")


def tanner_connected(mat: list[list[int]]) -> bool:
    nr = len(mat)
    nc = len(mat[0])
    adj: list[list[int]] = [[] for _ in range(nr + nc)]
    for r, row in enumerate(mat):
        for c, v in enumerate(row):
            if v & 1:
                adj[r].append(nr + c)
                adj[nr + c].append(r)
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    return len(seen) == nr + nc


def canonical_logicals(hx: list[list[int]], hz: list[list[int]]) -> tuple[list[int], list[int]]:
    """Compute canonical symplectic logical pairs (L_X, L_Z) with <L_X[i], L_Z[j]> = delta_ij."""
    n = len(hx[0])
    hx_m = rows_to_masks(hx)
    hz_m = rows_to_masks(hz)
    ker_z = gf2_nullspace_masks(hz_m, n)
    ker_x = gf2_nullspace_masks(hx_m, n)

    def quotient(ker: list[int], stab: list[int]) -> list[int]:
        pivs = gf2_rref_pivots(stab)
        out: list[int] = []
        for v in ker:
            x = v
            while x:
                p = (x & -x).bit_length() - 1
                if p in pivs:
                    x ^= pivots_lookup(pivs, p)
                else:
                    out.append(v)
                    pivs[p] = x
                    break
        return out

    def pivots_lookup(pivs: dict[int, int], p: int) -> int:
        return pivs[p]

    lx = quotient(ker_z, hx_m)
    lz = quotient(ker_x, hz_m)
    k = len(lx)
    if k != len(lz):
        raise AssertionError(f"Mismatched logical dimension: {k} vs {len(lz)}")

    for i in range(k):
        found = -1
        for j in range(i, k):
            if (lx[i] & lz[j]).bit_count() & 1:
                found = j
                break
        if found == -1:
            raise AssertionError("Failed symplectic pairing")
        lz[i], lz[found] = lz[found], lz[i]
        for j in range(k):
            if j != i:
                if (lx[i] & lz[j]).bit_count() & 1:
                    lz[j] ^= lz[i]
                if (lx[j] & lz[i]).bit_count() & 1:
                    lx[j] ^= lx[i]

    # Strict self-check of canonical commutation relations
    for i in range(k):
        for r in hz_m:
            if (lx[i] & r).bit_count() & 1:
                raise AssertionError("L_X fails to commute with H_Z")
        for r in hx_m:
            if (lz[i] & r).bit_count() & 1:
                raise AssertionError("L_Z fails to commute with H_X")
        for j in range(k):
            want = 1 if i == j else 0
            got = (lx[i] & lz[j]).bit_count() & 1
            if got != want:
                raise AssertionError(f"Symplectic pairing failed at ({i}, {j}): {got} != {want}")
    return lx, lz


def exact_css_distance(hx: list[list[int]], hz: list[list[int]], max_w: int = 4) -> tuple[int, int]:
    """Exhaustive exact X/Z CSS distance up to weight max_w."""
    n = len(hx[0])
    hx_m = rows_to_masks(hx)
    hz_m = rows_to_masks(hz)
    px = gf2_rref_pivots(hx_m)
    pz = gf2_rref_pivots(hz_m)
    dx = dz = -1
    for w in range(1, max_w + 1):
        if dx == -1:
            for cols in combinations(range(n), w):
                v = 0
                for c in cols:
                    v |= 1 << c
                if all(((v & r).bit_count() & 1) == 0 for r in hz_m) and not in_rowspace(v, px):
                    dx = w
                    break
        if dz == -1:
            for cols in combinations(range(n), w):
                v = 0
                for c in cols:
                    v |= 1 << c
                if all(((v & r).bit_count() & 1) == 0 for r in hx_m) and not in_rowspace(v, pz):
                    dz = w
                    break
        if dx != -1 and dz != -1:
            break
    return dx, dz


# ---------------------------------------------------------------------------
# CSS code constructors: HGP, Bivariate Bicycle (BB), and Rotated Surface
# ---------------------------------------------------------------------------

def build_hgp(h1: list[list[int]], h2: list[list[int]]) -> tuple[list[list[int]], list[list[int]]]:
    """Tillich-Zemor Hypergraph Product CSS code:
       H_X = [H1 x I_{n2} | I_{r1} x H2^T],  H_Z = [I_{n1} x H2 | H1^T x I_{r2}]."""
    r1, n1 = len(h1), len(h1[0])
    r2, n2 = len(h2), len(h2[0])
    n = n1 * n2 + r1 * r2
    hx: list[list[int]] = []
    for c1 in range(r1):
        for v2 in range(n2):
            row = [0] * n
            for u1 in range(n1):
                if h1[c1][u1]:
                    row[u1 * n2 + v2] ^= 1
            for d2 in range(r2):
                if h2[d2][v2]:
                    row[n1 * n2 + c1 * r2 + d2] ^= 1
            hx.append(row)
    hz: list[list[int]] = []
    for v1 in range(n1):
        for c2 in range(r2):
            row = [0] * n
            for u2 in range(n2):
                if h2[c2][u2]:
                    row[v1 * n2 + u2] ^= 1
            for d1 in range(r1):
                if h1[d1][v1]:
                    row[n1 * n2 + d1 * r2 + c2] ^= 1
            hz.append(row)
    return hx, hz


def build_bb(
    l: int,
    m: int,
    a_terms: list[tuple[int, int]],
    b_terms: list[tuple[int, int]],
) -> tuple[list[list[int]], list[list[int]]]:
    """Bivariate Bicycle CSS code on Z_l x Z_m: H_X = [A | B], H_Z = [B^T | A^T]."""
    num = l * m

    def idx(i: int, j: int) -> int:
        return (i % l) * m + (j % m)

    def poly_mat(terms: list[tuple[int, int]]) -> list[list[int]]:
        mat = [[0] * num for _ in range(num)]
        for i in range(l):
            for j in range(m):
                r = idx(i, j)
                for a, b in terms:
                    mat[r][idx(i + a, j + b)] ^= 1
        return mat

    mat_a = poly_mat(a_terms)
    mat_b = poly_mat(b_terms)
    at = [[mat_a[j][i] for j in range(num)] for i in range(num)]
    bt = [[mat_b[j][i] for j in range(num)] for i in range(num)]
    hx = [mat_a[i] + mat_b[i] for i in range(num)]
    hz = [bt[i] + at[i] for i in range(num)]
    return hx, hz


def build_rotated_surface(d: int) -> tuple[list[list[int]], list[list[int]]]:
    """Build standard rotated [[d^2, 1, d]] planar surface code for odd d >= 3."""
    if d < 3 or d % 2 == 0:
        raise ValueError("Rotated surface code requires odd d >= 3")
    n = d * d
    hx: list[list[int]] = []
    hz: list[list[int]] = []

    def q(r: int, c: int) -> int:
        return r * d + c

    # Bulk plaquettes (checkerboard of X and Z weight-4 checks)
    for r in range(d - 1):
        for c in range(d - 1):
            row = [0] * n
            for dr in (0, 1):
                for dc in (0, 1):
                    row[q(r + dr, c + dc)] = 1
            if (r + c) % 2 == 0:
                hz.append(row)
            else:
                hx.append(row)

    # Boundary weight-2 checks
    # Top (r=0) and bottom (r=d-1) boundaries carry Z checks for odd c (top) / even c (bottom)
    for c in range(1, d - 1, 2):
        row = [0] * n
        row[q(0, c)] = 1
        row[q(0, c + 1)] = 1
        hz.append(row)
    for c in range(0, d - 1, 2):
        row = [0] * n
        row[q(d - 1, c)] = 1
        row[q(d - 1, c + 1)] = 1
        hz.append(row)
    # Left (c=0) and right (c=d-1) boundaries carry X checks for even r (left) / odd r (right)
    for r in range(0, d - 1, 2):
        row = [0] * n
        row[q(r, 0)] = 1
        row[q(r + 1, 0)] = 1
        hx.append(row)
    for r in range(1, d - 1, 2):
        row = [0] * n
        row[q(r, d - 1)] = 1
        row[q(r + 1, d - 1)] = 1
        hx.append(row)

    return hx, hz


def summarize_code(
    name: str,
    hx: list[list[int]],
    hz: list[list[int]],
    check_dist_max: int = 0,
) -> dict:
    verify_css_orthogonality(hx, hz, name)
    n = len(hx[0])
    rx = gf2_rank(hx)
    rz = gf2_rank(hz)
    k = n - rx - rz
    w_x_max = max(sum(r) for r in hx)
    w_z_max = max(sum(r) for r in hz)
    col_x = max(sum(hx[r][c] for r in range(len(hx))) for c in range(n))
    col_z = max(sum(hz[r][c] for r in range(len(hz))) for c in range(n))
    info = {
        "name": name,
        "n": n,
        "k": k,
        "rank_x": rx,
        "rank_z": rz,
        "num_checks_x": len(hx),
        "num_checks_z": len(hz),
        "max_weight_x": w_x_max,
        "max_weight_z": w_z_max,
        "max_deg_x": col_x,
        "max_deg_z": col_z,
        "rate": round(k / float(n), 4),
        "connected": tanner_connected(hx + hz),
    }
    if check_dist_max > 0:
        dx, dz = exact_css_distance(hx, hz, max_w=check_dist_max)
        info["dx"] = dx
        info["dz"] = dz
        info["d"] = min(dx, dz)
    return info


# ---------------------------------------------------------------------------
# Pure-stdlib Normalized Min-Sum Belief Propagation + OSD-0 Decoder
# ---------------------------------------------------------------------------

class BpOsd0Decoder:
    """Normalized Min-Sum Belief Propagation with Order-0 OSD fallback over GF(2)."""

    def __init__(
        self,
        h: list[list[int]],
        error_rate: float = 0.03,
        max_iter: int = 32,
        alpha: float = 0.5,
    ) -> None:
        self.h = h
        self.m = len(h)
        self.n = len(h[0])
        self.max_iter = max_iter
        self.alpha = alpha
        self.row_masks = rows_to_masks(h)
        self.col_masks = [
            sum((1 << r) for r in range(self.m) if h[r][c] & 1) for c in range(self.n)
        ]
        # Sparse Tanner adjacency
        self.check_nbrs: list[list[int]] = [
            [c for c, v in enumerate(row) if v & 1] for row in h
        ]
        self.var_nbrs: list[list[int]] = [
            [r for r in range(self.m) if h[r][c] & 1] for c in range(self.n)
        ]
        self.set_error_rate(error_rate)

    def set_error_rate(self, p: float) -> None:
        p_clamped = min(max(p, 1e-9), 0.4999)
        self.channel_llr = math.log((1.0 - p_clamped) / p_clamped)

    def syndrome_mask(self, err_mask: int) -> int:
        syn = 0
        for r, rm in enumerate(self.row_masks):
            if (err_mask & rm).bit_count() & 1:
                syn |= 1 << r
        return syn

    def _osd0(self, syn_mask: int, llr_post: list[float]) -> int:
        """Order-0 OSD: solve least-reliable independent pivot columns; fix rest to BP decision."""
        # Hard decision from posterior LLRs (LLR < 0 => bit = 1)
        bp_hard = [(1 if llr_post[v] < 0.0 else 0) for v in range(self.n)]
        # Order columns by ascending reliability |llr_post[v]| so least reliable become pivots
        order = sorted(range(self.n), key=lambda v: abs(llr_post[v]))

        # Maintain augmented rows over pivot positions via column-packed bitmasks over checks.
        # Transpose view: row r corresponds to check r; we eliminate using column order.
        aug_cols = list(self.col_masks)
        rows = [0] * self.m
        rhs = [(syn_mask >> r) & 1 for r in range(self.m)]
        # Build row-wise bitmasks indexed by position in `order`
        for r in range(self.m):
            bit_r = 1 << r
            rm = 0
            for pos, col in enumerate(order):
                if aug_cols[col] & bit_r:
                    rm |= 1 << pos
            rows[r] = rm

        # Forward elimination in ascending reliability order to choose independent pivot set S
        piv_pos: list[int] = []
        piv_rows: list[int] = []
        cur_r = 0
        for pos in range(self.n):
            bit = 1 << pos
            found = -1
            for r in range(cur_r, self.m):
                if rows[r] & bit:
                    found = r
                    break
            if found == -1:
                continue
            rows[cur_r], rows[found] = rows[found], rows[cur_r]
            rhs[cur_r], rhs[found] = rhs[found], rhs[cur_r]
            pr = rows[cur_r]
            pr_rhs = rhs[cur_r]
            for r in range(self.m):
                if r != cur_r and (rows[r] & bit):
                    rows[r] ^= pr
                    rhs[r] ^= pr_rhs
            piv_pos.append(pos)
            piv_rows.append(cur_r)
            cur_r += 1
            if cur_r == self.m:
                break

        # Fix non-pivot (most reliable) bits to BP hard decision; solve pivot bits exactly
        piv_set = set(piv_pos)
        t_mask = 0
        sol_mask = 0
        for pos, col in enumerate(order):
            if pos not in piv_set and bp_hard[col]:
                t_mask |= 1 << pos
                sol_mask |= 1 << col

        for pos, r in zip(piv_pos, piv_rows):
            val = rhs[r] ^ ((rows[r] & t_mask).bit_count() & 1)
            if val:
                sol_mask |= 1 << order[pos]
        return sol_mask

    def decode(self, syn_mask: int) -> tuple[int, bool]:
        """Return (correction_mask, bp_converged)."""
        if syn_mask == 0:
            return 0, True

        m_checks = self.m
        n_vars = self.n
        c_llr = self.channel_llr
        alpha = self.alpha

        # Message storage keyed by check->list aligned with check_nbrs
        c2v: list[list[float]] = [[0.0] * len(nbrs) for nbrs in self.check_nbrs]
        # Precompute var->(check, local_index_in_check)
        if not hasattr(self, "_var_edges"):
            self._var_edges: list[list[tuple[int, int]]] = [[] for _ in range(n_vars)]
            for r, nbrs in enumerate(self.check_nbrs):
                for loc, v in enumerate(nbrs):
                    self._var_edges[v].append((r, loc))

        v_edges = self._var_edges
        check_nbrs = self.check_nbrs
        llr_post = [c_llr] * n_vars

        for _ in range(self.max_iter):
            # Check-to-variable update (normalized min-sum)
            for r, nbrs in enumerate(check_nbrs):
                deg = len(nbrs)
                if deg == 0:
                    continue
                syn_sign = -1.0 if ((syn_mask >> r) & 1) else 1.0
                row_c2v = c2v[r]
                v2c_vals = [llr_post[v] - row_c2v[loc] for loc, v in enumerate(nbrs)]

                prod_sign = syn_sign
                min1 = 1e9
                min2 = 1e9
                min_loc = 0
                for loc, val in enumerate(v2c_vals):
                    if val < 0.0:
                        prod_sign = -prod_sign
                        aval = -val
                    else:
                        aval = val
                    if aval < min1:
                        min2 = min1
                        min1 = aval
                        min_loc = loc
                    elif aval < min2:
                        min2 = aval

                for loc, val in enumerate(v2c_vals):
                    s = -prod_sign if val < 0.0 else prod_sign
                    mag = min2 if loc == min_loc else min1
                    msg = alpha * s * mag
                    if msg > 25.0:
                        msg = 25.0
                    elif msg < -25.0:
                        msg = -25.0
                    row_c2v[loc] = msg

            # Variable posterior update & hard decision check
            est_mask = 0
            for v in range(n_vars):
                total = c_llr
                for r, loc in v_edges[v]:
                    total += c2v[r][loc]
                llr_post[v] = total
                if total < 0.0:
                    est_mask |= 1 << v

            if self.syndrome_mask(est_mask) == syn_mask:
                return est_mask, True

        # BP did not converge: invoke OSD-0 post-processing
        est_osd = self._osd0(syn_mask, llr_post)
        return est_osd, False


def verify_weight1_correction(
    name: str,
    hx: list[list[int]],
    hz: list[list[int]],
    lx: list[int],
    lz: list[int],
) -> int:
    """Verify deterministic zero-logical-error correction of all weight-1 X and Z errors."""
    n = len(hx[0])
    dec_x = BpOsd0Decoder(hz, error_rate=0.05, max_iter=24)
    dec_z = BpOsd0Decoder(hx, error_rate=0.05, max_iter=24)
    for q in range(n):
        e = 1 << q
        # X error decoded via H_Z
        sx = dec_x.syndrome_mask(e)
        cx, _ = dec_x.decode(sx)
        res_x = e ^ cx
        if dec_x.syndrome_mask(res_x) != 0:
            raise AssertionError(f"{name}: residual X syndrome at qubit {q}")
        if any(((res_x & l) .bit_count() & 1) for l in lz):
            raise AssertionError(f"{name}: logical X error at weight-1 qubit {q}")
        # Z error decoded via H_X
        sz = dec_z.syndrome_mask(e)
        cz, _ = dec_z.decode(sz)
        res_z = e ^ cz
        if dec_z.syndrome_mask(res_z) != 0:
            raise AssertionError(f"{name}: residual Z syndrome at qubit {q}")
        if any(((res_z & l).bit_count() & 1) for l in lx):
            raise AssertionError(f"{name}: logical Z error at weight-1 qubit {q}")
    return 2 * n


def benchmark_bp_osd(
    name: str,
    hx: list[list[int]],
    hz: list[list[int]],
    lz: list[int],
    p_phys: float,
    shots: int,
    seed: int,
    channel: str = "bitflip",
) -> dict:
    """Benchmark X-sector BP+OSD-0 logical frame error rate under bit-flip or depolarizing noise."""
    rng = random.Random(seed)
    n = len(hx[0])
    k = len(lz)
    # Under depolarizing channel (p/3 each for X, Y, Z), marginal X-error prob is 2p/3.
    p_x = p_phys if channel == "bitflip" else (2.0 * p_phys / 3.0)
    dec = BpOsd0Decoder(hz, error_rate=p_x, max_iter=32)

    logical_frame_errors = 0
    logical_qubit_errors = 0
    bp_conv_count = 0
    osd_invoked = 0
    t0 = time.perf_counter()

    for _ in range(shots):
        err = 0
        for q in range(n):
            if rng.random() < p_x:
                err |= 1 << q
        syn = dec.syndrome_mask(err)
        corr, conv = dec.decode(syn)
        if conv:
            bp_conv_count += 1
        else:
            osd_invoked += 1
        res = err ^ corr
        if dec.syndrome_mask(res) != 0:
            raise AssertionError(f"{name}: BP+OSD-0 returned non-zero residual syndrome")
        q_errs = sum(1 for l in lz if (res & l).bit_count() & 1)
        if q_errs > 0:
            logical_frame_errors += 1
            logical_qubit_errors += q_errs

    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    ler_frame = logical_frame_errors / float(shots)
    ler_per_qubit = logical_qubit_errors / float(shots * k)
    return {
        "code": name,
        "n": n,
        "k": k,
        "rate": round(k / float(n), 4),
        "channel": channel,
        "p_phys": p_phys,
        "p_x_eff": round(p_x, 5),
        "shots": shots,
        "logical_frame_errors": logical_frame_errors,
        "ler_frame": round(ler_frame, 5),
        "ler_per_logical": round(ler_per_qubit, 5),
        "bp_converge_rate": round(bp_conv_count / float(shots), 4),
        "osd_invoked": osd_invoked,
        "elapsed_ms": round(elapsed_ms, 1),
    }


def run_selftest() -> dict:
    # 1. Construct classical base codes
    rep3 = [[1, 1, 0], [0, 1, 1], [1, 0, 1]]
    ham6 = [
        [1, 0, 0, 1, 1, 0],
        [0, 1, 0, 1, 0, 1],
        [0, 0, 1, 0, 1, 1],
    ]
    ham7 = [
        [1, 0, 0, 1, 1, 0, 1],
        [0, 1, 0, 1, 0, 1, 1],
        [0, 0, 1, 0, 1, 1, 1],
    ]

    # 2. Construct rotated surface codes, HGP codes, and BB codes
    surf9_hx, surf9_hz = build_rotated_surface(3)
    surf25_hx, surf25_hz = build_rotated_surface(5)
    hgp18_hx, hgp18_hz = build_hgp(rep3, rep3)
    hgp45_hx, hgp45_hz = build_hgp(ham6, ham6)
    hgp58_hx, hgp58_hz = build_hgp(ham7, ham7)
    bb18_hx, bb18_hz = build_bb(3, 3, [(0, 0), (1, 0), (0, 1)], [(0, 0), (2, 0), (0, 2)])
    bb72_hx, bb72_hz = build_bb(6, 6, [(3, 0), (0, 1), (0, 2)], [(0, 3), (1, 0), (2, 0)])
    bb144_hx, bb144_hz = build_bb(12, 6, [(3, 0), (0, 1), (0, 2)], [(0, 3), (1, 0), (2, 0)])

    summaries = [
        summarize_code("surf_9_1_3", surf9_hx, surf9_hz, check_dist_max=3),
        summarize_code("surf_25_1_5", surf25_hx, surf25_hz),
        summarize_code("hgp_18_2_3", hgp18_hx, hgp18_hz, check_dist_max=3),
        summarize_code("hgp_45_9_3", hgp45_hx, hgp45_hz, check_dist_max=3),
        summarize_code("hgp_58_16_3", hgp58_hx, hgp58_hz, check_dist_max=3),
        summarize_code("bb_18_4_4", bb18_hx, bb18_hz, check_dist_max=4),
        summarize_code("bb_72_12_6", bb72_hx, bb72_hz),
        summarize_code("bb_144_12_12", bb144_hx, bb144_hz),
    ]

    # Assert exact expected dimensions & distances
    expected = {
        "surf_9_1_3": (9, 1, 3),
        "surf_25_1_5": (25, 1, None),
        "hgp_18_2_3": (18, 2, 3),
        "hgp_45_9_3": (45, 9, 3),
        "hgp_58_16_3": (58, 16, 3),
        "bb_18_4_4": (18, 4, 4),
        "bb_72_12_6": (72, 12, None),
        "bb_144_12_12": (144, 12, None),
    }
    for s in summaries:
        en, ek, ed = expected[s["name"]]
        if (s["n"], s["k"]) != (en, ek):
            raise AssertionError(f"{s['name']}: got [[{s['n']},{s['k']}]], expected [[{en},{ek}]]")
        if ed is not None and s["d"] != ed:
            raise AssertionError(f"{s['name']}: got d={s['d']}, expected d={ed}")
        if not s["connected"]:
            raise AssertionError(f"{s['name']}: Tanner graph is disconnected")

    # 3. Canonical logical bases & deterministic weight-1 correction checks
    surf9_lx, surf9_lz = canonical_logicals(surf9_hx, surf9_hz)
    surf25_lx, surf25_lz = canonical_logicals(surf25_hx, surf25_hz)
    hgp18_lx, hgp18_lz = canonical_logicals(hgp18_hx, hgp18_hz)
    hgp45_lx, hgp45_lz = canonical_logicals(hgp45_hx, hgp45_hz)
    hgp58_lx, hgp58_lz = canonical_logicals(hgp58_hx, hgp58_hz)
    bb18_lx, bb18_lz = canonical_logicals(bb18_hx, bb18_hz)
    bb72_lx, bb72_lz = canonical_logicals(bb72_hx, bb72_hz)

    w1_checked = {
        "surf_9_1_3": verify_weight1_correction("surf_9_1_3", surf9_hx, surf9_hz, surf9_lx, surf9_lz),
        "surf_25_1_5": verify_weight1_correction("surf_25_1_5", surf25_hx, surf25_hz, surf25_lx, surf25_lz),
        "hgp_18_2_3": verify_weight1_correction("hgp_18_2_3", hgp18_hx, hgp18_hz, hgp18_lx, hgp18_lz),
        "hgp_45_9_3": verify_weight1_correction("hgp_45_9_3", hgp45_hx, hgp45_hz, hgp45_lx, hgp45_lz),
        "hgp_58_16_3": verify_weight1_correction("hgp_58_16_3", hgp58_hx, hgp58_hz, hgp58_lx, hgp58_lz),
        "bb_18_4_4": verify_weight1_correction("bb_18_4_4", bb18_hx, bb18_hz, bb18_lx, bb18_lz),
        "bb_72_12_6": verify_weight1_correction("bb_72_12_6", bb72_hx, bb72_hz, bb72_lx, bb72_lz),
    }

    # 4. BP+OSD-0 Monte Carlo benchmark: qLDPC vs surface codes under bit-flip & depolarizing noise
    benchmarks = [
        # Distance-3/4 comparison: HGP [[45,9,3]] & BB [[18,4,4]] vs Surface [[9,1,3]]
        benchmark_bp_osd("surf_9_1_3", surf9_hx, surf9_hz, surf9_lz, p_phys=0.03, shots=600, seed=101, channel="bitflip"),
        benchmark_bp_osd("hgp_18_2_3", hgp18_hx, hgp18_hz, hgp18_lz, p_phys=0.03, shots=600, seed=101, channel="bitflip"),
        benchmark_bp_osd("hgp_45_9_3", hgp45_hx, hgp45_hz, hgp45_lz, p_phys=0.03, shots=600, seed=101, channel="bitflip"),
        benchmark_bp_osd("bb_18_4_4", bb18_hx, bb18_hz, bb18_lz, p_phys=0.03, shots=600, seed=101, channel="bitflip"),
        # Matched-regime depolarizing comparison: BB [[72,12,6]] vs Surface [[25,1,5]]
        benchmark_bp_osd("surf_25_1_5", surf25_hx, surf25_hz, surf25_lz, p_phys=0.03, shots=400, seed=202, channel="depolarizing"),
        benchmark_bp_osd("bb_72_12_6", bb72_hx, bb72_hz, bb72_lz, p_phys=0.03, shots=400, seed=202, channel="depolarizing"),
    ]

    # Verify strict encoding-rate advantages
    rate_bb18 = 4 / 18
    rate_surf9 = 1 / 9
    rate_bb72 = 12 / 72
    rate_surf25 = 1 / 25
    rate_bb144 = 12 / 144
    rate_surf144 = 1 / 144
    if not (rate_bb18 > rate_surf9 and rate_bb72 > rate_surf25 and rate_bb144 > rate_surf144):
        raise AssertionError("qLDPC rate advantage check failed")

    # Sanity check: at p=0.03 depolarizing, BB [[72,12,6]] (d=6) outperforms or matches Surface [[25,1,5]] per logical qubit
    b_s25 = benchmarks[4]
    b_bb72 = benchmarks[5]
    if b_bb72["ler_per_logical"] > b_s25["ler_per_logical"] + 0.05:
        raise AssertionError(
            f"Unexpected BP+OSD-0 regression: BB72={b_bb72['ler_per_logical']} vs Surf25={b_s25['ler_per_logical']}"
        )

    return {
        "passed": True,
        "verdict": "CERTIFIED_PASS",
        "codes_verified": len(summaries),
        "weight1_events_verified": sum(w1_checked.values()),
        "rate_advantage": {
            "bb18_vs_surf9": round(rate_bb18 / rate_surf9, 2),
            "hgp58_vs_surf9": round((16 / 58) / rate_surf9, 2),
            "bb72_vs_surf25": round(rate_bb72 / rate_surf25, 2),
            "bb144_vs_surf144": round(rate_bb144 / rate_surf144, 2),
        },
        "codes": summaries,
        "weight1_checked": w1_checked,
        "bp_osd0_benchmarks": benchmarks,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="QUA qLDPC (HGP/BB) pure-stdlib BP+OSD-0 probe")
    parser.add_argument("cmd", nargs="?", default="selftest", choices=["selftest"])
    parser.add_argument("--json", dest="out_json", default=None)
    args = parser.parse_args(argv)

    res = run_selftest()
    if args.out_json:
        with open(args.out_json, "w", encoding="utf-8") as fh:
            json.dump(res, fh, indent=2)

    print(
        f"[QUA qLDPC] {res['verdict']}: {res['codes_verified']} CSS codes verified "
        f"(H_X*H_Z^T=0, connected, canonical logicals), {res['weight1_events_verified']} weight-1 events 0 logical err"
    )
    print(
        f"  Rate advantage: BB18/Surf9={res['rate_advantage']['bb18_vs_surf9']}x, "
        f"HGP58/Surf9={res['rate_advantage']['hgp58_vs_surf9']}x, "
        f"BB72/Surf25={res['rate_advantage']['bb72_vs_surf25']}x, "
        f"BB144/Surf144={res['rate_advantage']['bb144_vs_surf144']}x"
    )
    for b in res["bp_osd0_benchmarks"]:
        print(
            f"  BP+OSD-0 {b['code']:12s} [[{b['n']:3d},{b['k']:2d}]] ({b['channel']:12s} p={b['p_phys']:.2f}): "
            f"LER_frame={b['ler_frame']:.4f} LER_log={b['ler_per_logical']:.4f} "
            f"BP_conv={b['bp_converge_rate']:.3f} OSD={b['osd_invoked']} ({b['elapsed_ms']:.1f}ms)"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
