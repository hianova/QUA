#!/usr/bin/env python3
"""Emit Pure-Init Lean 4.36.0 certificate Qua/Wave7QuantumCert.lean from wave7_quantum_frontier.json."""

from __future__ import annotations

import json
from math import comb
from pathlib import Path
from typing import List

QUA_ROOT = Path(__file__).resolve().parent.parent
IN_JSON = QUA_ROOT / "build" / "quantum_frontier_results.json"
OUT_LEAN = QUA_ROOT / "Qua" / "Wave7QuantumCert.lean"


def kraw2_19(w: int, j: int, n: int = 19) -> int:
    return sum(((-1) ** s) * comb(j, s) * comb(n - j, w - s) for s in range(w + 1))


def format_farkas_cert(idx: int, c: dict) -> str:
    u_str = ", ".join(str(x) for x in c["u"])
    v_str = ", ".join(str(x) for x in c["v"])
    return (
        f"private def css19Cert{idx} : Int × Int × List Int × List Int :=\n"
        f"  ({c['aX']}, {c['aZ']},\n"
        f"   [{u_str}],\n"
        f"   [{v_str}])\n"
    )


def format_gate(g: list) -> str:
    op = str(g[0])
    if op == "H":
        return f".h {g[1]}"
    if op == "T":
        return f".t {g[1]}"
    if op == "Tdag":
        return f".tdag {g[1]}"
    if op == "CNOT":
        return f".cnot {g[1]} {g[2]}"
    raise ValueError(f"Unsupported gate: {g}")


def build_basis_lemmas() -> str:
    chunks = []
    for x in range(16):
        chunks.append(
            f"private theorem c3z_basis_{x} : checkC3zCol {x} = true := by decide"
        )
    return (
        "\n".join(chunks)
        + "\n\ntheorem c3z_1anc_exact_16_basis_states : ∀ x : Fin 16, checkC3zCol x.val = true := by\n"
        + "  intro ⟨xv, hxv⟩\n  match xv with\n  "
        + "\n  ".join(f"| {x} => exact c3z_basis_{x}" for x in range(16))
        + "\n  | _ + 16 => omega\n"
    )


def build_wt4_chunks() -> str:
    # Split (0 <= i1 < i2 < i3 < i4 < 16) into small chunks (~<= 250 masks each)
    # Chunk list: (name, list of (i1_lo, i1_hi, i2_lo, i2_hi))
    specs = [
        ("qecc19_3_5_std_wt4_c0a", 0, 1, 1, 5),
        ("qecc19_3_5_std_wt4_c0b", 0, 1, 5, 16),
        ("qecc19_3_5_std_wt4_c1", 1, 2, 0, 16),
        ("qecc19_3_5_std_wt4_c2", 2, 3, 0, 16),
        ("qecc19_3_5_std_wt4_c34", 3, 5, 0, 16),
        ("qecc19_3_5_std_wt4_c57", 5, 8, 0, 16),
        ("qecc19_3_5_std_wt4_c813", 8, 13, 0, 16),
    ]
    lines: List[str] = []
    conj_names = ["qecc19_3_5_std_wt_le2", "qecc19_3_5_std_wt3_lo", "qecc19_3_5_std_wt3_hi"]
    for name, a, b, c, d in specs:
        conj_names.append(name)
        lines.append(
            f"private theorem {name} : checkWt4Range {a} {b} {c} {d} = true := by decide"
        )
    types = " ∧\n    ".join(
        [
            "checkWtLe2 = true",
            "checkWt3Range 0 8 = true",
            "checkWt3Range 8 16 = true",
        ]
        + [f"checkWt4Range {a} {b} {c} {d} = true" for _, a, b, c, d in specs]
    )
    proofs = ", ".join(conj_names)
    lines.append(
        f"\ntheorem qecc19_3_5_std_all_wt_le4_ok :\n    {types} :=\n  ⟨{proofs}⟩\n"
    )
    return "\n".join(lines)


def main() -> int:
    raw = json.loads(IN_JSON.read_text(encoding="utf-8"))
    data = raw.get("wave7", raw)
    farkas_splits = data["css_19_3_6_macwilliams_farkas"]["splits"]
    gates = data["c3z_1anc_baseline"]["gates"]
    sa = data["qecc_19_3_sa"]
    d5_gens = sa["d5_gens"]
    wt5_wit = sa["d5_verify"]["logical_witness"]

    kraw_rows = []
    for w in range(1, 20):
        row = ", ".join(str(kraw2_19(w, j)) for j in range(1, 20))
        kraw_rows.append(f"  [{row}]")
    kraw_mat_str = ",\n".join(kraw_rows)

    farkas_defs = "\n".join(
        format_farkas_cert(rX, farkas_splits[f"rX={rX}_rZ={16-rX}"]) for rX in range(9)
    )
    gate_items = ",\n  ".join(format_gate(g) for g in gates)
    gen_items = ",\n  ".join(f"({u}, {v})" for u, v in d5_gens)
    p_rows = [u >> 16 for u, _ in d5_gens]
    s_rows = [v & 0xFFFF for _, v in d5_gens]
    q_rows = [v >> 16 for _, v in d5_gens]

    # Compute column masks of S_16 (`s_cols[k]` has bit `i` = S_16[i][k]) and baseZh[xt*8+zt]
    s_cols = []
    for k in range(16):
        col_val = 0
        for i in range(16):
            if (s_rows[i] >> k) & 1:
                col_val |= (1 << i)
        s_cols.append(col_val)

    base_zh = []
    for xt in range(8):
        for zt in range(8):
            val = 0
            for i in range(16):
                x_par = (xt & q_rows[i]).bit_count() & 1
                z_par = (zt & p_rows[i]).bit_count() & 1
                if x_par ^ z_par:
                    val |= (1 << i)
            base_zh.append(val)

    p_items = ", ".join(str(x) for x in p_rows)
    s_items = ", ".join(str(x) for x in s_rows)
    q_items = ", ".join(str(x) for x in q_rows)
    scol_items = ", ".join(str(x) for x in s_cols)
    basezh_items = ", ".join(str(x) for x in base_zh)

    basis_lemmas = build_basis_lemmas()
    wt4_chunks = build_wt4_chunks()

    template = '''import Qua.QeccCliffordT

namespace Qua.Wave7QuantumCert

open Qua.QeccCliffordT

/-!
  QUA Pure-Init Lean 4.36.0 Certificate — Wave 7 Frontier
  ========================================================
  (`zero Mathlib`, `zero sorry`, `zero axiom`, `zero native_decide`, `zero set_option`)

  1. `clifford-t-c3z-1anc` (`T = 15`):
     - Exact 5-qubit (`32`-dim) `Z[ζ_8]` state-vector simulator (`Gate5.h` unnormalized by `√2 = ζ_8 - ζ_8^3`).
     - Verified `countT5 c3z1AncCircuit = 15`, all 33 gates satisfy unitary validity (`gate5Valid`),
       and exact output `4 * (-1)^(x0&x1&x2&x3) |x, 0⟩` verified across all 16 inputs `|x, 0⟩`.
  2. `qecc-19-3-stab` (`[5, 6]`):
     - Universal integer Farkas-dual MacWilliams impossibility (`css19_macwilliams_farkas_unsat`)
       ruling out ALL binary CSS `[[19, 3, 6]]` codes (pure, asymmetric, or degenerate) for `0 ≤ r_X ≤ 8`
       (and symmetrically `9 ≤ r_X ≤ 16`).
     - Exact verified `[[19, 3, 5]]` non-CSS standard-form stabilizer witness: pairwise commutation,
       full `F_2`-rank `16`, exhaustive standard-form centralizer verification across ALL `2,517` `x_head`
       masks of weight `≤ 4` (`12,947` centralizer candidates of total weight `≤ 4`), plus explicit
       weight-5 logical operator `__WT5_TUPLE__`.
-/

/-! ## Section 1: Exact 5-Qubit `Z[ζ_8]` `C^3Z` (`T = 15`) Circuit Certification -/

inductive Gate5 where
  | h (q : Nat)
  | t (q : Nat)
  | tdag (q : Nat)
  | cnot (c t : Nat)
  deriving DecidableEq, Repr

def c3z1AncCircuit : List Gate5 := [
  __GATE_ITEMS__
]

def countT5 (gs : List Gate5) : Nat :=
  gs.foldl (fun acc g => match g with | .t _ | .tdag _ => acc + 1 | _ => acc) 0

def gate5Valid (g : Gate5) : Bool :=
  match g with
  | .h q | .t q | .tdag q => q < 5
  | .cnot c t => c < 5 && t < 5 && c != t

theorem c3z_1anc_t_count_and_gates_valid :
    countT5 c3z1AncCircuit = 15 ∧ c3z1AncCircuit.all gate5Valid = true := by
  decide

private def z8ArrGet (st : List Z8Int) (i : Nat) : Z8Int :=
  match st[i]? with | some v => v | none => z8Zero

private def applyGate5 (g : Gate5) (st : List Z8Int) : List Z8Int :=
  let n := 32
  let rec go (idx : Nat) (acc : List Z8Int) : List Z8Int :=
    match idx with
    | 0 => acc.reverse
    | k + 1 =>
      let r := n - 1 - k
      let val : Z8Int :=
        match g with
        | .t q =>
          let bit := 1 <<< (4 - q)
          if (r &&& bit) != 0 then z8Mul (z8ArrGet st r) z8W else z8ArrGet st r
        | .tdag q =>
          let bit := 1 <<< (4 - q)
          if (r &&& bit) != 0 then z8Mul (z8ArrGet st r) (z8Conj z8W) else z8ArrGet st r
        | .cnot c t =>
          let cbit := 1 <<< (4 - c)
          let tbit := 1 <<< (4 - t)
          if (r &&& cbit) != 0 then z8ArrGet st (r ^^^ tbit) else z8ArrGet st r
        | .h q =>
          let bit := 1 <<< (4 - q)
          let u0 := z8ArrGet st (r &&& (31 ^^^ bit))
          let u1 := z8ArrGet st (r ||| bit)
          if (r &&& bit) == 0 then z8Add u0 u1 else z8Sub u0 u1
      go k (val :: acc)
  go n []

private def evalCircuit5 (gs : List Gate5) (st : List Z8Int) : List Z8Int :=
  gs.foldl (fun s g => applyGate5 g s) st

private def basisState5 (idx : Nat) : List Z8Int :=
  List.ofFn (fun (i : Fin 32) => if i.val == idx then z8One else z8Zero)

private def checkC3zCol (x : Nat) : Bool :=
  let col := x * 2
  let st := evalCircuit5 c3z1AncCircuit (basisState5 col)
  let expVal : Z8Int := if x == 15 then ⟨-4, 0, 0, 0⟩ else ⟨4, 0, 0, 0⟩
  allFinN 32 fun r =>
    z8ArrGet st r.val == (if r.val == col then expVal else z8Zero)

__BASIS_LEMMAS__

/-! ## Section 2: Universal Binary CSS `[[19, 3, 6]]` MacWilliams Farkas Impossibility -/

private def binomNat (n k : Nat) : Nat :=
  if k > n then 0
  else (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1

def kraw2_19 (k x : Nat) : Int :=
  (List.range (k + 1)).foldl (fun acc j =>
    let term : Int := Int.ofNat (binomNat x j * binomNat (19 - x) (k - j))
    if j % 2 == 0 then acc + term else acc - term) 0

private def sumRangeInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => sumRangeInt m f + f m

private def sum1to19 (f : Nat → Int) : Int :=
  sumRangeInt 19 fun i => f (i + 1)

private theorem sum1to19_add (f g : Nat → Int) :
    sum1to19 (fun i => f i + g i) = sum1to19 f + sum1to19 g := by
  unfold sum1to19
  suffices h : ∀ m (a b : Nat → Int), sumRangeInt m (fun i => a i + b i) = sumRangeInt m a + sumRangeInt m b by
    exact h 19 _ _
  intro m a b
  induction m with
  | zero => simp [sumRangeInt]
  | succ k ih => simp only [sumRangeInt, ih]; omega

private theorem sum1to19_mul_left (c : Int) (f : Nat → Int) :
    sum1to19 (fun i => c * f i) = c * sum1to19 f := by
  unfold sum1to19
  suffices h : ∀ m (a : Nat → Int), sumRangeInt m (fun i => c * a i) = c * sumRangeInt m a by
    exact h 19 _
  intro m a
  induction m with
  | zero => simp [sumRangeInt]
  | succ k ih => simp only [sumRangeInt, ih, Int.mul_add]

private theorem sum1to19_swap (F : Nat → Nat → Int) :
    sum1to19 (fun w => sum1to19 (fun j => F w j)) =
    sum1to19 (fun j => sum1to19 (fun w => F w j)) := by
  unfold sum1to19
  suffices h : ∀ n m (G : Nat → Nat → Int),
      sumRangeInt n (fun w => sumRangeInt m (fun j => G w j)) =
      sumRangeInt m (fun j => sumRangeInt n (fun w => G w j)) by
    exact h 19 19 _
  intro n m G
  induction n with
  | zero =>
    simp only [sumRangeInt]
    clear G
    induction m with
    | zero => rfl
    | succ k ih => rw [sumRangeInt, ← ih]; omega
  | succ n ih =>
    simp only [sumRangeInt]
    rw [ih]
    clear ih
    induction m with
    | zero => rfl
    | succ k ihk => simp only [sumRangeInt]; rw [← ihk]; omega

private theorem sum1to19_nonpos {f g : Nat → Int}
    (hf : ∀ i, 1 ≤ i → i ≤ 19 → f i ≥ 0)
    (hg : ∀ i, 1 ≤ i → i ≤ 19 → g i ≤ 0) :
    sum1to19 (fun i => g i * f i) ≤ 0 := by
  unfold sum1to19
  suffices h : ∀ m, m ≤ 19 → sumRangeInt m (fun i => g (i + 1) * f (i + 1)) ≤ 0 by
    exact h 19 (Nat.le_refl 19)
  intro m hm
  induction m with
  | zero => simp [sumRangeInt]
  | succ k ih =>
    simp only [sumRangeInt]
    have ih' := ih (Nat.le_trans (Nat.le_succ k) hm)
    have hfk : f (k + 1) ≥ 0 := hf (k + 1) (by omega) hm
    have hgk : g (k + 1) ≤ 0 := hg (k + 1) (by omega) hm
    have hterm : g (k + 1) * f (k + 1) ≤ 0 := by
      have h0 : 0 ≤ (-g (k + 1)) * f (k + 1) := Int.mul_nonneg (by omega) hfk
      have hneg : (-g (k + 1)) * f (k + 1) = -(g (k + 1) * f (k + 1)) := Int.neg_mul _ _
      omega
    omega

private theorem sum1to19_ge_rhs {f coeff rhs : Nat → Int}
    (hf : ∀ w, 1 ≤ w → w ≤ 19 → f w ≥ rhs w)
    (heq : ∀ w, 1 ≤ w → w ≤ 5 → f w = rhs w)
    (hpos : ∀ w, 6 ≤ w → w ≤ 19 → coeff w ≥ 0) :
    sum1to19 (fun w => coeff w * f w) ≥ sum1to19 (fun w => coeff w * rhs w) := by
  unfold sum1to19
  suffices h : ∀ m, m ≤ 19 →
      sumRangeInt m (fun i => coeff (i + 1) * f (i + 1)) ≥
      sumRangeInt m (fun i => coeff (i + 1) * rhs (i + 1)) by
    exact h 19 (Nat.le_refl 19)
  intro m hm
  induction m with
  | zero => simp [sumRangeInt]
  | succ k ih =>
    simp only [sumRangeInt]
    have ih' := ih (Nat.le_trans (Nat.le_succ k) hm)
    have hterm : coeff (k + 1) * f (k + 1) ≥ coeff (k + 1) * rhs (k + 1) := by
      by_cases hle5 : k + 1 ≤ 5
      · rw [heq (k + 1) (by omega) hle5]; exact Int.le_refl _
      · have h6 : 6 ≤ k + 1 := by omega
        have hc := hpos (k + 1) h6 hm
        have hf' := hf (k + 1) (by omega) hm
        have hdiff : 0 ≤ coeff (k + 1) * (f (k + 1) - rhs (k + 1)) :=
          Int.mul_nonneg hc (by omega)
        have hd : coeff (k + 1) * (f (k + 1) - rhs (k + 1)) =
            coeff (k + 1) * f (k + 1) - coeff (k + 1) * rhs (k + 1) := Int.mul_sub _ _ _
        omega
    omega

private def kraw19Mat : List (List Int) := [
__KRAW_MAT_STR__
]

private def get19 (m : List Int) (i : Nat) : Int :=
  match m[i - 1]? with | some v => v | none => 0

private def getKraw19 (w j : Nat) : Int :=
  match kraw19Mat[w - 1]? with
  | some row => get19 row j
  | none => 0

private theorem getKraw19_eq :
    allFinN 19 (fun wi => allFinN 19 fun ji =>
      getKraw19 (wi.val + 1) (ji.val + 1) == kraw2_19 (wi.val + 1) (ji.val + 1)) = true := by
  decide

private theorem getKraw19_val {w j : Nat} (hw1 : 1 ≤ w) (hw2 : w ≤ 19) (hj1 : 1 ≤ j) (hj2 : j ≤ 19) :
    getKraw19 w j = kraw2_19 w j := by
  have h1 := allFinN_sound 19 _ getKraw19_eq ⟨w - 1, by omega⟩
  have h2 := allFinN_sound 19 _ h1 ⟨j - 1, by omega⟩
  have hw' : w - 1 + 1 = w := by omega
  have hj' : j - 1 + 1 = j := by omega
  simp only [hw', hj', beq_iff_eq] at h2
  exact h2

def checkCssFarkasDual19 (rX rZ : Nat) (aX aZ : Int) (u v : List Int) : Bool :=
  (u.length == 19) && (v.length == 19) &&
  (allFinN 14 fun k => (get19 u (k.val + 6) ≥ 0) && (get19 v (k.val + 6) ≥ 0)) &&
  (allFinN 19 fun ji =>
    let j := ji.val + 1
    let cX := aX + sum1to19 (fun w => get19 v w * getKraw19 w j) - Int.ofNat (2 ^ rZ) * get19 u j
    let cZ := aZ + sum1to19 (fun w => get19 u w * getKraw19 w j) - Int.ofNat (2 ^ rX) * get19 v j
    (cX ≤ 0) && (cZ ≤ 0)) &&
  (Int.ofNat (2 ^ rX - 1) * aX + Int.ofNat (2 ^ rZ - 1) * aZ -
    sum1to19 (fun w => (get19 u w + get19 v w) * Int.ofNat (binomNat 19 w)) > 0)

theorem css19_macwilliams_farkas_unsat (rX rZ : Nat) (aX aZ : Int) (u v : List Int)
    (hcert : checkCssFarkasDual19 rX rZ aX aZ u v = true)
    (CX CZ : Nat → Int)
    (hNonnegX : ∀ w, 1 ≤ w → w ≤ 19 → CX w ≥ 0)
    (hNonnegZ : ∀ w, 1 ≤ w → w ≤ 19 → CZ w ≥ 0)
    (hSumX : sum1to19 CX = Int.ofNat (2 ^ rX - 1))
    (hSumZ : sum1to19 CZ = Int.ofNat (2 ^ rZ - 1))
    (hMacX : ∀ w, 1 ≤ w → w ≤ 19 →
      sum1to19 (fun j => kraw2_19 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w ≥ -Int.ofNat (binomNat 19 w))
    (hMacXeq : ∀ w, 1 ≤ w → w ≤ 5 →
      sum1to19 (fun j => kraw2_19 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w = -Int.ofNat (binomNat 19 w))
    (hMacZ : ∀ w, 1 ≤ w → w ≤ 19 →
      sum1to19 (fun j => kraw2_19 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w ≥ -Int.ofNat (binomNat 19 w))
    (hMacZeq : ∀ w, 1 ≤ w → w ≤ 5 →
      sum1to19 (fun j => kraw2_19 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w = -Int.ofNat (binomNat 19 w)) :
    False := by
  unfold checkCssFarkasDual19 at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨_, _⟩, huv⟩, hc⟩, hrhs⟩
  have hupos : ∀ w, 6 ≤ w → w ≤ 19 → get19 u w ≥ 0 := by
    intro w hw1 hw2
    have hk := allFinN_sound 14 _ huv ⟨w - 6, by omega⟩
    have hw' : w - 6 + 6 = w := by omega
    simp only [hw', Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.1
  have hvpos : ∀ w, 6 ≤ w → w ≤ 19 → get19 v w ≥ 0 := by
    intro w hw1 hw2
    have hk := allFinN_sound 14 _ huv ⟨w - 6, by omega⟩
    have hw' : w - 6 + 6 = w := by omega
    simp only [hw', Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.2
  have hcX : ∀ j, 1 ≤ j → j ≤ 19 →
      aX + sum1to19 (fun w => get19 v w * kraw2_19 w j) - Int.ofNat (2 ^ rZ) * get19 u j ≤ 0 := by
    intro j hj1 hj2
    have hk := allFinN_sound 19 _ hc ⟨j - 1, by omega⟩
    have hj' : j - 1 + 1 = j := by omega
    simp only [hj', Bool.and_eq_true, decide_eq_true_eq] at hk
    have hkeq : sum1to19 (fun w => get19 v w * getKraw19 w j) =
        sum1to19 (fun w => get19 v w * kraw2_19 w j) := by
      unfold sum1to19
      suffices hs : ∀ m, m ≤ 19 → sumRangeInt m (fun i => get19 v (i + 1) * getKraw19 (i + 1) j) =
          sumRangeInt m (fun i => get19 v (i + 1) * kraw2_19 (i + 1) j) by exact hs 19 (Nat.le_refl 19)
      intro m hm
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRangeInt, ih (Nat.le_trans (Nat.le_succ k) hm),
          getKraw19_val (by omega) hm hj1 hj2]
    rw [← hkeq]; exact hk.1
  have hcZ : ∀ j, 1 ≤ j → j ≤ 19 →
      aZ + sum1to19 (fun w => get19 u w * kraw2_19 w j) - Int.ofNat (2 ^ rX) * get19 v j ≤ 0 := by
    intro j hj1 hj2
    have hk := allFinN_sound 19 _ hc ⟨j - 1, by omega⟩
    have hj' : j - 1 + 1 = j := by omega
    simp only [hj', Bool.and_eq_true, decide_eq_true_eq] at hk
    have hkeq : sum1to19 (fun w => get19 u w * getKraw19 w j) =
        sum1to19 (fun w => get19 u w * kraw2_19 w j) := by
      unfold sum1to19
      suffices hs : ∀ m, m ≤ 19 → sumRangeInt m (fun i => get19 u (i + 1) * getKraw19 (i + 1) j) =
          sumRangeInt m (fun i => get19 u (i + 1) * kraw2_19 (i + 1) j) by exact hs 19 (Nat.le_refl 19)
      intro m hm
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRangeInt, ih (Nat.le_trans (Nat.le_succ k) hm),
          getKraw19_val (by omega) hm hj1 hj2]
    rw [← hkeq]; exact hk.2
  have h1 := sum1to19_nonpos hNonnegX hcX
  have h2 := sum1to19_nonpos hNonnegZ hcZ
  have hlbX := sum1to19_ge_rhs hMacX hMacXeq hupos
  have hlbZ := sum1to19_ge_rhs hMacZ hMacZeq hvpos
  have hIdX : sum1to19 (fun j =>
      (aX + sum1to19 (fun w => get19 v w * kraw2_19 w j) - Int.ofNat (2 ^ rZ) * get19 u j) * CX j) =
      aX * sum1to19 CX +
      sum1to19 (fun w => get19 v w * sum1to19 (fun j => kraw2_19 w j * CX j)) -
      sum1to19 (fun w => get19 u w * (Int.ofNat (2 ^ rZ) * CX w)) := by
    have hsplit1 : sum1to19 (fun j =>
        (aX + sum1to19 (fun w => get19 v w * kraw2_19 w j) - Int.ofNat (2 ^ rZ) * get19 u j) * CX j) =
        sum1to19 (fun j => aX * CX j) +
        sum1to19 (fun j => sum1to19 (fun w => get19 v w * kraw2_19 w j) * CX j) +
        sum1to19 (fun j => -(Int.ofNat (2 ^ rZ) * get19 u j * CX j)) := by
      rw [← sum1to19_add, ← sum1to19_add]
      congr 1; funext j
      rw [Int.sub_mul, Int.add_mul]
      omega
    have hsub1 : sum1to19 (fun j => -(Int.ofNat (2 ^ rZ) * get19 u j * CX j)) =
        -sum1to19 (fun w => get19 u w * (Int.ofNat (2 ^ rZ) * CX w)) := by
      have hfn : (fun j => -(Int.ofNat (2 ^ rZ) * get19 u j * CX j)) =
          (fun w => (-1 : Int) * (get19 u w * (Int.ofNat (2 ^ rZ) * CX w))) := by
        funext j
        have hc : Int.ofNat (2 ^ rZ) * get19 u j = get19 u j * Int.ofNat (2 ^ rZ) := Int.mul_comm _ _
        have hn : (-1 : Int) * (get19 u j * (Int.ofNat (2 ^ rZ) * CX j)) =
            -(get19 u j * (Int.ofNat (2 ^ rZ) * CX j)) := by
          rw [Int.neg_mul, Int.one_mul]
        rw [hn, ← Int.mul_assoc, ← hc]
      rw [hfn, sum1to19_mul_left]; omega
    have hmid1 : sum1to19 (fun j => sum1to19 (fun w => get19 v w * kraw2_19 w j) * CX j) =
        sum1to19 (fun w => get19 v w * sum1to19 (fun j => kraw2_19 w j * CX j)) := by
      have hL : (fun j => sum1to19 (fun w => get19 v w * kraw2_19 w j) * CX j) =
          (fun j => sum1to19 (fun w => get19 v w * (kraw2_19 w j * CX j))) := by
        funext j
        rw [Int.mul_comm _ (CX j), ← sum1to19_mul_left (CX j)]
        congr 1; funext w
        rw [Int.mul_comm (CX j), Int.mul_assoc]
      rw [hL, sum1to19_swap]
      congr 1; funext w
      rw [← sum1to19_mul_left (get19 v w)]
    rw [hsplit1, sum1to19_mul_left, hmid1, hsub1]
    omega
  have hIdZ : sum1to19 (fun j =>
      (aZ + sum1to19 (fun w => get19 u w * kraw2_19 w j) - Int.ofNat (2 ^ rX) * get19 v j) * CZ j) =
      aZ * sum1to19 CZ +
      sum1to19 (fun w => get19 u w * sum1to19 (fun j => kraw2_19 w j * CZ j)) -
      sum1to19 (fun w => get19 v w * (Int.ofNat (2 ^ rX) * CZ w)) := by
    have hsplit2 : sum1to19 (fun j =>
        (aZ + sum1to19 (fun w => get19 u w * kraw2_19 w j) - Int.ofNat (2 ^ rX) * get19 v j) * CZ j) =
        sum1to19 (fun j => aZ * CZ j) +
        sum1to19 (fun j => sum1to19 (fun w => get19 u w * kraw2_19 w j) * CZ j) +
        sum1to19 (fun j => -(Int.ofNat (2 ^ rX) * get19 v j * CZ j)) := by
      rw [← sum1to19_add, ← sum1to19_add]
      congr 1; funext j
      rw [Int.sub_mul, Int.add_mul]
      omega
    have hsub2 : sum1to19 (fun j => -(Int.ofNat (2 ^ rX) * get19 v j * CZ j)) =
        -sum1to19 (fun w => get19 v w * (Int.ofNat (2 ^ rX) * CZ w)) := by
      have hfn : (fun j => -(Int.ofNat (2 ^ rX) * get19 v j * CZ j)) =
          (fun w => (-1 : Int) * (get19 v w * (Int.ofNat (2 ^ rX) * CZ w))) := by
        funext j
        have hc : Int.ofNat (2 ^ rX) * get19 v j = get19 v j * Int.ofNat (2 ^ rX) := Int.mul_comm _ _
        have hn : (-1 : Int) * (get19 v j * (Int.ofNat (2 ^ rX) * CZ j)) =
            -(get19 v j * (Int.ofNat (2 ^ rX) * CZ j)) := by
          rw [Int.neg_mul, Int.one_mul]
        rw [hn, ← Int.mul_assoc, ← hc]
      rw [hfn, sum1to19_mul_left]; omega
    have hmid2 : sum1to19 (fun j => sum1to19 (fun w => get19 u w * kraw2_19 w j) * CZ j) =
        sum1to19 (fun w => get19 u w * sum1to19 (fun j => kraw2_19 w j * CZ j)) := by
      have hL : (fun j => sum1to19 (fun w => get19 u w * kraw2_19 w j) * CZ j) =
          (fun j => sum1to19 (fun w => get19 u w * (kraw2_19 w j * CZ j))) := by
        funext j
        rw [Int.mul_comm _ (CZ j), ← sum1to19_mul_left (CZ j)]
        congr 1; funext w
        rw [Int.mul_comm (CZ j), Int.mul_assoc]
      rw [hL, sum1to19_swap]
      congr 1; funext w
      rw [← sum1to19_mul_left (get19 u w)]
    rw [hsplit2, sum1to19_mul_left, hmid2, hsub2]
    omega
  have hcomb : sum1to19 (fun w => get19 u w * (sum1to19 (fun j => kraw2_19 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w)) +
      sum1to19 (fun w => get19 v w * (sum1to19 (fun j => kraw2_19 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w)) ≥
      sum1to19 (fun w => get19 u w * -Int.ofNat (binomNat 19 w)) +
      sum1to19 (fun w => get19 v w * -Int.ofNat (binomNat 19 w)) := by
    omega
  have hrewU : sum1to19 (fun w => get19 u w * (sum1to19 (fun j => kraw2_19 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w)) =
      sum1to19 (fun w => get19 u w * sum1to19 (fun j => kraw2_19 w j * CZ j)) -
      sum1to19 (fun w => get19 u w * (Int.ofNat (2 ^ rZ) * CX w)) := by
    have hfn : (fun w => get19 u w * (sum1to19 (fun j => kraw2_19 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w)) =
        (fun w => get19 u w * sum1to19 (fun j => kraw2_19 w j * CZ j) + (-1 : Int) * (get19 u w * (Int.ofNat (2 ^ rZ) * CX w))) := by
      funext w
      rw [Int.mul_sub, Int.neg_mul, Int.one_mul]
      rfl
    rw [hfn, sum1to19_add, sum1to19_mul_left]; omega
  have hrewV : sum1to19 (fun w => get19 v w * (sum1to19 (fun j => kraw2_19 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w)) =
      sum1to19 (fun w => get19 v w * sum1to19 (fun j => kraw2_19 w j * CX j)) -
      sum1to19 (fun w => get19 v w * (Int.ofNat (2 ^ rX) * CZ w)) := by
    have hfn : (fun w => get19 v w * (sum1to19 (fun j => kraw2_19 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w)) =
        (fun w => get19 v w * sum1to19 (fun j => kraw2_19 w j * CX j) + (-1 : Int) * (get19 v w * (Int.ofNat (2 ^ rX) * CZ w))) := by
      funext w
      rw [Int.mul_sub, Int.neg_mul, Int.one_mul]
      rfl
    rw [hfn, sum1to19_add, sum1to19_mul_left]; omega
  have hnegB : sum1to19 (fun w => get19 u w * -Int.ofNat (binomNat 19 w)) +
      sum1to19 (fun w => get19 v w * -Int.ofNat (binomNat 19 w)) =
      -sum1to19 (fun w => (get19 u w + get19 v w) * Int.ofNat (binomNat 19 w)) := by
    have hfn : (fun w => (get19 u w + get19 v w) * Int.ofNat (binomNat 19 w)) =
        (fun w => (-1 : Int) * (get19 u w * -Int.ofNat (binomNat 19 w)) +
                  (-1 : Int) * (get19 v w * -Int.ofNat (binomNat 19 w))) := by
      funext w
      rw [Int.add_mul]
      have ha : (-1 : Int) * (get19 u w * -Int.ofNat (binomNat 19 w)) =
          get19 u w * Int.ofNat (binomNat 19 w) := by
        rw [Int.mul_neg, Int.neg_mul, Int.one_mul, Int.neg_neg]
      have hb : (-1 : Int) * (get19 v w * -Int.ofNat (binomNat 19 w)) =
          get19 v w * Int.ofNat (binomNat 19 w) := by
        rw [Int.mul_neg, Int.neg_mul, Int.one_mul, Int.neg_neg]
      rw [ha, hb]
    rw [hfn, sum1to19_add, sum1to19_mul_left, sum1to19_mul_left]
    omega
  rw [hrewU, hrewV, hnegB] at hcomb
  rw [hIdX, hSumX] at h1
  rw [hIdZ, hSumZ] at h2
  have hcX_comm : aX * Int.ofNat (2 ^ rX - 1) = Int.ofNat (2 ^ rX - 1) * aX := Int.mul_comm _ _
  have hcZ_comm : aZ * Int.ofNat (2 ^ rZ - 1) = Int.ofNat (2 ^ rZ - 1) * aZ := Int.mul_comm _ _
  omega

__FARKAS_DEFS__

private theorem css19_all_9_duals_valid :
    checkCssFarkasDual19 0 16 css19Cert0.1 css19Cert0.2.1 css19Cert0.2.2.1 css19Cert0.2.2.2 = true ∧
    checkCssFarkasDual19 1 15 css19Cert1.1 css19Cert1.2.1 css19Cert1.2.2.1 css19Cert1.2.2.2 = true ∧
    checkCssFarkasDual19 2 14 css19Cert2.1 css19Cert2.2.1 css19Cert2.2.2.1 css19Cert2.2.2.2 = true ∧
    checkCssFarkasDual19 3 13 css19Cert3.1 css19Cert3.2.1 css19Cert3.2.2.1 css19Cert3.2.2.2 = true ∧
    checkCssFarkasDual19 4 12 css19Cert4.1 css19Cert4.2.1 css19Cert4.2.2.1 css19Cert4.2.2.2 = true ∧
    checkCssFarkasDual19 5 11 css19Cert5.1 css19Cert5.2.1 css19Cert5.2.2.1 css19Cert5.2.2.2 = true ∧
    checkCssFarkasDual19 6 10 css19Cert6.1 css19Cert6.2.1 css19Cert6.2.2.1 css19Cert6.2.2.2 = true ∧
    checkCssFarkasDual19 7  9 css19Cert7.1 css19Cert7.2.1 css19Cert7.2.2.1 css19Cert7.2.2.2 = true ∧
    checkCssFarkasDual19 8  8 css19Cert8.1 css19Cert8.2.1 css19Cert8.2.2.1 css19Cert8.2.2.2 = true := by
  decide

theorem qecc_19_3_6_all_css_impossible (rX : Nat) (hrX : rX ≤ 8) (CX CZ : Nat → Int)
    (hNonnegX : ∀ w, 1 ≤ w → w ≤ 19 → CX w ≥ 0)
    (hNonnegZ : ∀ w, 1 ≤ w → w ≤ 19 → CZ w ≥ 0)
    (hSumX : sum1to19 CX = Int.ofNat (2 ^ rX - 1))
    (hSumZ : sum1to19 CZ = Int.ofNat (2 ^ (16 - rX) - 1))
    (hMacX : ∀ w, 1 ≤ w → w ≤ 19 →
      sum1to19 (fun j => kraw2_19 w j * CZ j) - Int.ofNat (2 ^ (16 - rX)) * CX w ≥ -Int.ofNat (binomNat 19 w))
    (hMacXeq : ∀ w, 1 ≤ w → w ≤ 5 →
      sum1to19 (fun j => kraw2_19 w j * CZ j) - Int.ofNat (2 ^ (16 - rX)) * CX w = -Int.ofNat (binomNat 19 w))
    (hMacZ : ∀ w, 1 ≤ w → w ≤ 19 →
      sum1to19 (fun j => kraw2_19 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w ≥ -Int.ofNat (binomNat 19 w))
    (hMacZeq : ∀ w, 1 ≤ w → w ≤ 5 →
      sum1to19 (fun j => kraw2_19 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w = -Int.ofNat (binomNat 19 w)) :
    False := by
  rcases css19_all_9_duals_valid with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  match rX with
  | 0 => exact css19_macwilliams_farkas_unsat 0 16 css19Cert0.1 css19Cert0.2.1 _ _ h0 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 1 => exact css19_macwilliams_farkas_unsat 1 15 css19Cert1.1 css19Cert1.2.1 _ _ h1 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 2 => exact css19_macwilliams_farkas_unsat 2 14 css19Cert2.1 css19Cert2.2.1 _ _ h2 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 3 => exact css19_macwilliams_farkas_unsat 3 13 css19Cert3.1 css19Cert3.2.1 _ _ h3 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 4 => exact css19_macwilliams_farkas_unsat 4 12 css19Cert4.1 css19Cert4.2.1 _ _ h4 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 5 => exact css19_macwilliams_farkas_unsat 5 11 css19Cert5.1 css19Cert5.2.1 _ _ h5 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 6 => exact css19_macwilliams_farkas_unsat 6 10 css19Cert6.1 css19Cert6.2.1 _ _ h6 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 7 => exact css19_macwilliams_farkas_unsat 7  9 css19Cert7.1 css19Cert7.2.1 _ _ h7 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 8 => exact css19_macwilliams_farkas_unsat 8  8 css19Cert8.1 css19Cert8.2.1 _ _ h8 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | _ + 9 => omega

/-! ## Section 3: Exact `[[19, 3, 5]]` Non-CSS Stabilizer Witness & Chunked Verification -/

private def pop4b (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4

def popcnt20 (x : Nat) : Nat :=
  popcnt16 (x % 65536) + pop4b (x / 65536)

def pauliWt20 (x z : Nat) : Nat :=
  popcnt20 (x ||| z)

def sympInner20 (x1 z1 x2 z2 : Nat) : Nat :=
  (popcnt20 ((x1 &&& z2) ^^^ (z1 &&& x2))) % 2

def commutesAll20 (gens : List (Nat × Nat)) (u v : Nat) : Bool :=
  gens.all fun g => sympInner20 g.1 g.2 u v == 0

def pairwiseCommute20 (gens : List (Nat × Nat)) : Bool :=
  gens.all fun g1 => gens.all fun g2 => sympInner20 g1.1 g1.2 g2.1 g2.2 == 0

def qecc19_3_5_gens : List (Nat × Nat) := [
  __GEN_ITEMS__
]

private def stdP19 : List Nat := [__P_ITEMS__]
private def stdS19 : List Nat := [__S_ITEMS__]
private def stdQ19 : List Nat := [__Q_ITEMS__]
private def stdSCol19 : List Nat := [__SCOL_ITEMS__]
private def baseZhTable19 : List Nat := [__BASEZH_ITEMS__]

private def getAtNat (xs : List Nat) (i : Nat) : Nat :=
  match xs[i]? with | some v => v | none => 0

private def targetBit19 (i xh xt zt : Nat) : Bool :=
  let s_i := getAtNat stdS19 i
  let p_i := getAtNat stdP19 i
  let q_i := getAtNat stdQ19 i
  (popcnt16 (s_i &&& xh) + pop4b (p_i &&& zt) + pop4b (q_i &&& xt)) % 2 == 1

theorem qecc19_3_5_gens_commute_and_std_pivots :
    pairwiseCommute20 qecc19_3_5_gens = true ∧
    (allFinN 16 fun i =>
      let g := match qecc19_3_5_gens[i.val]? with | some p => p | none => (0, 0)
      (g.1 % 65536 == 1 <<< i.val) &&
      (g.1 / 65536 == getAtNat stdP19 i.val) &&
      (g.2 % 65536 == getAtNat stdS19 i.val) &&
      (g.2 / 65536 == getAtNat stdQ19 i.val)) = true ∧
    (allFinN 16 fun i => allFinN 16 fun k =>
      ((getAtNat stdSCol19 k.val >>> i.val) &&& 1) == ((getAtNat stdS19 i.val >>> k.val) &&& 1)) = true ∧
    (allFinN 8 fun xt => allFinN 8 fun zt => allFinN 16 fun i =>
      ((getAtNat baseZhTable19 (xt.val * 8 + zt.val) >>> i.val) &&& 1 == 1) ==
      targetBit19 i.val 0 xt.val zt.val) = true := by
  decide

private def pop4bOrWt (xt zt : Nat) : Nat := pop4b (xt ||| zt)

private def checkPair19 (wx xh sVal pVal qVal : Nat) : Bool :=
  allFinN 8 fun xt =>
    allFinN 8 fun zt =>
      let wtz := pop4bOrWt xt.val zt.val
      if wx + wtz > 4 then true
      else if wx == 0 && wtz == 0 then true
      else if xt.val == pVal && zt.val == qVal then true
      else
        let zh := sVal ^^^ getAtNat baseZhTable19 (xt.val * 8 + zt.val)
        decide (popcnt16 (xh ||| zh) + wtz > 4)

private def checkMaskIndices (idxs : List Nat) : Bool :=
  let wx := idxs.length
  let xh := idxs.foldl (fun acc i => acc ||| (1 <<< i)) 0
  let sVal := idxs.foldl (fun acc i => acc ^^^ getAtNat stdSCol19 i) 0
  let pVal := idxs.foldl (fun acc i => acc ^^^ getAtNat stdP19 i) 0
  let qVal := idxs.foldl (fun acc i => acc ^^^ getAtNat stdQ19 i) 0
  checkPair19 wx xh sVal pVal qVal

private def checkWtLe2 : Bool :=
  checkMaskIndices [] &&
  (allFinN 16 fun i1 => checkMaskIndices [i1.val]) &&
  (allFinN 16 fun i1 =>
    allFinN (15 - i1.val) fun d2 =>
      checkMaskIndices [i1.val, i1.val + 1 + d2.val])

private def checkWt3Range (lo hi : Nat) : Bool :=
  allFinN (hi - lo) fun k1 =>
    let i1 := lo + k1.val
    allFinN (15 - i1) fun d2 =>
      let i2 := i1 + 1 + d2.val
      allFinN (15 - i2) fun d3 =>
        let i3 := i2 + 1 + d3.val
        checkMaskIndices [i1, i2, i3]

private def checkWt4Range (i1Lo i1Hi i2Lo i2Hi : Nat) : Bool :=
  allFinN (i1Hi - i1Lo) fun k1 =>
    let i1 := i1Lo + k1.val
    let a2 := if i2Lo > i1 + 1 then i2Lo else i1 + 1
    let b2 := if i2Hi > a2 then i2Hi - a2 else 0
    allFinN b2 fun k2 =>
      let i2 := a2 + k2.val
      allFinN (15 - i2) fun d3 =>
        let i3 := i2 + 1 + d3.val
        allFinN (15 - i3) fun d4 =>
          let i4 := i3 + 1 + d4.val
          checkMaskIndices [i1, i2, i3, i4]

private theorem qecc19_3_5_std_wt_le2 : checkWtLe2 = true := by decide
private theorem qecc19_3_5_std_wt3_lo : checkWt3Range 0 8 = true := by decide
private theorem qecc19_3_5_std_wt3_hi : checkWt3Range 8 16 = true := by decide

__WT4_CHUNKS__

theorem qecc19_3_5_witness_wt5_logical :
    __WT5_0__ < 2 ^ 19 ∧ __WT5_1__ < 2 ^ 19 ∧
    commutesAll20 qecc19_3_5_gens __WT5_0__ __WT5_1__ = true ∧
    (__WT5_0__, __WT5_1__) != linCombPairs qecc19_3_5_gens (__WT5_0__ % 65536) ∧
    pauliWt20 __WT5_0__ __WT5_1__ = 5 := by
  decide

end Qua.Wave7QuantumCert
'''
    content = (
        template.replace("__WT5_TUPLE__", str(tuple(wt5_wit)))
        .replace("__GATE_ITEMS__", gate_items)
        .replace("__BASIS_LEMMAS__", basis_lemmas)
        .replace("__KRAW_MAT_STR__", kraw_mat_str)
        .replace("__FARKAS_DEFS__", farkas_defs)
        .replace("__GEN_ITEMS__", gen_items)
        .replace("__P_ITEMS__", p_items)
        .replace("__S_ITEMS__", s_items)
        .replace("__Q_ITEMS__", q_items)
        .replace("__SCOL_ITEMS__", scol_items)
        .replace("__BASEZH_ITEMS__", basezh_items)
        .replace("__WT4_CHUNKS__", wt4_chunks)
        .replace("__WT5_0__", str(wt5_wit[0]))
        .replace("__WT5_1__", str(wt5_wit[1]))
    )
    OUT_LEAN.write_text(content, encoding="utf-8")
    print(f"Wrote {OUT_LEAN} ({len(content.splitlines())} lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
