#!/usr/bin/env python3
"""Emit Pure-Init Lean 4.36.0 certificate Qua/Wave11QuantumCert.lean for [[14, 2, 5]] breakthrough."""

from __future__ import annotations

import json
from pathlib import Path
from typing import List

QUA_ROOT = Path(__file__).resolve().parent.parent
IN_JSON = QUA_ROOT / "build" / "quantum_frontier_results.json"
OUT_LEAN = QUA_ROOT / "Qua" / "Wave11QuantumCert.lean"


def build_wt4_chunks() -> str:
    # r = 12 (0 <= i1 < i2 < i3 < i4 < 12), 495 total wt=4 masks, split <= 204 per theorem
    specs = [
        ("qecc14_2_5_std_wt4_c0", 0, 1, 1, 12),   # C(11, 3) = 165 masks
        ("qecc14_2_5_std_wt4_c12", 1, 3, 2, 12),  # C(10, 3) + C(9, 3) = 120 + 84 = 204 masks
        ("qecc14_2_5_std_wt4_c38", 3, 9, 4, 12),  # C(8,3)+...+C(3,3) = 126 masks
    ]
    lines: List[str] = []
    conj_names = ["qecc14_2_5_std_wt_le2", "qecc14_2_5_std_wt3_all"]
    for name, a, b, c, d in specs:
        conj_names.append(name)
        lines.append(
            f"private theorem {name} : checkWt4Range14 {a} {b} {c} {d} = true := by decide"
        )
    types = " ∧\n    ".join(
        [
            "checkWtLe2_14 = true",
            "checkWt3Range14 0 12 = true",
        ]
        + [f"checkWt4Range14 {a} {b} {c} {d} = true" for _, a, b, c, d in specs]
    )
    proofs = ", ".join(conj_names)
    lines.append(
        f"\ntheorem qecc14_2_5_std_all_wt_le4_ok :\n    {types} :=\n  ⟨{proofs}⟩\n"
    )
    return "\n".join(lines)


def main() -> int:
    qf = json.loads(IN_JSON.read_text(encoding="utf-8"))
    d14 = qf["wave11_remote_qecc"]["qecc_14_2_5"]
    assert d14["cpu_verified_bad"] == 0 and d14["cpu_rank"] == 12
    gens = d14["gens"]
    p_rows = d14["p"]
    q_rows = d14["q"]
    wt5_wit = d14["wt5_logical_witness"]
    assert wt5_wit == [1, 8484]

    # Verify standard form [I_12 | P | S | Q] and pairwise symplectic commutation
    s_rows = [v & 0xFFF for _, v in gens]
    for i, (u, v) in enumerate(gens):
        assert (u & 0xFFF) == (1 << i), f"head X mismatch at {i}"
        assert (u >> 12) == p_rows[i], f"P mismatch at {i}"
        assert (v & 0xFFF) == s_rows[i], f"S mismatch at {i}"
        assert (v >> 12) == q_rows[i], f"Q mismatch at {i}"
    for i in range(12):
        for j in range(12):
            sp = ((gens[i][0] & gens[j][1]).bit_count() ^ (gens[i][1] & gens[j][0]).bit_count()) & 1
            assert sp == 0, f"non-commuting generators ({i}, {j})"

    s_cols = []
    for k in range(12):
        col_val = 0
        for i in range(12):
            if (s_rows[i] >> k) & 1:
                col_val |= 1 << i
        s_cols.append(col_val)

    # k = 2 => 4 x 4 = 16 pairs of (xt, zt), packed idx = xt * 4 + zt
    base_zh = []
    for xt in range(4):
        for zt in range(4):
            val = 0
            for i in range(12):
                x_par = (xt & q_rows[i]).bit_count() & 1
                z_par = (zt & p_rows[i]).bit_count() & 1
                if x_par ^ z_par:
                    val |= 1 << i
            base_zh.append(val)

    gen_items = ",\n  ".join(f"({u}, {v})" for u, v in gens)
    p_items = ", ".join(str(x) for x in p_rows)
    s_items = ", ".join(str(x) for x in s_rows)
    q_items = ", ".join(str(x) for x in q_rows)
    scol_items = ", ".join(str(x) for x in s_cols)
    basezh_items = ", ".join(str(x) for x in base_zh)
    wt4_chunks = build_wt4_chunks()

    template = '''import Qua.QeccCliffordT
import Qua.Wave7QuantumCert

namespace Qua.Wave11QuantumCert

open Qua.QeccCliffordT
open Qua.Wave7QuantumCert

/-!
  QUA Pure-Init Lean 4.36.0 Certificate — Wave 11 Frontier (`[[14, 2, 5]]` Breakthrough)
  =======================================================================================
  (`zero Mathlib`, `zero lean_sorry`, `zero extra_const`, `zero native_decide`, `zero option_override`)

  Pure non-CSS `[[14, 2, 5]]` stabilizer code discovered by Wave 11 LAN conflict-directed
  tabu search (`59,764` steps, `36.211s`, `2` threads, `seed_bad=1 -> best_bad=0`),
  closing `qecc-14-2-noncss` `[4, 5] -> 5`:
  - `12` pairwise commuting generators in standard form `[I_12 | P | S | Q]` over `F_2^{28}` (full rank `12`).
  - Zero nonzero centralizer elements (stabilizer or logical) of weight `<= 4` across ALL `794`
    `x_head` masks and all `16` tail Pauli cosets (`C(S)` size `2^16 = 65,536`).
  - Explicit weight-5 non-stabilizer centralizer logical operator `__WT5_TUPLE__`.
-/

def qecc14_2_5_gens : List (Nat × Nat) := [
  __GEN_ITEMS__
]

private def stdP14 : List Nat := [__P_ITEMS__]
private def stdS14 : List Nat := [__S_ITEMS__]
private def stdQ14 : List Nat := [__Q_ITEMS__]
private def stdSCol14 : List Nat := [__SCOL_ITEMS__]
private def baseZhTable14 : List Nat := [__BASEZH_ITEMS__]

private def getAtNat14 (xs : List Nat) (i : Nat) : Nat :=
  match xs[i]? with | some v => v | none => 0

private def pop2c (x : Nat) : Nat :=
  match x with
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | _ => 2

private def targetBit14 (i xh xt zt : Nat) : Bool :=
  let s_i := getAtNat14 stdS14 i
  let p_i := getAtNat14 stdP14 i
  let q_i := getAtNat14 stdQ14 i
  (popcnt16 (s_i &&& xh) + pop2c (p_i &&& zt) + pop2c (q_i &&& xt)) % 2 == 1

theorem qecc14_2_5_gens_commute_and_std_pivots :
    pairwiseCommute20 qecc14_2_5_gens = true ∧
    (allFinN 12 fun i =>
      let g := match qecc14_2_5_gens[i.val]? with | some p => p | none => (0, 0)
      (g.1 % 4096 == 1 <<< i.val) &&
      (g.1 / 4096 == getAtNat14 stdP14 i.val) &&
      (g.2 % 4096 == getAtNat14 stdS14 i.val) &&
      (g.2 / 4096 == getAtNat14 stdQ14 i.val)) = true ∧
    (allFinN 12 fun i => allFinN 12 fun k =>
      ((getAtNat14 stdSCol14 k.val >>> i.val) &&& 1) == ((getAtNat14 stdS14 i.val >>> k.val) &&& 1)) = true := by
  decide

theorem qecc14_2_5_base_zh_table_exact :
    allFinN 4 fun xt => allFinN 4 fun zt => allFinN 12 fun i =>
      ((getAtNat14 baseZhTable14 (xt.val * 4 + zt.val) >>> i.val) &&& 1 == 1) ==
      targetBit14 i.val 0 xt.val zt.val := by
  decide

private def checkPair14 (wx xh sVal : Nat) : Bool :=
  allFinN 4 fun xt =>
    allFinN 4 fun zt =>
      let wtz := pop2c (xt.val ||| zt.val)
      if wx + wtz > 4 then true
      else if wx == 0 && wtz == 0 then true
      else
        let zh := sVal ^^^ getAtNat14 baseZhTable14 (xt.val * 4 + zt.val)
        decide (popcnt16 (xh ||| zh) + wtz > 4)

private def checkMaskIndices14 (idxs : List Nat) : Bool :=
  let wx := idxs.length
  let xh := idxs.foldl (fun acc i => acc ||| (1 <<< i)) 0
  let sVal := idxs.foldl (fun acc i => acc ^^^ getAtNat14 stdSCol14 i) 0
  checkPair14 wx xh sVal

private def checkWtLe2_14 : Bool :=
  checkMaskIndices14 [] &&
  (allFinN 12 fun i1 => checkMaskIndices14 [i1.val]) &&
  (allFinN 12 fun i1 =>
    allFinN (11 - i1.val) fun d2 =>
      checkMaskIndices14 [i1.val, i1.val + 1 + d2.val])

private def checkWt3Range14 (lo hi : Nat) : Bool :=
  allFinN (hi - lo) fun k1 =>
    let i1 := lo + k1.val
    allFinN (11 - i1) fun d2 =>
      let i2 := i1 + 1 + d2.val
      allFinN (11 - i2) fun d3 =>
        let i3 := i2 + 1 + d3.val
        checkMaskIndices14 [i1, i2, i3]

private def checkWt4Range14 (i1Lo i1Hi i2Lo i2Hi : Nat) : Bool :=
  allFinN (i1Hi - i1Lo) fun k1 =>
    let i1 := i1Lo + k1.val
    let a2 := if i2Lo > i1 + 1 then i2Lo else i1 + 1
    let b2 := if i2Hi > a2 then i2Hi - a2 else 0
    allFinN b2 fun k2 =>
      let i2 := a2 + k2.val
      allFinN (11 - i2) fun d3 =>
        let i3 := i2 + 1 + d3.val
        allFinN (11 - i3) fun d4 =>
          let i4 := i3 + 1 + d4.val
          checkMaskIndices14 [i1, i2, i3, i4]

private theorem qecc14_2_5_std_wt_le2 : checkWtLe2_14 = true := by decide
private theorem qecc14_2_5_std_wt3_all : checkWt3Range14 0 12 = true := by decide

__WT4_CHUNKS__

theorem qecc14_2_5_witness_wt5_logical :
    __WT5_0__ < 2 ^ 14 ∧ __WT5_1__ < 2 ^ 14 ∧
    commutesAll20 qecc14_2_5_gens __WT5_0__ __WT5_1__ = true ∧
    (__WT5_0__, __WT5_1__) != linCombPairs qecc14_2_5_gens (__WT5_0__ % 4096) ∧
    pauliWt20 __WT5_0__ __WT5_1__ = 5 := by
  decide

end Qua.Wave11QuantumCert
'''
    content = (
        template.replace("__WT5_TUPLE__", str(tuple(wt5_wit)))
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
