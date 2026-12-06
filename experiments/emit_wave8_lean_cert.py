#!/usr/bin/env python3
"""Emit Pure-Init Lean 4.36.0 certificate Qua/Wave8QuantumCert.lean for [[18, 4, 5]] breakthrough."""

from __future__ import annotations

import json
from pathlib import Path
from typing import List

QUA_ROOT = Path(__file__).resolve().parent.parent
IN_JSON = QUA_ROOT / "build" / "quantum_frontier_results.json"
OUT_LEAN = QUA_ROOT / "Qua" / "Wave8QuantumCert.lean"


def build_wt4_chunks() -> str:
    # r = 14 (0 <= i1 < i2 < i3 < i4 < 14), 1001 total wt=4 masks, split <= 220 per theorem
    specs = [
        ("qecc18_4_5_std_wt4_c0a", 0, 1, 1, 5),
        ("qecc18_4_5_std_wt4_c0b", 0, 1, 5, 14),
        ("qecc18_4_5_std_wt4_c1", 1, 2, 0, 14),
        ("qecc18_4_5_std_wt4_c23", 2, 4, 0, 14),
        ("qecc18_4_5_std_wt4_c46", 4, 7, 0, 14),
        ("qecc18_4_5_std_wt4_c711", 7, 11, 0, 14),
    ]
    lines: List[str] = []
    conj_names = ["qecc18_4_5_std_wt_le2", "qecc18_4_5_std_wt3_all"]
    for name, a, b, c, d in specs:
        conj_names.append(name)
        lines.append(
            f"private theorem {name} : checkWt4Range18 {a} {b} {c} {d} = true := by decide"
        )
    types = " ∧\n    ".join(
        [
            "checkWtLe2_18 = true",
            "checkWt3Range18 0 14 = true",
        ]
        + [f"checkWt4Range18 {a} {b} {c} {d} = true" for _, a, b, c, d in specs]
    )
    proofs = ", ".join(conj_names)
    lines.append(
        f"\ntheorem qecc18_4_5_std_all_wt_le4_ok :\n    {types} :=\n  ⟨{proofs}⟩\n"
    )
    return "\n".join(lines)


def main() -> int:
    qf = json.loads(IN_JSON.read_text(encoding="utf-8"))
    d18 = qf["wave8_metal_qecc"]["qecc_18_4_5"]
    assert d18["cpu_verified_bad"] == 0 and d18["cpu_rank"] == 14
    gens = d18["gens"]
    s_upper = d18["s_upper"]
    p_rows = d18["p"]
    q_rows = d18["q"]
    wt5_wit = d18["wt5_logical_witness"]

    # Derive s_rows[i] == gens[i][1] & 0x3FFF
    s_rows = [v & 0x3FFF for _, v in gens]
    s_cols = []
    for k in range(14):
        col_val = 0
        for i in range(14):
            if (s_rows[i] >> k) & 1:
                col_val |= (1 << i)
        s_cols.append(col_val)

    # k = 4 => 16 x 16 = 256 pairs of (xt, zt), packed idx = xt * 16 + zt
    base_zh = []
    for xt in range(16):
        for zt in range(16):
            val = 0
            for i in range(14):
                x_par = (xt & q_rows[i]).bit_count() & 1
                z_par = (zt & p_rows[i]).bit_count() & 1
                if x_par ^ z_par:
                    val |= (1 << i)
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

namespace Qua.Wave8QuantumCert

open Qua.QeccCliffordT
open Qua.Wave7QuantumCert

/-!
  QUA Pure-Init Lean 4.36.0 Certificate — Wave 8 Frontier (`[[18, 4, 5]]` Breakthrough)
  ======================================================================================
  (`zero Mathlib`, `zero sorry`, `zero axiom`, `zero native_decide`, `zero set_option`)

  Exact non-CSS `[[18, 4, 5]]` stabilizer code discovered by Apple M1 Metal GPU standard-form
  search (`qua_metal_qecc --hunt-18-4-5`, `1.2940s`), closing `qecc-18-4-stab` `[4, 5] -> 5`:
  - `14` pairwise commuting generators in standard form `[I_14 | P | S | Q]` over `F_2^{36}` (full rank `14`).
  - Zero non-stabilizer centralizer elements across ALL `1,471` `x_head` masks (`14,535` standard-form
    centralizer checks covering all `18`-qubit Paulis of weight `1..4`).
  - Explicit weight-5 non-stabilizer centralizer logical operator `__WT5_TUPLE__`.
-/

def qecc18_4_5_gens : List (Nat × Nat) := [
  __GEN_ITEMS__
]

private def stdP18 : List Nat := [__P_ITEMS__]
private def stdS18 : List Nat := [__S_ITEMS__]
private def stdQ18 : List Nat := [__Q_ITEMS__]
private def stdSCol18 : List Nat := [__SCOL_ITEMS__]
private def baseZhTable18 : List Nat := [__BASEZH_ITEMS__]

private def getAtNat18 (xs : List Nat) (i : Nat) : Nat :=
  match xs[i]? with | some v => v | none => 0

private def pop4c (x : Nat) : Nat :=
  match x with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3
  | 12 => 2 | 13 => 3 | 14 => 3 | _ => 4

private def targetBit18 (i xh xt zt : Nat) : Bool :=
  let s_i := getAtNat18 stdS18 i
  let p_i := getAtNat18 stdP18 i
  let q_i := getAtNat18 stdQ18 i
  (popcnt16 (s_i &&& xh) + pop4c (p_i &&& zt) + pop4c (q_i &&& xt)) % 2 == 1

theorem qecc18_4_5_gens_commute_and_std_pivots :
    pairwiseCommute20 qecc18_4_5_gens = true ∧
    (allFinN 14 fun i =>
      let g := match qecc18_4_5_gens[i.val]? with | some p => p | none => (0, 0)
      (g.1 % 16384 == 1 <<< i.val) &&
      (g.1 / 16384 == getAtNat18 stdP18 i.val) &&
      (g.2 % 16384 == getAtNat18 stdS18 i.val) &&
      (g.2 / 16384 == getAtNat18 stdQ18 i.val)) = true ∧
    (allFinN 14 fun i => allFinN 14 fun k =>
      ((getAtNat18 stdSCol18 k.val >>> i.val) &&& 1) == ((getAtNat18 stdS18 i.val >>> k.val) &&& 1)) = true := by
  decide

theorem qecc18_4_5_base_zh_table_exact :
    allFinN 16 fun xt => allFinN 16 fun zt => allFinN 14 fun i =>
      ((getAtNat18 baseZhTable18 (xt.val * 16 + zt.val) >>> i.val) &&& 1 == 1) ==
      targetBit18 i.val 0 xt.val zt.val := by
  decide

private def checkPair18 (wx xh sVal pVal qVal : Nat) : Bool :=
  allFinN 16 fun xt =>
    allFinN 16 fun zt =>
      let wtz := pop4c (xt.val ||| zt.val)
      if wx + wtz > 4 then true
      else if wx == 0 && wtz == 0 then true
      else if xt.val == pVal && zt.val == qVal then true
      else
        let zh := sVal ^^^ getAtNat18 baseZhTable18 (xt.val * 16 + zt.val)
        decide (popcnt16 (xh ||| zh) + wtz > 4)

private def checkMaskIndices18 (idxs : List Nat) : Bool :=
  let wx := idxs.length
  let xh := idxs.foldl (fun acc i => acc ||| (1 <<< i)) 0
  let sVal := idxs.foldl (fun acc i => acc ^^^ getAtNat18 stdSCol18 i) 0
  let pVal := idxs.foldl (fun acc i => acc ^^^ getAtNat18 stdP18 i) 0
  let qVal := idxs.foldl (fun acc i => acc ^^^ getAtNat18 stdQ18 i) 0
  checkPair18 wx xh sVal pVal qVal

private def checkWtLe2_18 : Bool :=
  checkMaskIndices18 [] &&
  (allFinN 14 fun i1 => checkMaskIndices18 [i1.val]) &&
  (allFinN 14 fun i1 =>
    allFinN (13 - i1.val) fun d2 =>
      checkMaskIndices18 [i1.val, i1.val + 1 + d2.val])

private def checkWt3Range18 (lo hi : Nat) : Bool :=
  allFinN (hi - lo) fun k1 =>
    let i1 := lo + k1.val
    allFinN (13 - i1) fun d2 =>
      let i2 := i1 + 1 + d2.val
      allFinN (13 - i2) fun d3 =>
        let i3 := i2 + 1 + d3.val
        checkMaskIndices18 [i1, i2, i3]

private def checkWt4Range18 (i1Lo i1Hi i2Lo i2Hi : Nat) : Bool :=
  allFinN (i1Hi - i1Lo) fun k1 =>
    let i1 := i1Lo + k1.val
    let a2 := if i2Lo > i1 + 1 then i2Lo else i1 + 1
    let b2 := if i2Hi > a2 then i2Hi - a2 else 0
    allFinN b2 fun k2 =>
      let i2 := a2 + k2.val
      allFinN (13 - i2) fun d3 =>
        let i3 := i2 + 1 + d3.val
        allFinN (13 - i3) fun d4 =>
          let i4 := i3 + 1 + d4.val
          checkMaskIndices18 [i1, i2, i3, i4]

private theorem qecc18_4_5_std_wt_le2 : checkWtLe2_18 = true := by decide
private theorem qecc18_4_5_std_wt3_all : checkWt3Range18 0 14 = true := by decide

__WT4_CHUNKS__

theorem qecc18_4_5_witness_wt5_logical :
    __WT5_0__ < 2 ^ 18 ∧ __WT5_1__ < 2 ^ 18 ∧
    commutesAll20 qecc18_4_5_gens __WT5_0__ __WT5_1__ = true ∧
    (__WT5_0__, __WT5_1__) != linCombPairs qecc18_4_5_gens (__WT5_0__ % 16384) ∧
    pauliWt20 __WT5_0__ __WT5_1__ = 5 := by
  decide

end Qua.Wave8QuantumCert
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
