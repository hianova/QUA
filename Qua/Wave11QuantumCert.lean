import Qua.QeccCliffordT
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
  - Explicit weight-5 non-stabilizer centralizer logical operator `(1, 8484)`.
-/

def qecc14_2_5_gens : List (Nat × Nat) := [
  (4097, 10984),
  (2, 2536),
  (4100, 6521),
  (12296, 7239),
  (8208, 11165),
  (12320, 11170),
  (64, 5986),
  (8320, 6447),
  (12544, 12702),
  (12800, 13337),
  (13312, 3765),
  (6144, 14310)
]

private def stdP14 : List Nat := [1, 0, 1, 3, 2, 3, 0, 2, 3, 3, 3, 1]
private def stdS14 : List Nat := [2792, 2536, 2425, 3143, 2973, 2978, 1890, 2351, 414, 1049, 3765, 2022]
private def stdQ14 : List Nat := [2, 0, 1, 1, 2, 2, 1, 1, 3, 3, 0, 3]
private def stdSCol14 : List Nat := [1692, 2536, 3480, 919, 1812, 3303, 2127, 3379, 2550, 3185, 3656, 1215]
private def baseZhTable14 : List Nat := [0, 3885, 1976, 2197, 3020, 1249, 3188, 857, 2865, 1052, 3209, 932, 253, 4048, 1861, 2152]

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

private theorem qecc14_2_5_std_wt4_c0 : checkWt4Range14 0 1 1 12 = true := by decide
private theorem qecc14_2_5_std_wt4_c12 : checkWt4Range14 1 3 2 12 = true := by decide
private theorem qecc14_2_5_std_wt4_c38 : checkWt4Range14 3 9 4 12 = true := by decide

theorem qecc14_2_5_std_all_wt_le4_ok :
    checkWtLe2_14 = true ∧
    checkWt3Range14 0 12 = true ∧
    checkWt4Range14 0 1 1 12 = true ∧
    checkWt4Range14 1 3 2 12 = true ∧
    checkWt4Range14 3 9 4 12 = true :=
  ⟨qecc14_2_5_std_wt_le2, qecc14_2_5_std_wt3_all, qecc14_2_5_std_wt4_c0, qecc14_2_5_std_wt4_c12, qecc14_2_5_std_wt4_c38⟩


theorem qecc14_2_5_witness_wt5_logical :
    1 < 2 ^ 14 ∧ 8484 < 2 ^ 14 ∧
    commutesAll20 qecc14_2_5_gens 1 8484 = true ∧
    (1, 8484) != linCombPairs qecc14_2_5_gens (1 % 4096) ∧
    pauliWt20 1 8484 = 5 := by
  decide

end Qua.Wave11QuantumCert
