import Qua.QeccCliffordT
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
  - Explicit weight-5 non-stabilizer centralizer logical operator `(7, 2083)`.
-/

def qecc18_4_5_gens : List (Nat × Nat) := [
  (98305, 87791),
  (98306, 46591),
  (245764, 42566),
  (32776, 156501),
  (81936, 190397),
  (65568, 87889),
  (65600, 106806),
  (229504, 32680),
  (213248, 231366),
  (180736, 24670),
  (115712, 126805),
  (34816, 223409),
  (184320, 126520),
  (139264, 101566)
]

private def stdP18 : List Nat := [6, 6, 15, 2, 5, 4, 4, 14, 13, 11, 7, 2, 11, 8]
private def stdS18 : List Nat := [5871, 13823, 9798, 9045, 10173, 5969, 8502, 16296, 1990, 8286, 12117, 10417, 11832, 3262]
private def stdQ18 : List Nat := [5, 2, 2, 9, 11, 5, 6, 1, 14, 1, 7, 13, 7, 6]
private def stdSCol18 : List Nat := [3131, 9031, 10079, 12947, 15994, 14547, 1839, 10643, 1530, 5565, 13751, 15488, 163, 7902]
private def baseZhTable18 : List Nat := [0, 5908, 7823, 2459, 1527, 4835, 7032, 3180, 13188, 9360, 11531, 14879, 13939, 8551, 10492, 16360, 7865, 2477, 54, 5922, 6990, 3162, 1473, 4821, 11581, 14889, 13234, 9382, 10442, 16350, 13893, 8529, 13654, 8770, 11225, 15565, 12449, 10165, 11822, 14650, 1746, 4550, 6237, 3913, 805, 5169, 7594, 2750, 11247, 15611, 13664, 8820, 11800, 14604, 12439, 10115, 6251, 3967, 1764, 4592, 7580, 2696, 787, 5127, 15713, 10869, 9198, 13562, 14486, 12162, 9753, 12557, 3813, 6641, 4202, 1918, 2834, 7174, 5533, 649, 9176, 13516, 15703, 10819, 9775, 12603, 14496, 12212, 4188, 1864, 3795, 6599, 5547, 703, 2852, 7216, 2103, 7971, 5816, 428, 3520, 6868, 4943, 1115, 15283, 11431, 9532, 12840, 15940, 10576, 8395, 14303, 5774, 410, 2049, 7957, 4985, 1133, 3574, 6882, 9482, 12830, 15237, 11409, 8445, 14313, 15986, 10598, 2328, 7692, 6039, 131, 3311, 7163, 4704, 1396, 15004, 11656, 9235, 13063, 16235, 10367, 8676, 14064, 6049, 181, 2350, 7738, 4694, 1346, 3289, 7117, 9253, 13105, 15018, 11710, 8658, 14022, 16221, 10313, 15438, 11098, 8897, 13781, 14777, 11949, 10038, 12322, 4042, 6366, 4421, 1617, 2621, 7465, 5298, 934, 8951, 13795, 15480, 11116, 9984, 12308, 14735, 11931, 4467, 1639, 4092, 6376, 5252, 912, 2571, 7455, 13433, 9069, 10998, 15842, 12686, 9882, 12033, 14357, 2045, 4329, 6514, 3686, 522, 5406, 7301, 2961, 10944, 15828, 13391, 9051, 12087, 14371, 12728, 9900, 6468, 3664, 1995, 4319, 7347, 2983, 572, 5416, 303, 5691, 8096, 2228, 1240, 5068, 6743, 3395, 12971, 9663, 11300, 15152, 14172, 8264, 10707, 16071, 8086, 2178, 281, 5645, 6753, 3445, 1262, 5114, 11282, 15110, 12957, 9609, 10725, 16113, 14186, 8318]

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

private theorem qecc18_4_5_std_wt4_c0a : checkWt4Range18 0 1 1 5 = true := by decide
private theorem qecc18_4_5_std_wt4_c0b : checkWt4Range18 0 1 5 14 = true := by decide
private theorem qecc18_4_5_std_wt4_c1 : checkWt4Range18 1 2 0 14 = true := by decide
private theorem qecc18_4_5_std_wt4_c23 : checkWt4Range18 2 4 0 14 = true := by decide
private theorem qecc18_4_5_std_wt4_c46 : checkWt4Range18 4 7 0 14 = true := by decide
private theorem qecc18_4_5_std_wt4_c711 : checkWt4Range18 7 11 0 14 = true := by decide

theorem qecc18_4_5_std_all_wt_le4_ok :
    checkWtLe2_18 = true ∧
    checkWt3Range18 0 14 = true ∧
    checkWt4Range18 0 1 1 5 = true ∧
    checkWt4Range18 0 1 5 14 = true ∧
    checkWt4Range18 1 2 0 14 = true ∧
    checkWt4Range18 2 4 0 14 = true ∧
    checkWt4Range18 4 7 0 14 = true ∧
    checkWt4Range18 7 11 0 14 = true :=
  ⟨qecc18_4_5_std_wt_le2, qecc18_4_5_std_wt3_all, qecc18_4_5_std_wt4_c0a, qecc18_4_5_std_wt4_c0b, qecc18_4_5_std_wt4_c1, qecc18_4_5_std_wt4_c23, qecc18_4_5_std_wt4_c46, qecc18_4_5_std_wt4_c711⟩


theorem qecc18_4_5_witness_wt5_logical :
    7 < 2 ^ 18 ∧ 2083 < 2 ^ 18 ∧
    commutesAll20 qecc18_4_5_gens 7 2083 = true ∧
    (7, 2083) != linCombPairs qecc18_4_5_gens (7 % 16384) ∧
    pauliWt20 7 2083 = 5 := by
  decide

end Qua.Wave8QuantumCert
