import Qua.Wave7QuantumCert

namespace Qua.Wave11QuantumCert

open Qua.Wave7QuantumCert

/-- Wave 11 pure non-CSS `[[14, 2, 5]]` stabilizer code (`12` standard-form generators,
    all `794` `x_head` masks × `16` tail cosets verified of weight `<= 4`, logical `(1, 8484)`). -/
def qecc14_2_5_gens : List (Nat × Nat) := [
  (4097, 10984), (2, 2536), (4100, 6521), (12296, 7239), (8208, 11165), (12320, 11170),
  (64, 5986), (8320, 6447), (12544, 12702), (12800, 13337), (13312, 3765), (6144, 14310)
]

private def code14 : StdFormCode :=
  ⟨12, 4, 5, 4096, false, qecc14_2_5_gens,
   [1, 0, 1, 3, 2, 3, 0, 2, 3, 3, 3, 1],
   [2792, 2536, 2425, 3143, 2973, 2978, 1890, 2351, 414, 1049, 3765, 2022],
   [2, 0, 1, 1, 2, 2, 1, 1, 3, 3, 0, 3],
   [1692, 2536, 3480, 919, 1812, 3303, 2127, 3379, 2550, 3185, 3656, 1215],
   [0, 3885, 1976, 2197, 3020, 1249, 3188, 857, 2865, 1052, 3209, 932, 253, 4048, 1861, 2152]⟩

theorem qecc14_2_5_gens_commute_and_std_pivots : code14.pivotsAndSymOk = true := by decide
theorem qecc14_2_5_base_zh_table_exact : code14.baseZhOk = true := by decide
theorem qecc14_2_5_std_all_wt_le4_ok :
    code14.allWtLe4Ok [(0, 1, 1, 12), (1, 3, 2, 12), (3, 9, 4, 12)] = true := by decide
theorem qecc14_2_5_witness_wt5_logical : code14.wt5WitnessOk 14 1 8484 = true := by decide

end Qua.Wave11QuantumCert
