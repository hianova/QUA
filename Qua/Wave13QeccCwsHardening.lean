import Qua.QeccCliffordT

namespace Qua.Wave13QeccCwsHardening

open Qua.QeccCliffordT

/-!
  QUA Pure-Init Lean 4.36.0 Certificate — Wave 13 QECC & CWS Hardening
  (Pure-Init only; zero Mathlib, zero compiler escape hatches)
  =======================================================================================
  1. Shor-Laflamme + Rains Shadow LP Bounds (`cws-10-24-d3`, `cws-11-k-d3`, `cws-12-k-d4`):
     - `SLShadowValid` and exact integer Farkas dual certificates:
       * `cws10_d3_shadow_lp_le_24`: `((10, K, 3))` -> `K ≤ 24`
       * `cws11_d3_lp_le_53`:        `((11, K, 3))` -> `K ≤ 53`
       * `cws12_d4_shadow_lp_le_20`: `((12, K, 4))` -> `K ≤ 20`
  2. Explicit Lean-Certified `[[11, 5, 3]]` (`K = 32`) Stabilizer Code (`qecc_11_5_3_exact_k32`):
     - 6 pairwise commuting generators on 11 qubits, full `F_2` rank 6 (`2^(11-6) = 32`),
       exhaustive weight-1 (33 Paulis) and weight-2 (495 Paulis) centralizer check,
       and explicit weight-3 logical operator `(6, 3)`.
  3. Hardened `[[13, 5, 4]]` Structural Impossibility (`qecc-13-5-noncss`):
     - `qecc_13_5_4_z13_cyclic_impossible`:
       * Over `GF(2)`: `x^13 + 1 = (x + 1) * Phi_13(x)` with `Phi_13` irreducible of degree 12
         (no divisor of degree `1..6`), ruling out ANY `Z_13`-cyclic binary/additive code of rank 8 (`|S| = 256`).
       * Over `GF(4)`: `Phi_13` has no divisor of degree `1..5` (only degree-6 factors),
         so every divisor `g | x^13 + 1` has `deg g ∈ {0, 1, 6, 7, 12, 13}` (never 9),
         ruling out ANY `GF(4)`-linear `Z_13`-cyclic `[[13, 5, d]]` stabilizer code.
     - `qecc_13_5_4_all_css_impossible`:
       * Closes ALL 9 CSS splits `(r_X, 8 - r_X)` (`0 ≤ r_X ≤ 8`) for `[[13, 5, 4]]`
         via exact integer MacWilliams Farkas dual certificates (`css13_macwilliams_farkas_unsat`).
     - `binary_13_9_4_pg32_cap_impossible`:
       * Direct `PG(3, 2)` cap-bound proof that any 13 distinct nonzero columns in `F_2^4 \ {0}`
         contain 3 linearly dependent columns (`c_i ^^^ c_j ^^^ c_k = 0`), ruling out `[13, 9, 4]`.
-/

/-! ## Section 1: Shor-Laflamme + Rains Shadow LP Bounds (`cws-10-24-d3`, `cws-11-k-d3`, `cws-12-k-d4`) -/

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def powInt : Int → Nat → Int
  | _, 0 => 1
  | x, n + 1 => x * powInt x n

def sumBelow : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumBelow m f + f m

theorem sumBelow_nonneg (m : Nat) (f : Nat → Int) (hf : ∀ i, i < m → 0 ≤ f i) : 0 ≤ sumBelow m f := by
  induction m with
  | zero => simp [sumBelow]
  | succ m' ih =>
    unfold sumBelow
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 := hf m' (Nat.lt_succ_self m')
    omega

def kraw4 (w i n : Nat) : Int :=
  sumBelow (w + 1) fun j =>
    if j ≤ i ∧ w - j ≤ n - i then
      powInt (-1) j * powInt 3 (w - j) * Int.ofNat (chooseNat i j * chooseNat (n - i) (w - j))
    else 0

structure SLShadowValid (n d : Nat) (K : Int) (numA : Nat → Int) (D : Int) : Prop where
  hD : 0 < D
  hK : 0 < K
  hA0 : numA 0 = D
  hAnonneg : ∀ i, i ≤ n → 0 ≤ numA i
  hSum : K * sumBelow (n + 1) numA = powInt 2 n * D
  hBwEq : ∀ w, w < d → K * sumBelow (n + 1) (fun i => numA i * kraw4 w i n) = powInt 2 n * numA w
  hSwNonneg : ∀ w, w ≤ n → 0 ≤ sumBelow (n + 1) (fun i => powInt (-1) i * numA i * kraw4 w i n)

private theorem powInt_nonneg {x : Int} (hx : 0 ≤ x) (n : Nat) : 0 ≤ powInt x n := by
  induction n with
  | zero => change (0 : Int) ≤ 1; omega
  | succ m ih => exact Int.mul_nonneg hx ih

private theorem mul_nonneg_of_prod_nonneg {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  by_cases hb : 0 ≤ b
  · exact hb
  · have hlt : b ≤ -1 := by omega
    have hmul : a * b ≤ a * (-1) := Int.mul_le_mul_of_nonneg_left hlt (by omega)
    omega

private theorem sumBelow_lin_le_zero (m : Nat) (c numA : Nat → Int)
    (hc : ∀ i, i < m → c i ≤ 0) (ha : ∀ i, i < m → 0 ≤ numA i) :
    sumBelow m (fun i => c i * numA i) ≤ 0 := by
  induction m with
  | zero => simp [sumBelow]
  | succ m' ih =>
    unfold sumBelow
    have h1 := ih (fun i hi => hc i (by omega)) (fun i hi => ha i (by omega))
    have hc' := hc m' (Nat.lt_succ_self m')
    have ha' := ha m' (Nat.lt_succ_self m')
    have hm : c m' * numA m' ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hc' ha'
    dsimp only; omega

private theorem sumBelow_split_head (m : Nat) (f : Nat → Int) :
    sumBelow (m + 1) f = f 0 + sumBelow m (fun i => f (i + 1)) := by
  induction m with
  | zero => simp [sumBelow]
  | succ m' ih => unfold sumBelow; rw [ih]; dsimp only; omega

private theorem sumBelow_congr (f g : Nat → Int) (m : Nat) (hfg : ∀ i, i < m → f i = g i) :
    sumBelow m f = sumBelow m g := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    unfold sumBelow
    rw [ih (fun i hi => hfg i (by omega)), hfg m' (Nat.lt_succ_self m')]

private theorem sl_bw_bound {n d : Nat} {K D P2 K0 : Int} {numA : Nat → Int}
    (h : SLShadowValid n d K numA D) (w : Nat) (hw : w < d) (hwn : w ≤ n)
    (hKge : K0 ≤ K) (hP2 : powInt 2 n = P2) :
    0 ≤ P2 * numA w - K0 * sumBelow (n + 1) (fun i => numA i * kraw4 w i n) := by
  have hnn : 0 ≤ sumBelow (n + 1) (fun i => numA i * kraw4 w i n) := by
    apply mul_nonneg_of_prod_nonneg h.hK
    rw [h.hBwEq w hw, hP2]
    have hP2nn : 0 ≤ P2 := by rw [← hP2]; exact powInt_nonneg (by omega) n
    exact Int.mul_nonneg hP2nn (h.hAnonneg w hwn)
  have h1 := Int.mul_le_mul_of_nonneg_right hKge hnn
  rw [h.hBwEq w hw, hP2] at h1
  omega

-- Exact integer Farkas dual for ((10, K >= 25, 3))
private def k4_10_1 (i : Nat) : Int := match i with | 0 => 30 | 1 => 26 | 2 => 22 | 3 => 18 | 4 => 14 | 5 => 10 | 6 => 6 | 7 => 2 | 8 => -2 | 9 => -6 | _ => -10
private theorem k4_10_1_eq : allBelow 11 (fun i => kraw4 1 i 10 == k4_10_1 i) = true := by decide
private def k4_10_2 (i : Nat) : Int := match i with | 0 => 405 | 1 => 297 | 2 => 205 | 3 => 129 | 4 => 69 | 5 => 25 | 6 => -3 | 7 => -15 | 8 => -11 | 9 => 9 | _ => 45
private theorem k4_10_2_eq : allBelow 11 (fun i => kraw4 2 i 10 == k4_10_2 i) = true := by decide
private def s4_10_1 (i : Nat) : Int := match i with | 0 => 30 | 1 => -26 | 2 => 22 | 3 => -18 | 4 => 14 | 5 => -10 | 6 => 6 | 7 => -2 | 8 => -2 | 9 => 6 | _ => -10
private theorem s4_10_1_eq : allBelow 11 (fun i => powInt (-1) i * kraw4 1 i 10 == s4_10_1 i) = true := by decide
private theorem pow2_10 : powInt 2 10 = 1024 := by decide
private def farkasC_10 (i : Nat) : Int := match i with | 0 => -384 | 1 => -8576 | 2 => -3776 | 3 => -4800 | 4 => -1600 | 5 => -1600 | 6 => 0 | 7 => 0 | 8 => 0 | 9 => 0 | _ => -1600
private theorem farkasC_10_0 : farkasC_10 0 = -384 := by decide
private theorem farkasC_10_nonpos : allBelow 10 (fun i => decide (farkasC_10 (i + 1) ≤ 0)) = true := by decide

theorem cws10_d3_shadow_lp_le_24 (K D : Int) (numA : Nat → Int) (h : SLShadowValid 10 3 K numA D) : K ≤ 24 := by
  by_cases hle : K ≤ 24
  · exact hle
  · have hKge : 25 ≤ K := by omega
    have hsum_nn : 0 ≤ sumBelow 11 numA := sumBelow_nonneg 11 numA (fun i hi => h.hAnonneg i (by omega))
    have hsum_le : 0 ≤ 1024 * D - 25 * sumBelow 11 numA := by
      have h1 := Int.mul_le_mul_of_nonneg_right hKge hsum_nn
      rw [h.hSum, pow2_10] at h1; omega
    have hB1_le := sl_bw_bound h 1 (by decide) (by decide) hKge pow2_10
    have hB2_le := sl_bw_bound h 2 (by decide) (by decide) hKge pow2_10
    have hS1_nn : 0 ≤ sumBelow 11 (fun i => powInt (-1) i * numA i * kraw4 1 i 10) := h.hSwNonneg 1 (by decide)
    have hB1e : sumBelow 11 (fun i => numA i * kraw4 1 i 10) = sumBelow 11 (fun i => k4_10_1 i * numA i) := by
      apply sumBelow_congr; intro i hi; rw [beq_iff_eq.mp (allBelow_sound 11 _ k4_10_1_eq i hi), Int.mul_comm]
    have hB2e : sumBelow 11 (fun i => numA i * kraw4 2 i 10) = sumBelow 11 (fun i => k4_10_2 i * numA i) := by
      apply sumBelow_congr; intro i hi; rw [beq_iff_eq.mp (allBelow_sound 11 _ k4_10_2_eq i hi), Int.mul_comm]
    have hS1e : sumBelow 11 (fun i => powInt (-1) i * numA i * kraw4 1 i 10) = sumBelow 11 (fun i => s4_10_1 i * numA i) := by
      apply sumBelow_congr; intro i hi
      rw [Int.mul_right_comm, beq_iff_eq.mp (allBelow_sound 11 _ s4_10_1_eq i hi)]
    rw [hB1e] at hB1_le; rw [hB2e] at hB2_le; rw [hS1e] at hS1_nn
    have hcomb_nn : 0 ≤ 9 * (1024 * D - 25 * sumBelow 11 numA) +
        1 * (1024 * numA 1 - 25 * sumBelow 11 (fun i => k4_10_1 i * numA i)) +
        1 * (1024 * numA 2 - 25 * sumBelow 11 (fun i => k4_10_2 i * numA i)) +
        50 * sumBelow 11 (fun i => s4_10_1 i * numA i) := by
      have hterm0 : 0 ≤ 9 * (1024 * D - 25 * sumBelow 11 numA) := Int.mul_nonneg (by decide) hsum_le
      have htermB1 : 0 ≤ 1 * (1024 * numA 1 - 25 * sumBelow 11 (fun i => k4_10_1 i * numA i)) := Int.mul_nonneg (by decide) hB1_le
      have htermB2 : 0 ≤ 1 * (1024 * numA 2 - 25 * sumBelow 11 (fun i => k4_10_2 i * numA i)) := Int.mul_nonneg (by decide) hB2_le
      have htermS1 : 0 ≤ 50 * sumBelow 11 (fun i => s4_10_1 i * numA i) := Int.mul_nonneg (by decide) hS1_nn
      omega
    have hcomb_eq : 9 * (1024 * D - 25 * sumBelow 11 numA) +
        1 * (1024 * numA 1 - 25 * sumBelow 11 (fun i => k4_10_1 i * numA i)) +
        1 * (1024 * numA 2 - 25 * sumBelow 11 (fun i => k4_10_2 i * numA i)) +
        50 * sumBelow 11 (fun i => s4_10_1 i * numA i) =
        sumBelow 11 (fun i => farkasC_10 i * numA i) := by
      rw [← h.hA0]
      simp only [sumBelow, farkasC_10, k4_10_1, k4_10_2, s4_10_1]; omega
    rw [hcomb_eq, sumBelow_split_head] at hcomb_nn
    have htail : sumBelow 10 (fun i => farkasC_10 (i + 1) * numA (i + 1)) ≤ 0 := by
      apply sumBelow_lin_le_zero 10 (fun i => farkasC_10 (i + 1)) (fun i => numA (i + 1))
      · intro i hi; exact of_decide_eq_true (allBelow_sound 10 _ farkasC_10_nonpos i hi)
      · intro i hi; exact h.hAnonneg (i + 1) (by omega)
    rw [farkasC_10_0, h.hA0] at hcomb_nn
    have hD := h.hD
    omega

-- Exact integer Farkas dual for ((11, K >= 54, 3))
private def k4_11_1 (i : Nat) : Int := match i with | 0 => 33 | 1 => 29 | 2 => 25 | 3 => 21 | 4 => 17 | 5 => 13 | 6 => 9 | 7 => 5 | 8 => 1 | 9 => -3 | 10 => -7 | _ => -11
private theorem k4_11_1_eq : allBelow 12 (fun i => kraw4 1 i 11 == k4_11_1 i) = true := by decide
private def k4_11_2 (i : Nat) : Int := match i with | 0 => 495 | 1 => 375 | 2 => 271 | 3 => 183 | 4 => 111 | 5 => 55 | 6 => 15 | 7 => -9 | 8 => -17 | 9 => -9 | 10 => 15 | _ => 55
private theorem k4_11_2_eq : allBelow 12 (fun i => kraw4 2 i 11 == k4_11_2 i) = true := by decide
private theorem pow2_11 : powInt 2 11 = 2048 := by decide
private def farkasC_11 (i : Nat) : Int := match i with | 0 => -384 | 1 => -20096 | 2 => -16096 | 3 => -12960 | 4 => -8640 | 5 => -5184 | 6 => -2592 | 7 => -864 | 8 => 0 | 9 => 0 | 10 => -864 | _ => -2592
private theorem farkasC_11_0 : farkasC_11 0 = -384 := by decide
private theorem farkasC_11_nonpos : allBelow 11 (fun i => decide (farkasC_11 (i + 1) ≤ 0)) = true := by decide

theorem cws11_d3_lp_le_53 (K D : Int) (numA : Nat → Int) (h : SLShadowValid 11 3 K numA D) : K ≤ 53 := by
  by_cases hle : K ≤ 53
  · exact hle
  · have hKge : 54 ≤ K := by omega
    have hsum_nn : 0 ≤ sumBelow 12 numA := sumBelow_nonneg 12 numA (fun i hi => h.hAnonneg i (by omega))
    have hsum_le : 0 ≤ 2048 * D - 54 * sumBelow 12 numA := by
      have h1 := Int.mul_le_mul_of_nonneg_right hKge hsum_nn
      rw [h.hSum, pow2_11] at h1; omega
    have hB1_le := sl_bw_bound h 1 (by decide) (by decide) hKge pow2_11
    have hB2_le := sl_bw_bound h 2 (by decide) (by decide) hKge pow2_11
    have hB1e : sumBelow 12 (fun i => numA i * kraw4 1 i 11) = sumBelow 12 (fun i => k4_11_1 i * numA i) := by
      apply sumBelow_congr; intro i hi; rw [beq_iff_eq.mp (allBelow_sound 12 _ k4_11_1_eq i hi), Int.mul_comm]
    have hB2e : sumBelow 12 (fun i => numA i * kraw4 2 i 11) = sumBelow 12 (fun i => k4_11_2 i * numA i) := by
      apply sumBelow_congr; intro i hi; rw [beq_iff_eq.mp (allBelow_sound 12 _ k4_11_2_eq i hi), Int.mul_comm]
    rw [hB1e] at hB1_le; rw [hB2e] at hB2_le
    have hcomb_nn : 0 ≤ 15 * (2048 * D - 54 * sumBelow 12 numA) +
        2 * (2048 * numA 1 - 54 * sumBelow 12 (fun i => k4_11_1 i * numA i)) +
        1 * (2048 * numA 2 - 54 * sumBelow 12 (fun i => k4_11_2 i * numA i)) := by
      have hterm0 : 0 ≤ 15 * (2048 * D - 54 * sumBelow 12 numA) := Int.mul_nonneg (by decide) hsum_le
      have htermB1 : 0 ≤ 2 * (2048 * numA 1 - 54 * sumBelow 12 (fun i => k4_11_1 i * numA i)) := Int.mul_nonneg (by decide) hB1_le
      have htermB2 : 0 ≤ 1 * (2048 * numA 2 - 54 * sumBelow 12 (fun i => k4_11_2 i * numA i)) := Int.mul_nonneg (by decide) hB2_le
      omega
    have hcomb_eq : 15 * (2048 * D - 54 * sumBelow 12 numA) +
        2 * (2048 * numA 1 - 54 * sumBelow 12 (fun i => k4_11_1 i * numA i)) +
        1 * (2048 * numA 2 - 54 * sumBelow 12 (fun i => k4_11_2 i * numA i)) =
        sumBelow 12 (fun i => farkasC_11 i * numA i) := by
      rw [← h.hA0]
      simp only [sumBelow, farkasC_11, k4_11_1, k4_11_2]; omega
    rw [hcomb_eq, sumBelow_split_head] at hcomb_nn
    have htail : sumBelow 11 (fun i => farkasC_11 (i + 1) * numA (i + 1)) ≤ 0 := by
      apply sumBelow_lin_le_zero 11 (fun i => farkasC_11 (i + 1)) (fun i => numA (i + 1))
      · intro i hi; exact of_decide_eq_true (allBelow_sound 11 _ farkasC_11_nonpos i hi)
      · intro i hi; exact h.hAnonneg (i + 1) (by omega)
    rw [farkasC_11_0, h.hA0] at hcomb_nn
    have hD := h.hD
    omega

-- Exact integer Farkas dual for ((12, K >= 21, 4))
private def k4_12_1 (i : Nat) : Int := match i with | 0 => 36 | 1 => 32 | 2 => 28 | 3 => 24 | 4 => 20 | 5 => 16 | 6 => 12 | 7 => 8 | 8 => 4 | 9 => 0 | 10 => -4 | 11 => -8 | _ => -12
private theorem k4_12_1_eq : allBelow 13 (fun i => kraw4 1 i 12 == k4_12_1 i) = true := by decide
private def k4_12_2 (i : Nat) : Int := match i with | 0 => 594 | 1 => 462 | 2 => 346 | 3 => 246 | 4 => 162 | 5 => 94 | 6 => 42 | 7 => 6 | 8 => -14 | 9 => -18 | 10 => -6 | 11 => 22 | _ => 66
private theorem k4_12_2_eq : allBelow 13 (fun i => kraw4 2 i 12 == k4_12_2 i) = true := by decide
private def k4_12_3 (i : Nat) : Int := match i with | 0 => 5940 | 1 => 3960 | 2 => 2460 | 3 => 1376 | 4 => 644 | 5 => 200 | 6 => -20 | 7 => -80 | 8 => -44 | 9 => 24 | 10 => 60 | 11 => 0 | _ => -220
private theorem k4_12_3_eq : allBelow 13 (fun i => kraw4 3 i 12 == k4_12_3 i) = true := by decide
private def s4_12_3 (i : Nat) : Int := match i with | 0 => 5940 | 1 => -3960 | 2 => 2460 | 3 => -1376 | 4 => 644 | 5 => -200 | 6 => -20 | 7 => 80 | 8 => -44 | 9 => -24 | 10 => 60 | 11 => 0 | _ => -220
private theorem s4_12_3_eq : allBelow 13 (fun i => powInt (-1) i * kraw4 3 i 12 == s4_12_3 i) = true := by decide
private theorem pow2_12 : powInt 2 12 = 4096 := by decide
private def farkasC_12 (i : Nat) : Int := match i with | 0 => -2048 | 1 => -243728 | 2 => -82944 | 3 => -120160 | 4 => -43008 | 5 => -31920 | 6 => -10752 | 7 => 0 | 8 => 0 | 9 => -336 | 10 => 0 | 11 => -672 | _ => 0
private theorem farkasC_12_0 : farkasC_12 0 = -2048 := by decide
private theorem farkasC_12_nonpos : allBelow 12 (fun i => decide (farkasC_12 (i + 1) ≤ 0)) = true := by decide

theorem cws12_d4_shadow_lp_le_20 (K D : Int) (numA : Nat → Int) (h : SLShadowValid 12 4 K numA D) : K ≤ 20 := by
  by_cases hle : K ≤ 20
  · exact hle
  · have hKge : 21 ≤ K := by omega
    have hsum_nn : 0 ≤ sumBelow 13 numA := sumBelow_nonneg 13 numA (fun i hi => h.hAnonneg i (by omega))
    have hsum_le : 0 ≤ 4096 * D - 21 * sumBelow 13 numA := by
      have h1 := Int.mul_le_mul_of_nonneg_right hKge hsum_nn
      rw [h.hSum, pow2_12] at h1; omega
    have hB1_le := sl_bw_bound h 1 (by decide) (by decide) hKge pow2_12
    have hB2_le := sl_bw_bound h 2 (by decide) (by decide) hKge pow2_12
    have hB3_le := sl_bw_bound h 3 (by decide) (by decide) hKge pow2_12
    have hS3_nn : 0 ≤ sumBelow 13 (fun i => powInt (-1) i * numA i * kraw4 3 i 12) := h.hSwNonneg 3 (by decide)
    have hB1e : sumBelow 13 (fun i => numA i * kraw4 1 i 12) = sumBelow 13 (fun i => k4_12_1 i * numA i) := by
      apply sumBelow_congr; intro i hi; rw [beq_iff_eq.mp (allBelow_sound 13 _ k4_12_1_eq i hi), Int.mul_comm]
    have hB2e : sumBelow 13 (fun i => numA i * kraw4 2 i 12) = sumBelow 13 (fun i => k4_12_2 i * numA i) := by
      apply sumBelow_congr; intro i hi; rw [beq_iff_eq.mp (allBelow_sound 13 _ k4_12_2_eq i hi), Int.mul_comm]
    have hB3e : sumBelow 13 (fun i => numA i * kraw4 3 i 12) = sumBelow 13 (fun i => k4_12_3 i * numA i) := by
      apply sumBelow_congr; intro i hi; rw [beq_iff_eq.mp (allBelow_sound 13 _ k4_12_3_eq i hi), Int.mul_comm]
    have hS3e : sumBelow 13 (fun i => powInt (-1) i * numA i * kraw4 3 i 12) = sumBelow 13 (fun i => s4_12_3 i * numA i) := by
      apply sumBelow_congr; intro i hi
      rw [Int.mul_right_comm, beq_iff_eq.mp (allBelow_sound 13 _ s4_12_3_eq i hi)]
    rw [hB1e] at hB1_le; rw [hB2e] at hB2_le; rw [hB3e] at hB3_le; rw [hS3e] at hS3_nn
    have hcomb_nn : 0 ≤ 52 * (4096 * D - 21 * sumBelow 13 numA) +
        19 * (4096 * numA 1 - 21 * sumBelow 13 (fun i => k4_12_1 i * numA i)) +
        6 * (4096 * numA 2 - 21 * sumBelow 13 (fun i => k4_12_2 i * numA i)) +
        2 * (4096 * numA 3 - 21 * sumBelow 13 (fun i => k4_12_3 i * numA i)) +
        21 * sumBelow 13 (fun i => s4_12_3 i * numA i) := by
      have hterm0 : 0 ≤ 52 * (4096 * D - 21 * sumBelow 13 numA) := Int.mul_nonneg (by decide) hsum_le
      have htermB1 : 0 ≤ 19 * (4096 * numA 1 - 21 * sumBelow 13 (fun i => k4_12_1 i * numA i)) := Int.mul_nonneg (by decide) hB1_le
      have htermB2 : 0 ≤ 6 * (4096 * numA 2 - 21 * sumBelow 13 (fun i => k4_12_2 i * numA i)) := Int.mul_nonneg (by decide) hB2_le
      have htermB3 : 0 ≤ 2 * (4096 * numA 3 - 21 * sumBelow 13 (fun i => k4_12_3 i * numA i)) := Int.mul_nonneg (by decide) hB3_le
      have htermS3 : 0 ≤ 21 * sumBelow 13 (fun i => s4_12_3 i * numA i) := Int.mul_nonneg (by decide) hS3_nn
      omega
    have hcomb_eq : 52 * (4096 * D - 21 * sumBelow 13 numA) +
        19 * (4096 * numA 1 - 21 * sumBelow 13 (fun i => k4_12_1 i * numA i)) +
        6 * (4096 * numA 2 - 21 * sumBelow 13 (fun i => k4_12_2 i * numA i)) +
        2 * (4096 * numA 3 - 21 * sumBelow 13 (fun i => k4_12_3 i * numA i)) +
        21 * sumBelow 13 (fun i => s4_12_3 i * numA i) =
        sumBelow 13 (fun i => farkasC_12 i * numA i) := by
      rw [← h.hA0]
      simp only [sumBelow, farkasC_12, k4_12_1, k4_12_2, k4_12_3, s4_12_3]; omega
    rw [hcomb_eq, sumBelow_split_head] at hcomb_nn
    have htail : sumBelow 12 (fun i => farkasC_12 (i + 1) * numA (i + 1)) ≤ 0 := by
      apply sumBelow_lin_le_zero 12 (fun i => farkasC_12 (i + 1)) (fun i => numA (i + 1))
      · intro i hi; exact of_decide_eq_true (allBelow_sound 12 _ farkasC_12_nonpos i hi)
      · intro i hi; exact h.hAnonneg (i + 1) (by omega)
    rw [farkasC_12_0, h.hA0] at hcomb_nn
    have hD := h.hD
    omega

/-! ## Section 2: Explicit Lean-Certified `[[11, 5, 3]]` (`K = 32`) Stabilizer Code (`cws-11-k-d3`) -/

def stab1153_gens : List (Nat × Nat) :=
  [(255, 0), (0, 255), (816, 192), (192, 1008), (1962, 524), (524, 1446)]

def stab1153_srref : List (Nat × Nat) :=
  [(1705, 1178), (1962, 524), (524, 1446), (816, 192), (192, 1008), (0, 255)]

def stab1153_spivs : List Nat := [0, 1, 2, 4, 6, 11]

theorem qecc_11_5_3_exact_k32 :
    pairwiseCommute stab1153_gens = true ∧
    f2Rank 22 (stab1153_gens.map (fun g => g.1 ||| (g.2 <<< 11))) = 6 ∧
    (2 ^ (11 - 6) = 32) ∧
    (∀ q op, q < 11 → op < 3 →
      commutesAll stab1153_gens (wt1u q op) (wt1v q op) = true →
      inStabRref 11 stab1153_srref stab1153_spivs (wt1u q op) (wt1v q op) = true) ∧
    (∀ q1 q2 op1 op2, q1 < 11 → q2 < q1 → op1 < 3 → op2 < 3 →
      commutesAll stab1153_gens (wt2u q1 q2 op1 op2) (wt2v q1 q2 op1 op2) = true →
      inStabRref 11 stab1153_srref stab1153_spivs (wt2u q1 q2 op1 op2) (wt2v q1 q2 op1 op2) = true) ∧
    (commutesAll stab1153_gens 6 3 = true ∧
     inStabRref 11 stab1153_srref stab1153_spivs 6 3 = false ∧
     pauliWt 6 3 = 3) := by
  have hwt := stabCheckWtLt3_sound 11 stab1153_gens stab1153_srref stab1153_spivs (by decide)
  exact ⟨by decide, by decide, by decide, hwt.1, hwt.2, by decide, by decide, by decide⟩

/-! ## Section 3: `[[13, 5, d]]` `Z_13`-Cyclic Impossibility over `GF(2)` and `GF(4)` (`qecc-13-5-noncss`) -/

inductive F4 where
  | f0 | f1 | fw | fw2
  deriving DecidableEq, Repr

def f4Add : F4 → F4 → F4
  | .f0, y => y | x, .f0 => x
  | .f1, .f1 => .f0 | .f1, .fw => .fw2 | .f1, .fw2 => .fw
  | .fw, .f1 => .fw2 | .fw, .fw => .f0 | .fw, .fw2 => .f1
  | .fw2, .f1 => .fw | .fw2, .fw => .f1 | .fw2, .fw2 => .f0

def f4Mul : F4 → F4 → F4
  | .f0, _ => .f0 | _, .f0 => .f0
  | .f1, y => y | x, .f1 => x
  | .fw, .fw => .fw2 | .fw, .fw2 => .f1
  | .fw2, .fw => .f1 | .fw2, .fw2 => .fw

def f4Inv : F4 → F4
  | .f0 => .f0 | .f1 => .f1 | .fw => .fw2 | .fw2 => .fw

private theorem f4Add_comm (x y : F4) : f4Add x y = f4Add y x := by cases x <;> cases y <;> rfl
private theorem f4Add_assoc (x y z : F4) : f4Add (f4Add x y) z = f4Add x (f4Add y z) := by cases x <;> cases y <;> cases z <;> rfl
private theorem f4Add_self (x : F4) : f4Add x x = .f0 := by cases x <;> rfl
private theorem f4Add_zero (x : F4) : f4Add .f0 x = x := by cases x <;> rfl
private theorem f4Add_zero_right (x : F4) : f4Add x .f0 = x := by cases x <;> rfl
private theorem f4Mul_comm (x y : F4) : f4Mul x y = f4Mul y x := by cases x <;> cases y <;> rfl
private theorem f4Mul_assoc (x y z : F4) : f4Mul (f4Mul x y) z = f4Mul x (f4Mul y z) := by cases x <;> cases y <;> cases z <;> rfl
private theorem f4Mul_add (x y z : F4) : f4Mul x (f4Add y z) = f4Add (f4Mul x y) (f4Mul x z) := by cases x <;> cases y <;> cases z <;> rfl
private theorem f4Add_mul (x y z : F4) : f4Mul (f4Add x y) z = f4Add (f4Mul x z) (f4Mul y z) := by cases x <;> cases y <;> cases z <;> rfl
private theorem f4Mul_zero (x : F4) : f4Mul .f0 x = .f0 := by cases x <;> rfl
private theorem f4Mul_zero_right (x : F4) : f4Mul x .f0 = .f0 := by cases x <;> rfl
private theorem f4Mul_one (x : F4) : f4Mul .f1 x = x := by cases x <;> rfl
private theorem f4Mul_one_right (x : F4) : f4Mul x .f1 = x := by cases x <;> rfl
private theorem f4Mul_eq_zero {x y : F4} (h : f4Mul x y = .f0) : x = .f0 ∨ y = .f0 := by cases x <;> cases y <;> simp_all [f4Mul]
private theorem f4Mul_inv {x : F4} (h : x ≠ .f0) : f4Mul x (f4Inv x) = .f1 := by cases x <;> simp_all [f4Mul, f4Inv]

abbrev Poly4 := List F4

def p4Coeff : Poly4 → Nat → F4
  | [], _ => .f0
  | a :: _, 0 => a
  | _ :: as, i + 1 => p4Coeff as i

def p4Norm : Poly4 → Poly4
  | [] => []
  | c :: cs =>
    match p4Norm cs with
    | [] => match c with | .f0 => [] | _ => [c]
    | d :: ds => c :: d :: ds

def p4AddRaw : Poly4 → Poly4 → Poly4
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => f4Add a b :: p4AddRaw as bs

def p4ScaleRaw (c : F4) (p : Poly4) : Poly4 := p.map (f4Mul c)

def p4MulRaw : Poly4 → Poly4 → Poly4
  | [], _ => []
  | a :: as, bs => p4AddRaw (p4ScaleRaw a bs) (.f0 :: p4MulRaw as bs)

def p4Add (a b : Poly4) : Poly4 := p4Norm (p4AddRaw a b)
def p4Mul (a b : Poly4) : Poly4 := p4Norm (p4MulRaw a b)
def p4Scale (c : F4) (p : Poly4) : Poly4 := p4Norm (p4ScaleRaw c p)

def p4Deg (p : Poly4) : Nat := (p4Norm p).length - 1

def isGF2Poly (p : Poly4) : Bool := p.all (fun c => c == .f0 || c == .f1)

def phi13Poly : Poly4 := List.replicate 13 .f1
def xPoly : Poly4 := [.f0, .f1]
def xPlus1Poly : Poly4 := [.f1, .f1]
def x13Plus1Poly : Poly4 := .f1 :: List.replicate 12 .f0 ++ [.f1]

private theorem p4Coeff_norm (p : Poly4) (i : Nat) : p4Coeff (p4Norm p) i = p4Coeff p i := by
  induction p generalizing i with
  | nil => rfl
  | cons c cs ih =>
    simp only [p4Norm]
    cases hcs : p4Norm cs with
    | nil =>
      cases c <;> cases i with
      | zero => rfl
      | succ j => have := ih j; rw [hcs] at this; exact this
    | cons d ds =>
      cases i with
      | zero => rfl
      | succ j => have := ih j; rw [hcs] at this; exact this

private theorem p4Norm_eq_of_coeff : ∀ (a b : Poly4), (∀ i, p4Coeff a i = p4Coeff b i) → p4Norm a = p4Norm b
  | [], [], _ => rfl
  | [], b :: bs, h => by
    have h0 : .f0 = b := h 0
    have hbs := p4Norm_eq_of_coeff [] bs (fun j => h (j + 1))
    subst h0; simp only [p4Norm] at hbs ⊢; rw [← hbs]
  | a :: as, [], h => by
    have h0 : a = .f0 := h 0
    have has := p4Norm_eq_of_coeff as [] (fun j => h (j + 1))
    subst h0; simp only [p4Norm] at has ⊢; rw [has]
  | a :: as, b :: bs, h => by
    have h0 : a = b := h 0
    have hab := p4Norm_eq_of_coeff as bs (fun j => h (j + 1))
    subst h0; simp only [p4Norm]; rw [hab]

private theorem p4Norm_idem (p : Poly4) : p4Norm (p4Norm p) = p4Norm p :=
  p4Norm_eq_of_coeff (p4Norm p) p (p4Coeff_norm p)

private theorem p4Norm_last_ne_zero : ∀ {p : Poly4}, p4Norm p = p → p ≠ [] → p4Coeff p (p.length - 1) ≠ .f0
  | [], _, hne => absurd rfl hne
  | [c], hp, _ => by
    cases c with
    | f0 => simp [p4Norm] at hp
    | f1 | fw | fw2 => simp [p4Coeff]
  | c :: d :: ds, hp, _ => by
    have htail : p4Norm (d :: ds) = d :: ds := by
      have hp' := hp
      conv at hp' => lhs; unfold p4Norm
      cases h' : p4Norm (d :: ds) with
      | nil => rw [h'] at hp'; cases c <;> simp at hp'
      | cons e es => rw [h'] at hp'; cases hp'; rfl
    have ih := p4Norm_last_ne_zero htail (List.cons_ne_nil d ds)
    have h1 : (c :: d :: ds).length - 1 = (d :: ds).length := rfl
    have h2 : (d :: ds).length - 1 + 1 = (d :: ds).length := Nat.sub_add_cancel (by simp)
    rw [h1, ← h2]
    exact ih

private theorem p4Coeff_ge_len (p : Poly4) (i : Nat) (hi : p.length ≤ i) : p4Coeff p i = .f0 := by
  induction p generalizing i with
  | nil => rfl
  | cons _ cs ih =>
    cases i with
    | zero => simp at hi
    | succ j => exact ih j (by simp only [List.length_cons] at hi; omega)

private theorem p4Len_le_of_coeff {p : Poly4} (hp : p4Norm p = p) (n : Nat)
    (hzero : ∀ i, n ≤ i → p4Coeff p i = .f0) : p.length ≤ n := by
  by_cases hne : p = []
  · subst hne; simp
  · have hlast := p4Norm_last_ne_zero hp hne
    by_cases hle : p.length ≤ n
    · exact hle
    · exact absurd (hzero (p.length - 1) (by omega)) hlast

private theorem p4Norm_nonempty_of_coeff {p : Poly4} {i : Nat} (hi : p4Coeff p i ≠ .f0) : p4Norm p ≠ [] := by
  intro hnil
  have h1 := p4Coeff_norm p i
  rw [hnil] at h1
  exact hi h1.symm

private theorem p4Coeff_addRaw (a b : Poly4) (i : Nat) :
    p4Coeff (p4AddRaw a b) i = f4Add (p4Coeff a i) (p4Coeff b i) := by
  induction a generalizing b i with
  | nil => simp [p4AddRaw, p4Coeff, f4Add_zero]
  | cons x xs ih =>
    cases b with
    | nil => simp [p4AddRaw, p4Coeff, f4Add_zero_right]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ j => exact ih ys j

private theorem p4Coeff_scaleRaw (c : F4) (p : Poly4) (i : Nat) :
    p4Coeff (p4ScaleRaw c p) i = f4Mul c (p4Coeff p i) := by
  induction p generalizing i with
  | nil => simp [p4ScaleRaw, p4Coeff, f4Mul_zero_right]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

private theorem p4Add_comm (a b : Poly4) : p4Add a b = p4Add b a := by
  apply p4Norm_eq_of_coeff; intro i; rw [p4Coeff_addRaw, p4Coeff_addRaw, f4Add_comm]

private theorem p4Add_assoc (a b c : Poly4) : p4Add (p4Add a b) c = p4Add a (p4Add b c) := by
  apply p4Norm_eq_of_coeff; intro i; simp only [p4Add, p4Coeff_addRaw, p4Coeff_norm, f4Add_assoc]

private theorem p4Add_self (a : Poly4) : p4Add a a = [] := by
  change p4Norm (p4AddRaw a a) = p4Norm []
  apply p4Norm_eq_of_coeff; intro i; rw [p4Coeff_addRaw, f4Add_self]; rfl

private theorem p4Add_zero (a : Poly4) : p4Add [] a = p4Norm a := by
  apply p4Norm_eq_of_coeff; intro i; rw [p4Coeff_addRaw, p4Coeff, f4Add_zero]

private theorem p4Add_zero_right (a : Poly4) : p4Add a [] = p4Norm a := by
  rw [p4Add_comm, p4Add_zero]

private theorem p4Add_norm_left (a b : Poly4) : p4Add (p4Norm a) b = p4Add a b := by
  apply p4Norm_eq_of_coeff; intro i; rw [p4Coeff_addRaw, p4Coeff_addRaw, p4Coeff_norm]

private theorem p4Add_norm_right (a b : Poly4) : p4Add a (p4Norm b) = p4Add a b := by
  apply p4Norm_eq_of_coeff; intro i; rw [p4Coeff_addRaw, p4Coeff_addRaw, p4Coeff_norm]

private theorem p4Coeff_mulRaw_shift (a b : Poly4) (k : Nat) :
    p4Coeff (p4MulRaw a (.f0 :: b)) k = match k with | 0 => .f0 | j + 1 => p4Coeff (p4MulRaw a b) j := by
  induction a generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => simp [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff, f4Mul_zero_right, f4Add_zero]
    | succ j =>
      simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff]
      rw [ih j]
      cases j <;> rfl

private theorem p4Coeff_mulRaw_add (a b c : Poly4) (i : Nat) :
    p4Coeff (p4MulRaw a (p4AddRaw b c)) i = f4Add (p4Coeff (p4MulRaw a b) i) (p4Coeff (p4MulRaw a c) i) := by
  induction a generalizing i with
  | nil => simp [p4MulRaw, p4Coeff, f4Add_zero]
  | cons x xs ih =>
    simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, f4Mul_add]
    cases i with
    | zero => simp [p4Coeff, f4Add_zero_right]
    | succ j =>
      simp only [p4Coeff]
      rw [ih j]
      simp only [f4Add_assoc]
      congr 1
      rw [← f4Add_assoc, f4Add_comm (f4Mul x (p4Coeff c (j + 1))), f4Add_assoc]

private theorem p4Coeff_add_mulRaw (a b c : Poly4) (i : Nat) :
    p4Coeff (p4MulRaw (p4AddRaw a b) c) i = f4Add (p4Coeff (p4MulRaw a c) i) (p4Coeff (p4MulRaw b c) i) := by
  induction a generalizing b i with
  | nil => simp [p4AddRaw, p4MulRaw, p4Coeff, f4Add_zero]
  | cons x xs ih =>
    cases b with
    | nil => simp [p4AddRaw, p4MulRaw, p4Coeff, f4Add_zero_right]
    | cons y ys =>
      simp only [p4AddRaw, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, f4Add_mul]
      cases i with
      | zero => simp [p4Coeff, f4Add_zero_right]
      | succ j =>
        simp only [p4Coeff]
        rw [ih ys j]
        simp only [f4Add_assoc]
        congr 1
        rw [← f4Add_assoc, f4Add_comm (f4Mul y (p4Coeff c (j + 1))), f4Add_assoc]

private theorem p4Coeff_mulRaw_norm_left (a b : Poly4) (i : Nat) :
    p4Coeff (p4MulRaw (p4Norm a) b) i = p4Coeff (p4MulRaw a b) i := by
  induction a generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [p4Norm]
    cases hcs : p4Norm xs with
    | nil =>
      have hxs : ∀ k, p4Coeff (p4MulRaw xs b) k = .f0 := by
        intro k; rw [← ih k, hcs]; rfl
      cases x with
      | f0 =>
        cases i with
        | zero => simp [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff, f4Mul_zero, f4Add_zero]
        | succ j => simp [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff, f4Mul_zero, f4Add_zero, hxs j]
      | f1 | fw | fw2 =>
        cases i with
        | zero => simp [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff]
        | succ j => simp [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff, hxs j, f4Add_zero_right]
    | cons d ds =>
      simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
      cases i with
      | zero => rfl
      | succ j =>
        simp only [p4Coeff]
        have heq : p4Coeff (p4AddRaw (p4ScaleRaw d b) (.f0 :: p4MulRaw ds b)) j =
            p4Coeff (p4MulRaw (d :: ds) b) j := rfl
        rw [heq, ← hcs, ih j]

private theorem p4Coeff_mulRaw_norm_right (a b : Poly4) (i : Nat) :
    p4Coeff (p4MulRaw a (p4Norm b)) i = p4Coeff (p4MulRaw a b) i := by
  induction a generalizing i with
  | nil => rfl
  | cons x xs ih =>
    simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff_norm]
    cases i with
    | zero => rfl
    | succ j => simp only [p4Coeff]; rw [ih j]

private theorem p4Mul_norm_left (a b : Poly4) : p4Mul (p4Norm a) b = p4Mul a b :=
  p4Norm_eq_of_coeff _ _ (p4Coeff_mulRaw_norm_left a b)

private theorem p4Mul_norm_right (a b : Poly4) : p4Mul a (p4Norm b) = p4Mul a b :=
  p4Norm_eq_of_coeff _ _ (p4Coeff_mulRaw_norm_right a b)

private theorem p4Mul_add_right (a b c : Poly4) : p4Mul a (p4Add b c) = p4Add (p4Mul a b) (p4Mul a c) := by
  rw [p4Add, p4Mul_norm_right]
  apply p4Norm_eq_of_coeff; intro i
  rw [p4Coeff_mulRaw_add, p4Coeff_addRaw]
  simp only [p4Mul, p4Coeff_norm]

private theorem p4Add_mul_left (a b c : Poly4) : p4Mul (p4Add a b) c = p4Add (p4Mul a c) (p4Mul b c) := by
  rw [p4Add, p4Mul_norm_left]
  apply p4Norm_eq_of_coeff; intro i
  rw [p4Coeff_add_mulRaw, p4Coeff_addRaw]
  simp only [p4Mul, p4Coeff_norm]

private theorem p4Coeff_mulRaw_scale_right (a : Poly4) (c : F4) (b : Poly4) (i : Nat) :
    p4Coeff (p4MulRaw a (p4ScaleRaw c b)) i = f4Mul c (p4Coeff (p4MulRaw a b) i) := by
  induction a generalizing i with
  | nil => simp [p4MulRaw, p4Coeff, f4Mul_zero_right]
  | cons x xs ih =>
    simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, f4Mul_add]
    have hmul : f4Mul x (f4Mul c (p4Coeff b i)) = f4Mul c (f4Mul x (p4Coeff b i)) := by
      rw [← f4Mul_assoc, f4Mul_comm x c, f4Mul_assoc]
    cases i with
    | zero => simp [p4Coeff, f4Mul_zero_right, hmul]
    | succ j => simp only [p4Coeff]; rw [ih j, hmul]

private theorem p4Mul_comm (a b : Poly4) : p4Mul a b = p4Mul b a := by
  induction a generalizing b with
  | nil =>
    induction b with
    | nil => rfl
    | cons y ys ihb =>
      apply p4Norm_eq_of_coeff; intro i
      simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff, f4Mul_zero_right, f4Add_zero]
      cases i with
      | zero => rfl
      | succ j =>
        have h0 := congrArg (fun p => p4Coeff p j) ihb
        simp only [p4Mul, p4Coeff_norm, p4MulRaw, p4Coeff] at h0
        exact h0
  | cons x xs ih =>
    induction b with
    | nil =>
      apply p4Norm_eq_of_coeff; intro i
      simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff, f4Mul_zero_right, f4Add_zero]
      cases i with
      | zero => rfl
      | succ j =>
        have h0 := congrArg (fun p => p4Coeff p j) (ih [])
        simp only [p4Mul, p4Coeff_norm, p4MulRaw, p4Coeff] at h0
        exact h0
    | cons y ys ihb =>
      apply p4Norm_eq_of_coeff; intro i
      simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
      cases i with
      | zero => simp [p4Coeff, f4Add_zero_right, f4Mul_comm]
      | succ j =>
        have hxs : p4Coeff (p4MulRaw xs (y :: ys)) j = p4Coeff (p4MulRaw (y :: ys) xs) j := by
          have h0 := congrArg (fun p => p4Coeff p j) (ih (y :: ys))
          rwa [p4Mul, p4Mul, p4Coeff_norm, p4Coeff_norm] at h0
        have hys : p4Coeff (p4MulRaw (x :: xs) ys) j = p4Coeff (p4MulRaw ys (x :: xs)) j := by
          have h0 := congrArg (fun p => p4Coeff p j) ihb
          rwa [p4Mul, p4Mul, p4Coeff_norm, p4Coeff_norm] at h0
        simp only [p4Coeff]
        rw [hxs, ← hys]
        simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
        cases j with
        | zero =>
          simp only [p4Coeff, f4Add_zero_right]
          exact f4Add_comm _ _
        | succ k =>
          simp only [p4Coeff]
          have hxy : p4Coeff (p4MulRaw ys xs) k = p4Coeff (p4MulRaw xs ys) k := by
            have h0 := congrArg (fun p => p4Coeff p k) (ih ys).symm
            rwa [p4Mul, p4Mul, p4Coeff_norm, p4Coeff_norm] at h0
          rw [hxy]
          have h1 : f4Mul x (p4Coeff ys (k + 1)) = f4Mul (p4Coeff ys (k + 1)) x := f4Mul_comm _ _
          have h2 : f4Mul y (p4Coeff xs (k + 1)) = f4Mul (p4Coeff xs (k + 1)) y := f4Mul_comm _ _
          rw [h1, h2]
          rw [← f4Add_assoc, f4Add_comm (f4Mul (p4Coeff ys (k + 1)) x), f4Add_assoc]

private theorem p4Mul_assoc (a b c : Poly4) : p4Mul (p4Mul a b) c = p4Mul a (p4Mul b c) := by
  have hL : p4Mul (p4Mul a b) c = p4Mul (p4MulRaw a b) c := p4Mul_norm_left (p4MulRaw a b) c
  have hR : p4Mul a (p4Mul b c) = p4Mul a (p4MulRaw b c) := p4Mul_norm_right a (p4MulRaw b c)
  rw [hL, hR]
  suffices aux : ∀ x : Poly4, p4Mul (p4MulRaw x b) c = p4Mul x (p4MulRaw b c) from aux a
  intro x
  induction x with
  | nil => rfl
  | cons x0 xs ih =>
    apply p4Norm_eq_of_coeff; intro i
    simp only [p4MulRaw]
    rw [p4Coeff_add_mulRaw, p4Coeff_addRaw]
    have h1 : p4Coeff (p4MulRaw (p4ScaleRaw x0 b) c) i = p4Coeff (p4ScaleRaw x0 (p4MulRaw b c)) i := by
      have hs : p4Coeff (p4MulRaw (p4ScaleRaw x0 b) c) i = p4Coeff (p4MulRaw c (p4ScaleRaw x0 b)) i := by
        have h0 := congrArg (fun p => p4Coeff p i) (p4Mul_comm (p4ScaleRaw x0 b) c)
        rwa [p4Mul, p4Mul, p4Coeff_norm, p4Coeff_norm] at h0
      rw [hs, p4Coeff_mulRaw_scale_right, p4Coeff_scaleRaw]
      have hs2 : p4Coeff (p4MulRaw c b) i = p4Coeff (p4MulRaw b c) i := by
        have h0 := congrArg (fun p => p4Coeff p i) (p4Mul_comm c b)
        rwa [p4Mul, p4Mul, p4Coeff_norm, p4Coeff_norm] at h0
      rw [hs2]
    have h2 : p4Coeff (p4MulRaw (.f0 :: p4MulRaw xs b) c) i =
        p4Coeff (.f0 :: p4MulRaw xs (p4MulRaw b c)) i := by
      have hs : p4Coeff (p4MulRaw (.f0 :: p4MulRaw xs b) c) i = p4Coeff (p4MulRaw c (.f0 :: p4MulRaw xs b)) i := by
        have h0 := congrArg (fun p => p4Coeff p i) (p4Mul_comm (.f0 :: p4MulRaw xs b) c)
        rwa [p4Mul, p4Mul, p4Coeff_norm, p4Coeff_norm] at h0
      rw [hs, p4Coeff_mulRaw_shift]
      cases i with
      | zero => rfl
      | succ j =>
        simp only [p4Coeff]
        have hs2 : p4Coeff (p4MulRaw c (p4MulRaw xs b)) j = p4Coeff (p4MulRaw (p4MulRaw xs b) c) j := by
          have h0 := congrArg (fun p => p4Coeff p j) (p4Mul_comm c (p4MulRaw xs b))
          rwa [p4Mul, p4Mul, p4Coeff_norm, p4Coeff_norm] at h0
        rw [hs2]
        have h0 := congrArg (fun p => p4Coeff p j) ih
        rwa [p4Mul, p4Mul, p4Coeff_norm, p4Coeff_norm] at h0
    rw [h1, h2]

private theorem p4Mul_one_right (a : Poly4) : p4Mul a [.f1] = p4Norm a := by
  rw [p4Mul_comm]
  apply p4Norm_eq_of_coeff; intro i
  simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, f4Mul_one]
  have hz : p4Coeff [.f0] i = .f0 := by cases i <;> rfl
  rw [hz, f4Add_zero_right]

private theorem p4Mul_zero_right (a : Poly4) : p4Mul a [] = [] := by
  rw [p4Mul_comm]; rfl

private theorem p4Mul_len_eq {a b : Poly4} (ha : p4Norm a = a) (hb : p4Norm b = b)
    (ha0 : a ≠ []) (hb0 : b ≠ []) :
    p4Mul a b ≠ [] ∧ (p4Mul a b).length + 1 = a.length + b.length := by
  have hla := p4Norm_last_ne_zero ha ha0
  have hlb := p4Norm_last_ne_zero hb hb0
  have ha_len : a.length ≥ 1 := Nat.pos_of_ne_zero (fun h => ha0 (List.eq_nil_of_length_eq_zero h))
  have hb_len : b.length ≥ 1 := Nat.pos_of_ne_zero (fun h => hb0 (List.eq_nil_of_length_eq_zero h))
  have hcoeff : ∀ (x y : Poly4),
      (∀ k, x.length + y.length ≤ k + 1 → p4Coeff (p4MulRaw x y) k = .f0) ∧
      (x ≠ [] → y ≠ [] → p4Coeff (p4MulRaw x y) (x.length + y.length - 2) =
        f4Mul (p4Coeff x (x.length - 1)) (p4Coeff y (y.length - 1))) := by
    intro x
    induction x with
    | nil =>
      intro y
      exact ⟨fun _ _ => rfl, fun hx _ => absurd rfl hx⟩
    | cons x0 xs ih =>
      intro y
      have ih_y := ih y
      refine ⟨?_, ?_⟩
      · intro k hk
        simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
        have hs : p4Coeff y k = .f0 := p4Coeff_ge_len y k (by simp only [List.length_cons] at hk; omega)
        have htail : p4Coeff (.f0 :: p4MulRaw xs y) k = .f0 := by
          cases k with
          | zero => rfl
          | succ j => exact ih_y.1 j (by simp only [List.length_cons] at hk; omega)
        rw [hs, f4Mul_zero_right, htail, f4Add_zero]
      · intro _ hy0
        cases xs with
        | nil =>
          simp only [List.length_singleton, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
          have htail : p4Coeff [.f0] (1 + y.length - 2) = .f0 := by
            cases (1 + y.length - 2) <;> rfl
          rw [htail, f4Add_zero_right]
          have hidx : 1 + y.length - 2 = y.length - 1 := by
            have hy1 : y.length ≥ 1 := Nat.pos_of_ne_zero (fun h => hy0 (List.eq_nil_of_length_eq_zero h))
            omega
          rw [hidx]; rfl
        | cons x1 xs' =>
          have hxs_ne : (x1 :: xs') ≠ [] := List.cons_ne_nil _ _
          have hy1 : y.length ≥ 1 := Nat.pos_of_ne_zero (fun h => hy0 (List.eq_nil_of_length_eq_zero h))
          have h1 : (x0 :: x1 :: xs').length + y.length - 2 = ((x1 :: xs').length + y.length - 2) + 1 := by
            simp only [List.length_cons]; omega
          rw [h1]
          simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff]
          have hs : p4Coeff y (((x1 :: xs').length + y.length - 2) + 1) = .f0 := by
            apply p4Coeff_ge_len; simp only [List.length_cons]; omega
          rw [hs, f4Mul_zero_right, f4Add_zero]
          have h2 : (x0 :: x1 :: xs').length - 1 = (x1 :: xs').length := by simp
          rw [h2]
          have hsub : f4Add (f4Mul x1 (p4Coeff y ((x1 :: xs').length + y.length - 2)))
              (p4Coeff (.f0 :: p4MulRaw xs' y) ((x1 :: xs').length + y.length - 2)) =
              p4Coeff (p4MulRaw (x1 :: xs') y) ((x1 :: xs').length + y.length - 2) := by
            rw [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
          rw [hsub]
          exact ih_y.2 hxs_ne hy0
  have htop := (hcoeff a b).2 ha0 hb0
  have hne_top : p4Coeff (p4MulRaw a b) (a.length + b.length - 2) ≠ .f0 := by
    rw [htop]; intro h0; cases f4Mul_eq_zero h0 with | inl h => exact hla h | inr h => exact hlb h
  have hne : p4Mul a b ≠ [] := p4Norm_nonempty_of_coeff hne_top
  have hle : (p4Mul a b).length ≤ a.length + b.length - 1 := by
    apply p4Len_le_of_coeff (p4Norm_idem _)
    intro i hi; change p4Coeff (p4Norm (p4MulRaw a b)) i = .f0
    rw [p4Coeff_norm]; exact (hcoeff a b).1 i (by omega)
  have hge : a.length + b.length - 1 ≤ (p4Mul a b).length := by
    by_cases hlt : a.length + b.length - 1 ≤ (p4Mul a b).length
    · exact hlt
    · have h0 := p4Coeff_ge_len (p4Mul a b) (a.length + b.length - 2) (by omega)
      rw [p4Mul, p4Coeff_norm] at h0
      exact absurd h0 hne_top
  exact ⟨hne, by omega⟩

private theorem p4Mul_cancel_left {a b c : Poly4} (ha : a ≠ []) (haN : p4Norm a = a)
    (heq : p4Mul a b = p4Mul a c) : p4Norm b = p4Norm c := by
  have hdiff : p4Mul a (p4Add b c) = [] := by
    rw [p4Mul_add_right, heq, p4Add_self]
  by_cases hbc : p4Norm b = p4Norm c
  · exact hbc
  · have hne' : p4Norm (p4Add b c) ≠ [] := by
      intro h0
      have h0' : p4Add b c = [] := by rwa [p4Add, p4Norm_idem] at h0
      have := congrArg (fun z => p4Add z c) h0'
      rw [p4Add_assoc, p4Add_self, p4Add_zero_right, p4Add_zero] at this
      exact hbc this
    have hlen := p4Mul_len_eq haN (p4Norm_idem (p4Add b c)) ha hne'
    rw [p4Mul_norm_right, hdiff] at hlen
    exact absurd rfl hlen.1

def p4Eval1 : Poly4 → F4
  | [] => .f0
  | c :: cs => f4Add c (p4Eval1 cs)

private theorem p4Eval1_norm (p : Poly4) : p4Eval1 (p4Norm p) = p4Eval1 p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [p4Norm]
    cases hcs : p4Norm cs with
    | nil =>
      cases c with
      | f0 => rw [hcs] at ih; simp [p4Eval1, ← ih, f4Add_zero]
      | f1 | fw | fw2 => rw [hcs] at ih; simp [p4Eval1, ← ih, f4Add_zero_right]
    | cons d ds => rw [hcs] at ih; simp [p4Eval1, ← ih]

private theorem p4Eval1_addRaw (a b : Poly4) : p4Eval1 (p4AddRaw a b) = f4Add (p4Eval1 a) (p4Eval1 b) := by
  induction a generalizing b with
  | nil => simp [p4AddRaw, p4Eval1, f4Add_zero]
  | cons x xs ih =>
    cases b with
    | nil => simp [p4AddRaw, p4Eval1, f4Add_zero_right]
    | cons y ys =>
      simp only [p4AddRaw, p4Eval1, ih ys, f4Add_assoc]
      congr 1; rw [← f4Add_assoc, f4Add_comm y (p4Eval1 xs), f4Add_assoc]

private theorem p4Eval1_scaleRaw (c : F4) (p : Poly4) : p4Eval1 (p4ScaleRaw c p) = f4Mul c (p4Eval1 p) := by
  induction p with
  | nil => simp [p4ScaleRaw, p4Eval1, f4Mul_zero_right]
  | cons x xs ih =>
    simp only [p4ScaleRaw, List.map_cons, p4Eval1, f4Mul_add]
    exact congrArg (f4Add (f4Mul c x)) ih

private theorem p4Eval1_mul (a b : Poly4) : p4Eval1 (p4Mul a b) = f4Mul (p4Eval1 a) (p4Eval1 b) := by
  rw [p4Mul, p4Eval1_norm]
  induction a with
  | nil => simp [p4MulRaw, p4Eval1, f4Mul_zero]
  | cons x xs ih =>
    simp only [p4MulRaw, p4Eval1_addRaw, p4Eval1_scaleRaw, p4Eval1, f4Add_zero, ih, f4Add_mul]

private theorem p4Eval1_x13Plus1 : p4Eval1 x13Plus1Poly = .f0 := by decide
private theorem p4Eval1_phi13 : p4Eval1 phi13Poly = .f1 := by decide
private theorem x13Plus1_eq : p4Mul xPlus1Poly phi13Poly = x13Plus1Poly := by decide

private theorem p4Div_xPlus1_of_eval1_zero (p : Poly4) (h : p4Eval1 p = .f0) :
    ∃ q, p4Mul xPlus1Poly q = p4Norm p := by
  suffices aux : ∀ n (p : Poly4), p.length ≤ n → p4Eval1 p = .f0 → ∃ q, p4Mul xPlus1Poly q = p4Norm p from
    aux p.length p (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro p hp _
    have : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
    subst this; exact ⟨[], by decide⟩
  | succ m ih =>
    intro p hp h0
    cases p with
    | nil => exact ⟨[], by decide⟩
    | cons c cs =>
      cases cs with
      | nil =>
        simp only [p4Eval1, f4Add_zero_right] at h0
        subst h0; exact ⟨[], by decide⟩
      | cons d ds =>
        have h0' : p4Eval1 (f4Add c d :: ds) = .f0 := by
          simp only [p4Eval1] at h0 ⊢; rw [f4Add_assoc]; exact h0
        rcases ih (f4Add c d :: ds) (by simp at hp ⊢; exact hp) h0' with ⟨q, hq⟩
        refine ⟨c :: q, ?_⟩
        apply p4Norm_eq_of_coeff; intro i
        have hc : p4Coeff (p4Mul xPlus1Poly q) i = p4Coeff (f4Add c d :: ds) i := by
          have := congrArg (fun x => p4Coeff x i) hq; rwa [p4Coeff_norm] at this
        simp only [p4Mul, p4Coeff_norm] at hc ⊢
        cases i with
        | zero =>
          simp only [xPlus1Poly, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff, f4Mul_one, f4Add_zero_right]
        | succ j =>
          cases j with
          | zero =>
            have hq0 : p4Coeff q 0 = f4Add c d := by
              have h0q := congrArg (fun x => p4Coeff x 0) hq
              simp only [xPlus1Poly, p4Mul, p4Coeff_norm, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff, f4Mul_one, f4Add_zero_right] at h0q
              exact h0q
            simp only [xPlus1Poly, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff, f4Mul_one, f4Add_zero_right]
            rw [hq0, f4Add_assoc, f4Add_comm d c, ← f4Add_assoc, f4Add_self, f4Add_zero]
          | succ k =>
            have hc' : p4Coeff (p4Mul xPlus1Poly q) (k + 1) = p4Coeff (f4Add c d :: ds) (k + 1) := by
              have := congrArg (fun x => p4Coeff x (k + 1)) hq; rwa [p4Coeff_norm] at this
            simp only [xPlus1Poly, p4Mul, p4Coeff_norm, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, p4Coeff, f4Mul_one] at hc' ⊢
            have hz1 : p4Coeff [.f0] k = .f0 := by cases k <;> rfl
            rw [hz1, f4Add_zero_right] at hc'
            rw [f4Add_zero_right]
            exact hc'

def subPrefBE (a : F4) : List F4 → List F4 → List F4
  | xs, [] => xs
  | x :: xs, y :: ys => f4Add x (f4Mul a y) :: subPrefBE a xs ys
  | [], _ => []

def p4RemBE (fuel : Nat) (p d : List F4) : List F4 :=
  match fuel with
  | 0 => p
  | fuel' + 1 =>
    match p with
    | [] => []
    | a :: as =>
      if a == .f0 then p4RemBE fuel' as d
      else if p.length < d.length then p
      else
        match d with
        | [] => p
        | _ :: ds => p4RemBE fuel' (subPrefBE a as ds) d

def ofBE (p : List F4) : Poly4 := p4Norm p.reverse
private def p4Monomial (k : Nat) (a : F4) : Poly4 := List.replicate k .f0 ++ [a]

private theorem p4Coeff_reverse_cons (a : F4) (as : List F4) (i : Nat) :
    p4Coeff (a :: as).reverse i = if i < as.length then p4Coeff as.reverse i else if i == as.length then a else .f0 := by
  have hrev : (a :: as).reverse = as.reverse ++ [a] := List.reverse_cons
  rw [hrev]
  have hlen : as.reverse.length = as.length := List.length_reverse
  have hcat : ∀ (xs : List F4) (k : Nat), p4Coeff (xs ++ [a]) k =
      if k < xs.length then p4Coeff xs k else if k == xs.length then a else .f0 := by
    intro xs
    induction xs with
    | nil => intro k; cases k <;> rfl
    | cons y ys ih =>
      intro k
      cases k with
      | zero => simp [p4Coeff]
      | succ j =>
        simp only [List.cons_append, List.length_cons, p4Coeff]
        rw [ih j]
        have h1 : (j + 1 < ys.length + 1) ↔ (j < ys.length) := by omega
        have h2 : (j + 1 == ys.length + 1) = (j == ys.length) := by
          cases hj : (j == ys.length)
          · have hne : j ≠ ys.length := by intro h; subst h; simp at hj
            have hne' : j + 1 ≠ ys.length + 1 := fun h => hne (Nat.succ.inj h)
            cases hj' : (j + 1 == ys.length + 1)
            · rfl
            · exact absurd (beq_iff_eq.mp hj') hne'
          · have heq : j = ys.length := beq_iff_eq.mp hj
            subst heq; simp
        simp [h1, h2]
  rw [hcat as.reverse i, hlen]

private theorem ofBE_zero_cons (as : List F4) : ofBE (.f0 :: as) = ofBE as := by
  apply p4Norm_eq_of_coeff; intro i
  rw [p4Coeff_reverse_cons]
  split
  · rfl
  · split
    · next _ h2 =>
      have : i = as.length := beq_iff_eq.mp h2
      subst this
      exact (p4Coeff_ge_len as.reverse as.length (by simp)).symm
    · next _ h2 =>
      have : as.length < i := by
        have hne : i ≠ as.length := fun h => h2 (beq_iff_eq.mpr h)
        omega
      exact (p4Coeff_ge_len as.reverse i (by simp; omega)).symm

private theorem subPrefBE_rev (a : F4) (as ds : List F4) (hle : ds.length ≤ as.length) (i : Nat) :
    p4Coeff (subPrefBE a as ds).reverse i =
      f4Add (p4Coeff as.reverse i) (p4Coeff (p4MulRaw (p4Monomial (as.length - ds.length) a) ds.reverse) i) := by
  have hmul_mon : ∀ (k : Nat) (q : Poly4) (j : Nat),
      p4Coeff (p4MulRaw (p4Monomial k a) q) j = if j < k then .f0 else f4Mul a (p4Coeff q (j - k)) := by
    intro k q
    induction k with
    | zero =>
      intro j
      simp only [p4Monomial, List.replicate_zero, List.nil_append, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
      have hz : p4Coeff [.f0] j = .f0 := by cases j <;> rfl
      rw [hz, f4Add_zero_right]; rfl
    | succ m ih =>
      intro j
      simp only [p4Monomial, List.replicate_succ, List.cons_append, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, f4Mul_zero, f4Add_zero]
      cases j with
      | zero => simp [p4Coeff]
      | succ j' =>
        simp only [p4Coeff]
        change p4Coeff (p4MulRaw (p4Monomial m a) q) j' = _
        rw [ih j']
        by_cases hlt : j' < m
        · simp [hlt, show j' + 1 < m + 1 by omega]
        · simp [hlt, show ¬ (j' + 1 < m + 1) by omega, show j' + 1 - (m + 1) = j' - m by omega]
  rw [hmul_mon]
  induction ds generalizing as i with
  | nil =>
    cases as with
    | nil => simp [subPrefBE, p4Coeff, f4Mul_zero_right, f4Add_zero]
    | cons x xs =>
      simp only [subPrefBE, p4Coeff_reverse_cons, List.length_nil, List.length_cons, Nat.sub_zero]
      by_cases hi : i < xs.length
      · have hi1 : i < xs.length + 1 := by omega
        simp only [hi, hi1, ↓reduceIte]
        exact (f4Add_zero_right _).symm
      · by_cases heq : i = xs.length
        · subst heq
          simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, Nat.lt_add_one]
          exact (f4Add_zero_right _).symm
        · have hi1 : ¬(i < xs.length + 1) := by omega
          have hbeq : (i == xs.length) = false := by
            cases hj : (i == xs.length) with | false => rfl | true => exact absurd (beq_iff_eq.mp hj) heq
          simp only [hi, hi1, hbeq, Bool.false_eq_true, ↓reduceIte, List.reverse_nil, p4Coeff, f4Mul_zero_right, f4Add_zero]
  | cons y ys ih =>
    cases as with
    | nil => simp at hle
    | cons x xs =>
      simp only [subPrefBE]
      rw [p4Coeff_reverse_cons, p4Coeff_reverse_cons]
      have hlen_sub : (subPrefBE a xs ys).length = xs.length := by
        clear ih
        have hys : ys.length ≤ xs.length := by simp at hle; omega
        clear hle
        induction ys generalizing xs with
        | nil => cases xs <;> rfl
        | cons _ _ ih' =>
          cases xs with
          | nil => simp at hys
          | cons _ xs' => simp only [subPrefBE, List.length_cons]; rw [ih' xs' (by simp at hys; omega)]
      rw [hlen_sub]
      by_cases hi : i < xs.length
      · have ih' := ih xs (by simp at hle; omega) i
        simp only [hi, ↓reduceIte]
        have hlen_eq : (x :: xs).length - (y :: ys).length = xs.length - ys.length := by simp
        rw [hlen_eq, ih']
        by_cases hlt_shift : i < xs.length - ys.length
        · simp [hlt_shift]
        · have hlt2 : i - (xs.length - ys.length) < ys.length := by omega
          simp only [hlt_shift, ↓reduceIte]
          congr 1; congr 1
          rw [p4Coeff_reverse_cons]
          simp [hlt2]
      · by_cases heq : i = xs.length
        · subst heq
          simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
          have hge_shift : ¬ (xs.length < (x :: xs).length - (y :: ys).length) := by
            simp only [List.length_cons]; omega
          simp only [hge_shift, ↓reduceIte]
          have hidx : xs.length - ((x :: xs).length - (y :: ys).length) = ys.length := by
            simp only [List.length_cons] at hle ⊢; omega
          rw [hidx, p4Coeff_reverse_cons]
          simp
        · have hbeq : (i == xs.length) = false := by
            cases Decidable.em (i = xs.length) with | inl h => exact absurd h heq | inr h => simp [h]
          simp only [hi, ↓reduceIte, hbeq]
          have hge_shift : ¬ (i < (x :: xs).length - (y :: ys).length) := by
            simp only [List.length_cons]; omega
          simp only [hge_shift, ↓reduceIte]
          have hgt_ys : i - ((x :: xs).length - (y :: ys).length) > ys.length := by
            simp only [List.length_cons] at hle ⊢; omega
          rw [p4Coeff_ge_len (y :: ys).reverse _ (by simp; omega), f4Mul_zero_right, f4Add_zero_right]
          simp

private theorem p4RemBE_spec (fuel : Nat) (p ds : List F4) :
    ∃ q, p4Add (ofBE p) (p4Mul q (ofBE (.f1 :: ds))) = ofBE (p4RemBE fuel p (.f1 :: ds)) := by
  induction fuel generalizing p with
  | zero => exact ⟨[], by simp only [p4RemBE, ofBE]; rw [p4Mul_comm [] _, p4Mul_zero_right, p4Add_zero_right, p4Norm_idem]⟩
  | succ f ih =>
    cases p with
    | nil => exact ⟨[], by simp only [p4RemBE, ofBE]; rw [p4Mul_comm [] _, p4Mul_zero_right, p4Add_zero_right, p4Norm_idem]⟩
    | cons a as =>
      simp only [p4RemBE]
      cases ha : (a == .f0)
      · cases hlen : decide ((a :: as).length < (.f1 :: ds).length)
        · have hds : ds.length ≤ as.length := by
            have := of_decide_eq_false hlen
            simp only [List.length_cons] at this; omega
          have hlen_f : ¬ ((a :: as).length < (.f1 :: ds).length) := of_decide_eq_false hlen
          simp only [Bool.false_eq_true, ↓reduceIte, hlen_f]
          rcases ih (subPrefBE a as ds) with ⟨q', hq'⟩
          refine ⟨p4Add q' (p4Monomial (as.length - ds.length) a), ?_⟩
          rw [← hq', p4Add_mul_left, p4Add_comm (p4Mul q' _) (p4Mul (p4Monomial (as.length - ds.length) a) _), ← p4Add_assoc]
          congr 1
          have hstep : p4Add (ofBE (a :: as)) (p4Mul (p4Monomial (as.length - ds.length) a) (ofBE (.f1 :: ds))) =
              ofBE (subPrefBE a as ds) := by
            rw [show ofBE (.f1 :: ds) = p4Norm (.f1 :: ds).reverse from rfl, p4Mul_norm_right]
            apply p4Norm_eq_of_coeff; intro i
            rw [p4Coeff_addRaw, ofBE, p4Coeff_norm, p4Mul, p4Coeff_norm, subPrefBE_rev a as ds hds i, p4Coeff_reverse_cons]
            by_cases hi : i < as.length
            · simp only [hi, ↓reduceIte]
              have hdiff : ∀ (k : Nat) (q1 q2 : Poly4),
                  (∀ j, j < ds.length → p4Coeff q1 j = p4Coeff q2 j) →
                  ∀ r, r < k + ds.length → p4Coeff (p4MulRaw (p4Monomial k a) q1) r = p4Coeff (p4MulRaw (p4Monomial k a) q2) r := by
                intro k q1 q2 hq r hr
                induction k generalizing r with
                | zero =>
                  simp only [p4Monomial, List.replicate_zero, List.nil_append, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
                  have hz : p4Coeff [.f0] r = .f0 := by cases r <;> rfl
                  rw [hz, f4Add_zero_right]; rw [f4Add_zero_right, hq r (by omega)]
                | succ m ihm =>
                  simp only [p4Monomial, List.replicate_succ, List.cons_append, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, f4Mul_zero, f4Add_zero]
                  cases r with | zero => rfl | succ r' => simp only [p4Coeff]; exact ihm r' (by omega)
              rw [hdiff (as.length - ds.length) (.f1 :: ds).reverse ds.reverse
                (fun j hj => by rw [p4Coeff_reverse_cons]; simp [hj]) i (by omega)]
            · by_cases heq : i = as.length
              · subst heq
                simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
                have hge' : ∀ (k : Nat) (q : Poly4) (r : Nat), k + q.length ≤ r →
                    p4Coeff (p4MulRaw (p4Monomial k a) q) r = .f0 := by
                  intro k q r hr
                  induction k generalizing r with
                  | zero =>
                    simp only [p4Monomial, List.replicate_zero, List.nil_append, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
                    rw [p4Coeff_ge_len q r (by omega), f4Mul_zero_right]
                    have hz : p4Coeff [.f0] r = .f0 := by cases r <;> rfl
                    rw [hz, f4Add_zero]
                  | succ m ihm =>
                    simp only [p4Monomial, List.replicate_succ, List.cons_append, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, f4Mul_zero, f4Add_zero]
                    cases r with | zero => rfl | succ r' => simp only [p4Coeff]; exact ihm r' (by omega)
                have hge_mul : p4Coeff (p4MulRaw (p4Monomial (as.length - ds.length) a) ds.reverse) as.length = .f0 :=
                  hge' _ _ _ (by simp; omega)
                have htop' : ∀ (k : Nat) (q : Poly4), p4Coeff (p4MulRaw (p4Monomial k a) q) (k + ds.length) =
                    f4Mul a (p4Coeff q ds.length) := by
                  intro k q
                  induction k with
                  | zero =>
                    simp only [p4Monomial, List.replicate_zero, List.nil_append, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
                    have hz : p4Coeff [.f0] (0 + ds.length) = .f0 := by cases ds.length <;> rfl
                    rw [hz, f4Add_zero_right, Nat.zero_add]
                  | succ m ihm =>
                    simp only [p4Monomial, List.replicate_succ, List.cons_append, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, f4Mul_zero, f4Add_zero]
                    rw [show m + 1 + ds.length = (m + ds.length) + 1 by omega]; simp only [p4Coeff]; exact ihm
                have htop_mul := htop' (as.length - ds.length) (.f1 :: ds).reverse
                rw [show as.length - ds.length + ds.length = as.length by omega, p4Coeff_reverse_cons] at htop_mul
                simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, f4Mul_one_right] at htop_mul
                rw [hge_mul, f4Add_zero_right, htop_mul, f4Add_self]
                exact (p4Coeff_ge_len as.reverse as.length (by simp)).symm
              · have hgt : as.length < i := by omega
                have hge' : ∀ (k : Nat) (q : Poly4) (r : Nat), k + q.length ≤ r →
                    p4Coeff (p4MulRaw (p4Monomial k a) q) r = .f0 := by
                  intro k q r hr
                  induction k generalizing r with
                  | zero =>
                    simp only [p4Monomial, List.replicate_zero, List.nil_append, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
                    rw [p4Coeff_ge_len q r (by omega), f4Mul_zero_right]
                    have hz : p4Coeff [.f0] r = .f0 := by cases r <;> rfl
                    rw [hz, f4Add_zero]
                  | succ m ihm =>
                    simp only [p4Monomial, List.replicate_succ, List.cons_append, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, f4Mul_zero, f4Add_zero]
                    cases r with | zero => rfl | succ r' => simp only [p4Coeff]; exact ihm r' (by omega)
                have h1 : p4Coeff (a :: as).reverse i = .f0 := p4Coeff_ge_len _ _ (by simp; omega)
                have h2 : p4Coeff as.reverse i = .f0 := p4Coeff_ge_len _ _ (by simp; omega)
                have hm1 : p4Coeff (p4MulRaw (p4Monomial (as.length - ds.length) a) (.f1 :: ds).reverse) i = .f0 :=
                  hge' _ _ _ (by simp; omega)
                have hm2 : p4Coeff (p4MulRaw (p4Monomial (as.length - ds.length) a) ds.reverse) i = .f0 :=
                  hge' _ _ _ (by simp; omega)
                rw [p4Coeff_reverse_cons] at h1
                rw [h1, h2, hm1, hm2, f4Add_zero]
          exact hstep
        · have hlt := of_decide_eq_true hlen
          simp only [Bool.false_eq_true, ↓reduceIte, hlt]
          exact ⟨[], by simp only [ofBE]; rw [p4Mul_comm [] _, p4Mul_zero_right, p4Add_zero_right, p4Norm_idem]⟩
      · have ha0 : a = .f0 := beq_iff_eq.mp ha
        subst ha0
        rcases ih as with ⟨q, hq⟩
        exact ⟨q, by rw [ofBE_zero_cons]; exact hq⟩

private theorem ofBE_nonempty_of_head {r : List F4} (hne : r ≠ []) (hh : r.head? ≠ some .f0) :
    ofBE r ≠ [] := by
  cases r with
  | nil => exact absurd rfl hne
  | cons c cs =>
    have hc : c ≠ .f0 := fun h => hh (by simp [h])
    apply p4Norm_nonempty_of_coeff (i := cs.length)
    rw [p4Coeff_reverse_cons]
    simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
    exact hc

private theorem ofBE_len_le (r : List F4) : (ofBE r).length ≤ r.length := by
  apply p4Len_le_of_coeff (p4Norm_idem _)
  intro i hi
  change p4Coeff (p4Norm r.reverse) i = .f0
  rw [p4Coeff_norm]
  exact p4Coeff_ge_len r.reverse i (by simp [hi])

private theorem ofBE_monic_len (ds : List F4) : (ofBE (.f1 :: ds)).length = ds.length + 1 := by
  have hle : (ofBE (.f1 :: ds)).length ≤ ds.length + 1 := by
    have := ofBE_len_le (.f1 :: ds); simp at this; exact this
  have hge : ds.length + 1 ≤ (ofBE (.f1 :: ds)).length := by
    by_cases hge' : ds.length + 1 ≤ (ofBE (.f1 :: ds)).length
    · exact hge'
    · have h0 := p4Coeff_ge_len (ofBE (.f1 :: ds)) ds.length (by omega)
      change p4Coeff (p4Norm (.f1 :: ds).reverse) ds.length = .f0 at h0
      rw [p4Coeff_norm, p4Coeff_reverse_cons] at h0
      simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true] at h0
      cases h0
  omega

def phi13BE : List F4 := List.replicate 13 .f1
private theorem ofBE_phi13 : ofBE phi13BE = phi13Poly := by decide

def checkMonicRemNonzero (ds : List F4) : Bool :=
  let r := p4RemBE 13 phi13BE (.f1 :: ds)
  (r != []) && (r.head? != some .f0) && (r.length < ds.length + 1)

def allF4Lists (len : Nat) (p : List F4 → Bool) : Bool :=
  match len with
  | 0 => p []
  | k + 1 => allF4Lists k (fun cs => p (.f0 :: cs) && p (.f1 :: cs) && p (.fw :: cs) && p (.fw2 :: cs))

def allF2Lists (len : Nat) (p : List F4 → Bool) : Bool :=
  match len with
  | 0 => p []
  | k + 1 => allF2Lists k (fun cs => p (.f0 :: cs) && p (.f1 :: cs))

private theorem allF4Lists_sound (len : Nat) (p : List F4 → Bool) (h : allF4Lists len p = true) :
    ∀ cs : List F4, cs.length = len → p cs = true := by
  induction len generalizing p with
  | zero => intro cs hlen; cases cs with | nil => exact h | cons _ _ => simp at hlen
  | succ k ih =>
    intro cs hlen
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      have hcs := ih _ h cs' (by simp at hlen; exact hlen)
      simp only [Bool.and_eq_true] at hcs
      cases c with
      | f0 => exact hcs.1.1.1
      | f1 => exact hcs.1.1.2
      | fw => exact hcs.1.2
      | fw2 => exact hcs.2

private theorem allF2Lists_sound (len : Nat) (p : List F4 → Bool) (h : allF2Lists len p = true) :
    ∀ cs : List F4, cs.length = len → isGF2Poly cs = true → p cs = true := by
  induction len generalizing p with
  | zero => intro cs hlen _; cases cs with | nil => exact h | cons _ _ => simp at hlen
  | succ k ih =>
    intro cs hlen hgf2
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      simp only [isGF2Poly, List.all_cons, Bool.and_eq_true] at hgf2
      have hcs := ih _ h cs' (by simp at hlen; exact hlen) hgf2.2
      simp only [Bool.and_eq_true] at hcs
      cases c with
      | f0 => exact hcs.1
      | f1 => exact hcs.2
      | fw => simp at hgf2
      | fw2 => simp at hgf2

private theorem phi13_no_monic_f4_1_to_4 :
    allF4Lists 1 checkMonicRemNonzero = true ∧
    allF4Lists 2 checkMonicRemNonzero = true ∧
    allF4Lists 3 checkMonicRemNonzero = true ∧
    allF4Lists 4 checkMonicRemNonzero = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private theorem phi13_no_monic_f4_5 : allF4Lists 5 checkMonicRemNonzero = true := by decide
private theorem phi13_no_monic_gf2_6 : allF2Lists 6 checkMonicRemNonzero = true := by decide

private theorem monic_rem_nonzero_contradiction {ds q : Poly4}
    (hchk : checkMonicRemNonzero ds = true)
    (hmul : p4Mul (ofBE (.f1 :: ds)) q = phi13Poly) : False := by
  unfold checkMonicRemNonzero at hchk
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hr_ne, hr_head⟩, hr_len⟩
  rcases p4RemBE_spec 13 phi13BE ds with ⟨q', hq'⟩
  rw [ofBE_phi13, ← hmul, p4Mul_comm (ofBE (.f1 :: ds)) q, ← p4Add_mul_left] at hq'
  have hr_ne_poly : ofBE (p4RemBE 13 phi13BE (.f1 :: ds)) ≠ [] :=
    ofBE_nonempty_of_head hr_ne hr_head
  have hr_len_poly : (ofBE (p4RemBE 13 phi13BE (.f1 :: ds))).length < (ofBE (.f1 :: ds)).length := by
    rw [ofBE_monic_len]
    exact Nat.lt_of_le_of_lt (ofBE_len_le _) hr_len
  by_cases hsum0 : p4Norm (p4Add q q') = []
  · have hzero : p4Mul (p4Add q q') (ofBE (.f1 :: ds)) = [] := by
      rw [← p4Mul_norm_left, hsum0]; rfl
    rw [hzero] at hq'
    exact hr_ne_poly hq'.symm
  · have hd0 : ofBE (.f1 :: ds) ≠ [] := by
      intro h0; have := ofBE_monic_len ds; rw [h0] at this; simp at this
    have hlen := p4Mul_len_eq (p4Norm_idem (p4Add q q')) (p4Norm_idem _) hsum0 hd0
    rw [p4Mul_norm_left (p4Add q q') (p4Norm (.f1 :: ds).reverse)] at hlen
    rw [show p4Mul (p4Add q q') (p4Norm (.f1 :: ds).reverse) = p4Mul (p4Add q q') (ofBE (.f1 :: ds)) from rfl, hq'] at hlen
    have : 1 ≤ (p4Norm (p4Add q q')).length :=
      Nat.pos_of_ne_zero (fun h => hsum0 (List.eq_nil_of_length_eq_zero h))
    have hlen_d : (p4Norm (.f1 :: ds).reverse).length = (ofBE (.f1 :: ds)).length := rfl
    omega

private theorem monic_of_nonzero {d : Poly4} (hd : p4Norm d = d) (hne : d ≠ []) :
    ∃ (c : F4) (ds : List F4), c ≠ .f0 ∧ ds.length + 1 = d.length ∧
      p4Mul (ofBE (.f1 :: ds)) [c] = d := by
  have hla := p4Norm_last_ne_zero hd hne
  let c := p4Coeff d (d.length - 1)
  let dmon := p4Scale (f4Inv c) d
  have hc_ne : c ≠ .f0 := hla
  have hc_cases : c = .f1 ∨ c = .fw ∨ c = .fw2 := by
    cases h : p4Coeff d (d.length - 1) with
    | f0 => exact absurd h hla
    | f1 => left; exact h
    | fw => right; left; exact h
    | fw2 => right; right; exact h
  have hdmon_len : dmon.length = d.length := by
    have h1 : p4Scale (f4Inv c) d = p4Mul [f4Inv c] d := by
      apply p4Norm_eq_of_coeff; intro i
      simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
      have hz : p4Coeff [.f0] i = .f0 := by cases i <;> rfl
      rw [hz, f4Add_zero_right]
    have hinv_ne : p4Norm [f4Inv c] ≠ [] := by
      rcases hc_cases with h | h | h <;> rw [h] <;> decide
    have h2 := (p4Mul_len_eq (p4Norm_idem [f4Inv c]) hd hinv_ne hne).2
    have hlen1 : (p4Norm [f4Inv c]).length = 1 := by
      rcases hc_cases with h | h | h <;> rw [h] <;> rfl
    rw [p4Mul_norm_left, ← h1, hlen1] at h2
    dsimp only [dmon]
    omega
  have hdmon_last : p4Coeff dmon (d.length - 1) = .f1 := by
    change p4Coeff (p4Scale (f4Inv c) d) (d.length - 1) = .f1
    rw [p4Scale, p4Coeff_norm, p4Coeff_scaleRaw, f4Mul_comm, f4Mul_inv hc_ne]
  have hrev_ne : dmon.reverse ≠ [] := by
    intro h0
    have hlen : dmon.reverse.length = 0 := by rw [h0]; rfl
    rw [List.length_reverse, hdmon_len] at hlen
    exact hne (List.eq_nil_of_length_eq_zero hlen)
  cases hrev : dmon.reverse with
  | nil => exact absurd hrev hrev_ne
  | cons h0 ds =>
    have hh0 : h0 = .f1 := by
      have : p4Coeff dmon (d.length - 1) = h0 := by
        have heq : dmon = (h0 :: ds).reverse := by have := congrArg List.reverse hrev; simpa using this
        rw [heq, p4Coeff_reverse_cons]
        have hds_len : ds.length = d.length - 1 := by
          have h1 := congrArg List.length hrev; simp only [List.length_reverse, List.length_cons, hdmon_len] at h1; omega
        rw [hds_len]; simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
      rw [hdmon_last] at this
      exact this.symm
    subst hh0
    have hds_len : ds.length + 1 = d.length := by
      have h1 := congrArg List.length hrev; simp only [List.length_reverse, List.length_cons, hdmon_len] at h1; exact h1.symm
    have hofBE : ofBE (.f1 :: ds) = dmon := by
      have heq : dmon = (.f1 :: ds).reverse := by have := congrArg List.reverse hrev; simpa using this
      change p4Norm (.f1 :: ds).reverse = dmon
      rw [← heq]; exact p4Norm_idem _
    refine ⟨c, ds, hc_ne, hds_len, ?_⟩
    rw [hofBE, ← hd]
    apply p4Norm_eq_of_coeff; intro i
    change p4Coeff (p4MulRaw dmon [c]) i = p4Coeff d i
    have hm1 : p4Coeff (p4MulRaw dmon [c]) i = p4Coeff (p4MulRaw [c] dmon) i := by
      have h0 := congrArg (fun p => p4Coeff p i) (p4Mul_comm dmon [c])
      rwa [p4Mul, p4Mul, p4Coeff_norm, p4Coeff_norm] at h0
    rw [hm1]
    simp only [p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
    have hz : p4Coeff [.f0] i = .f0 := by cases i <;> rfl
    rw [hz, f4Add_zero_right]
    change f4Mul c (p4Coeff (p4Scale (f4Inv c) d) i) = p4Coeff d i
    rw [p4Scale, p4Coeff_norm, p4Coeff_scaleRaw, ← f4Mul_assoc, f4Mul_inv hc_ne, f4Mul_one]

theorem phi13_no_factor_deg1to5_f4 (d q : Poly4) (hd : p4Norm d = d) (_hq : p4Norm q = q)
    (hd1 : 1 ≤ p4Deg d) (hd5 : p4Deg d ≤ 5) (hmul : p4Mul d q = phi13Poly) : False := by
  have hd_ne : d ≠ [] := by intro h; subst h; simp [p4Deg, p4Norm] at hd1
  rcases monic_of_nonzero hd hd_ne with ⟨c, ds, _, hds_len, hd_eq⟩
  have hdeg : p4Deg d = ds.length := by simp [p4Deg, hd]; omega
  rw [hdeg] at hd1 hd5
  have hmul' : p4Mul (ofBE (.f1 :: ds)) (p4Mul [c] q) = phi13Poly := by
    rw [← p4Mul_assoc]
    have hnorm : p4Mul (ofBE (.f1 :: ds)) [c] = d := hd_eq
    change p4Mul (p4Mul (ofBE (.f1 :: ds)) [c]) q = phi13Poly
    rw [hnorm, hmul]
  rcases phi13_no_monic_f4_1_to_4 with ⟨h1, h2, h3, h4⟩
  have h5 := phi13_no_monic_f4_5
  match hlen : ds.length with
  | 1 => exact monic_rem_nonzero_contradiction (allF4Lists_sound 1 _ h1 ds hlen) hmul'
  | 2 => exact monic_rem_nonzero_contradiction (allF4Lists_sound 2 _ h2 ds hlen) hmul'
  | 3 => exact monic_rem_nonzero_contradiction (allF4Lists_sound 3 _ h3 ds hlen) hmul'
  | 4 => exact monic_rem_nonzero_contradiction (allF4Lists_sound 4 _ h4 ds hlen) hmul'
  | 5 => exact monic_rem_nonzero_contradiction (allF4Lists_sound 5 _ h5 ds hlen) hmul'
  | 0 => omega
  | _ + 6 => omega

theorem phi13_irreducible_gf2 (d q : Poly4) (hd2 : isGF2Poly d = true) (hq2 : isGF2Poly q = true)
    (hd : p4Norm d = d) (hq : p4Norm q = q)
    (hd1 : 1 ≤ p4Deg d) (hq1 : 1 ≤ p4Deg q) (hmul : p4Mul d q = phi13Poly) : False := by
  have hd_ne : d ≠ [] := by intro h; subst h; simp [p4Deg, p4Norm] at hd1
  have hq_ne : q ≠ [] := by intro h; subst h; simp [p4Deg, p4Norm] at hq1
  have hlen := p4Mul_len_eq hd hq hd_ne hq_ne
  rw [hmul] at hlen
  have hphi_len : phi13Poly.length = 13 := rfl
  rw [hphi_len] at hlen
  have hd_deg : p4Deg d = d.length - 1 := by simp [p4Deg, hd]
  have hq_deg : p4Deg q = q.length - 1 := by simp [p4Deg, hq]
  have hsum : p4Deg d + p4Deg q = 12 := by omega
  have check_le6 : ∀ (u v : Poly4), isGF2Poly u = true → p4Norm u = u →
      1 ≤ p4Deg u → p4Deg u ≤ 6 → p4Mul u v = phi13Poly → False := by
    intro u v hu2 hu hu1 hu6 huv
    by_cases h5 : p4Deg u ≤ 5
    · exact phi13_no_factor_deg1to5_f4 u (p4Norm v) hu (p4Norm_idem v) hu1 h5 (by rw [p4Mul_norm_right, huv])
    · have hu_eq6 : p4Deg u = 6 := by omega
      have hu_ne : u ≠ [] := by intro h; subst h; simp [p4Deg, p4Norm] at hu1
      have hu_last : p4Coeff u (u.length - 1) = .f1 := by
        have hne0 := p4Norm_last_ne_zero hu hu_ne
        have hgf2 : ∀ (xs : Poly4) (i : Nat), isGF2Poly xs = true → p4Coeff xs i = .f0 ∨ p4Coeff xs i = .f1 := by
          intro xs i hxs
          induction xs generalizing i with
          | nil => left; rfl
          | cons a as ih =>
            simp only [isGF2Poly, List.all_cons, Bool.and_eq_true] at hxs
            cases i with
            | zero => cases a <;> simp_all [p4Coeff]
            | succ j => exact ih j hxs.2
        cases hgf2 u (u.length - 1) hu2 with
        | inl h0 => exact absurd h0 hne0
        | inr h1 => exact h1
      have hlen_u : u.length = 7 := by simp [p4Deg, hu] at hu_eq6; omega
      have hrev_ne : u.reverse ≠ [] := by intro h; have := congrArg List.length h; simp [hlen_u] at this
      cases hrev : u.reverse with
      | nil => exact absurd hrev hrev_ne
      | cons h0 ds =>
        have hh0 : h0 = .f1 := by
          have heq : u = (h0 :: ds).reverse := by have := congrArg List.reverse hrev; simpa using this
          have h1 : p4Coeff u (u.length - 1) = h0 := by
            rw [heq, p4Coeff_reverse_cons]
            have hds : ds.length = u.length - 1 := by
              have hl := congrArg List.length hrev; simp only [List.length_reverse, List.length_cons] at hl; omega
            rw [show (h0 :: ds).reverse.length - 1 = ds.length by simp [List.length_reverse]]
            simp only [Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
          rw [hu_last] at h1; exact h1.symm
        subst hh0
        have hds_len : ds.length = 6 := by
          have hl := congrArg List.length hrev; simp only [List.length_reverse, List.length_cons, hlen_u] at hl; omega
        have hofBE : ofBE (.f1 :: ds) = u := by
          have heq : u = (.f1 :: ds).reverse := by have := congrArg List.reverse hrev; simpa using this
          rw [ofBE, ← heq, hu]
        have hds2 : isGF2Poly ds = true := by
          have heq : u = ds.reverse ++ [.f1] := by have := congrArg List.reverse hrev; simpa using this
          rw [heq] at hu2
          have hall : ∀ (xs : List F4), isGF2Poly (xs ++ [.f1]) = true → isGF2Poly xs = true := by
            intro xs hxs; simp only [isGF2Poly, List.all_append, Bool.and_eq_true] at hxs; exact hxs.1
          have hr2 := hall ds.reverse hu2
          simp only [isGF2Poly, List.all_eq_true] at hr2 ⊢
          intro x hx; exact hr2 x (List.mem_reverse.mpr hx)
        exact monic_rem_nonzero_contradiction (allF2Lists_sound 6 _ phi13_no_monic_gf2_6 ds hds_len hds2) (by rw [hofBE, huv])
  by_cases hd6 : p4Deg d ≤ 6
  · exact check_le6 d q hd2 hd hd1 hd6 hmul
  · exact check_le6 q d hq2 hq hq1 (by omega) (by rw [p4Mul_comm, hmul])

theorem z13_cyclic_f4_divisor_deg (g h : Poly4) (hg : p4Norm g = g) (hh : p4Norm h = h)
    (hmul : p4Mul g h = x13Plus1Poly) :
    p4Deg g = 0 ∨ p4Deg g = 1 ∨ p4Deg g = 6 ∨ p4Deg g = 7 ∨ p4Deg g = 12 ∨ p4Deg g = 13 := by
  have hg_ne : g ≠ [] := by intro h0; subst h0; have : p4Mul [] h = [] := rfl; rw [this] at hmul; cases hmul
  have hh_ne : h ≠ [] := by intro h0; subst h0; rw [p4Mul_zero_right] at hmul; cases hmul
  have hev : f4Mul (p4Eval1 g) (p4Eval1 h) = .f0 := by rw [← p4Eval1_mul, hmul, p4Eval1_x13Plus1]
  have hlen_gh := p4Mul_len_eq hg hh hg_ne hh_ne
  rw [hmul] at hlen_gh
  have hx_len : x13Plus1Poly.length = 14 := rfl
  rw [hx_len] at hlen_gh
  have hg_deg : p4Deg g = g.length - 1 := by simp [p4Deg, hg]
  have hh_deg : p4Deg h = h.length - 1 := by simp [p4Deg, hh]
  have hg_l1 : 1 ≤ g.length := Nat.pos_of_ne_zero (fun h0 => hg_ne (List.eq_nil_of_length_eq_zero h0))
  have hh_l1 : 1 ≤ h.length := Nat.pos_of_ne_zero (fun h0 => hh_ne (List.eq_nil_of_length_eq_zero h0))
  have hsum : p4Deg g + p4Deg h = 13 := by omega
  cases f4Mul_eq_zero hev with
  | inl hevg =>
    rcases p4Div_xPlus1_of_eval1_zero g hevg with ⟨g', hg'⟩
    rw [hg] at hg'
    have hg'_norm : p4Mul xPlus1Poly (p4Norm g') = g := by rw [p4Mul_norm_right, hg']
    have hmul' : p4Mul xPlus1Poly (p4Mul (p4Norm g') h) = p4Mul xPlus1Poly phi13Poly := by
      rw [← p4Mul_assoc, hg'_norm, hmul, x13Plus1_eq]
    have hcancel_n := p4Mul_cancel_left (by decide : xPlus1Poly ≠ []) (by decide) hmul'
    have hcancel : p4Mul (p4Norm g') h = phi13Poly := by
      have hpn : p4Norm phi13Poly = phi13Poly := by decide
      have hpm : p4Norm (p4Mul (p4Norm g') h) = p4Mul (p4Norm g') h := p4Norm_idem _
      rw [hpm, hpn] at hcancel_n
      exact hcancel_n
    have hg'_ne : p4Norm g' ≠ [] := by
      intro h0; rw [h0, p4Mul_zero_right] at hg'_norm; exact hg_ne hg'_norm.symm
    have hlen_g' := p4Mul_len_eq (by decide : p4Norm xPlus1Poly = xPlus1Poly) (p4Norm_idem g') (by decide) hg'_ne
    rw [hg'_norm] at hlen_g'
    have hx1l : xPlus1Poly.length = 2 := rfl
    have hg'_l1 : 1 ≤ (p4Norm g').length := Nat.pos_of_ne_zero (fun h0 => hg'_ne (List.eq_nil_of_length_eq_zero h0))
    have hg'_deg : p4Deg (p4Norm g') + 1 = p4Deg g := by simp [p4Deg, p4Norm_idem, hg]; omega
    have hlen_phi := p4Mul_len_eq (p4Norm_idem g') hh hg'_ne hh_ne
    rw [hcancel] at hlen_phi
    have hsum_phi : p4Deg (p4Norm g') + p4Deg h = 12 := by
      have hpl : phi13Poly.length = 13 := rfl
      simp [p4Deg, p4Norm_idem, hh]; omega
    by_cases h0 : p4Deg (p4Norm g') = 0
    · right; left; omega
    · by_cases h5 : p4Deg (p4Norm g') ≤ 5
      · exact absurd hcancel (phi13_no_factor_deg1to5_f4 (p4Norm g') h (p4Norm_idem g') hh (by omega) h5)
      · by_cases h6 : p4Deg (p4Norm g') = 6
        · right; right; right; left; omega
        · by_cases h11 : p4Deg (p4Norm g') ≤ 11
          · exact absurd (by rw [p4Mul_comm, hcancel])
              (phi13_no_factor_deg1to5_f4 h (p4Norm g') hh (p4Norm_idem g') (by omega) (by omega))
          · right; right; right; right; right; omega
  | inr hevh =>
    rcases p4Div_xPlus1_of_eval1_zero h hevh with ⟨h', hh'⟩
    rw [hh] at hh'
    have hh'_norm : p4Mul xPlus1Poly (p4Norm h') = h := by rw [p4Mul_norm_right, hh']
    have hmul' : p4Mul xPlus1Poly (p4Mul g (p4Norm h')) = p4Mul xPlus1Poly phi13Poly := by
      rw [← p4Mul_assoc, p4Mul_comm xPlus1Poly g, p4Mul_assoc, hh'_norm, hmul, x13Plus1_eq]
    have hcancel_n := p4Mul_cancel_left (by decide : xPlus1Poly ≠ []) (by decide) hmul'
    have hcancel : p4Mul g (p4Norm h') = phi13Poly := by
      have hpn : p4Norm phi13Poly = phi13Poly := by decide
      have hpm : p4Norm (p4Mul g (p4Norm h')) = p4Mul g (p4Norm h') := p4Norm_idem _
      rw [hpm, hpn] at hcancel_n
      exact hcancel_n
    have hh'_ne : p4Norm h' ≠ [] := by
      intro h0; rw [h0, p4Mul_zero_right] at hh'_norm; exact hh_ne hh'_norm.symm
    have hlen_phi := p4Mul_len_eq hg (p4Norm_idem h') hg_ne hh'_ne
    rw [hcancel] at hlen_phi
    have hh'_l1 : 1 ≤ (p4Norm h').length := Nat.pos_of_ne_zero (fun h0 => hh'_ne (List.eq_nil_of_length_eq_zero h0))
    have hsum_phi : p4Deg g + p4Deg (p4Norm h') = 12 := by
      have hpl : phi13Poly.length = 13 := rfl
      simp [p4Deg, p4Norm_idem, hg]; omega
    by_cases h0 : p4Deg g = 0
    · left; exact h0
    · by_cases h5 : p4Deg g ≤ 5
      · exact absurd hcancel (phi13_no_factor_deg1to5_f4 g (p4Norm h') hg (p4Norm_idem h') (by omega) h5)
      · by_cases h6 : p4Deg g = 6
        · right; right; left; exact h6
        · by_cases h11 : p4Deg g ≤ 11
          · exact absurd (by rw [p4Mul_comm, hcancel])
              (phi13_no_factor_deg1to5_f4 (p4Norm h') g (p4Norm_idem h') hg (by omega) (by omega))
          · right; right; right; right; left; omega

-- Polynomial division & extended GCD in GF(2)[x] for Z_13-cyclic binary rank-8 impossibility
private def p4MonomialShift (k : Nat) (c : F4) (b : Poly4) : Poly4 :=
  List.replicate k .f0 ++ p4ScaleRaw c b

private theorem p4MonomialShift_eq (k : Nat) (c : F4) (b : Poly4) :
    p4Norm (p4MonomialShift k c b) = p4Mul (p4Monomial k c) b := by
  induction k with
  | zero =>
    apply p4Norm_eq_of_coeff; intro i
    simp only [p4MonomialShift, List.replicate_zero, List.nil_append, p4Monomial,
      p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
    have hz : p4Coeff [.f0] i = .f0 := by cases i <;> rfl
    rw [hz, f4Add_zero_right]
  | succ m ih =>
    apply p4Norm_eq_of_coeff; intro i
    simp only [p4MonomialShift, List.replicate_succ, List.cons_append, p4Monomial, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw, f4Mul_zero, f4Add_zero]
    cases i with
    | zero => rfl
    | succ j =>
      simp only [p4Coeff]
      have h0 := congrArg (fun p => p4Coeff p j) ih
      rwa [p4Coeff_norm, p4Mul, p4Coeff_norm] at h0

private theorem isGF2Poly_norm (p : Poly4) (h : isGF2Poly p = true) : isGF2Poly (p4Norm p) = true := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [isGF2Poly, List.all_cons, Bool.and_eq_true] at h
    have hcs := ih h.2
    simp only [p4Norm]
    cases h' : p4Norm cs with
    | nil => cases c <;> simp_all [isGF2Poly]
    | cons d ds => rw [h'] at hcs; simp_all [isGF2Poly]

private theorem isGF2Poly_add (a b : Poly4) (ha : isGF2Poly a = true) (hb : isGF2Poly b = true) :
    isGF2Poly (p4Add a b) = true := by
  apply isGF2Poly_norm
  induction a generalizing b with
  | nil => exact hb
  | cons x xs ih =>
    cases b with
    | nil => exact ha
    | cons y ys =>
      simp only [isGF2Poly, List.all_cons, Bool.and_eq_true] at ha hb
      simp only [p4AddRaw, isGF2Poly, List.all_cons, Bool.and_eq_true]
      exact ⟨by cases x <;> cases y <;> simp_all [f4Add], ih ys ha.2 hb.2⟩

private theorem isGF2Poly_scaleRaw (c : F4) (hc : c = .f0 ∨ c = .f1) (b : Poly4) (hb : isGF2Poly b = true) :
    isGF2Poly (p4ScaleRaw c b) = true := by
  induction b with
  | nil => rfl
  | cons y ys ih =>
    simp only [isGF2Poly, List.all_cons, Bool.and_eq_true] at hb
    simp only [p4ScaleRaw, List.map_cons, isGF2Poly, List.all_cons, Bool.and_eq_true]
    exact ⟨by cases hc with | inl h => subst h; simp [f4Mul_zero] | inr h => subst h; cases y <;> simp_all [f4Mul], ih hb.2⟩

private theorem isGF2Poly_mul (a b : Poly4) (ha : isGF2Poly a = true) (hb : isGF2Poly b = true) :
    isGF2Poly (p4Mul a b) = true := by
  apply isGF2Poly_norm
  have hraw : ∀ (u v : Poly4), isGF2Poly u = true → isGF2Poly v = true → isGF2Poly (p4AddRaw u v) = true := by
    intro u v hu hv
    induction u generalizing v with
    | nil => exact hv
    | cons u0 us ihu =>
      cases v with
      | nil => exact hu
      | cons v0 vs =>
        simp only [isGF2Poly, List.all_cons, Bool.and_eq_true] at hu hv
        simp only [p4AddRaw, isGF2Poly, List.all_cons, Bool.and_eq_true]
        exact ⟨by cases u0 <;> cases v0 <;> simp_all [f4Add], ihu vs hu.2 hv.2⟩
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [isGF2Poly, List.all_cons, Bool.and_eq_true] at ha
    have hx : x = .f0 ∨ x = .f1 := by cases x <;> simp_all
    exact hraw _ _ (isGF2Poly_scaleRaw x hx b hb) (by simp only [isGF2Poly, List.all_cons, Bool.and_eq_true]; exact ⟨rfl, ih ha.2⟩)

private theorem isGF2Poly_coeff {p : Poly4} (hp : isGF2Poly p = true) (i : Nat) :
    p4Coeff p i = .f0 ∨ p4Coeff p i = .f1 := by
  induction p generalizing i with
  | nil => left; rfl
  | cons a as ih =>
    simp only [isGF2Poly, List.all_cons, Bool.and_eq_true] at hp
    cases i with
    | zero => cases a <;> simp_all [p4Coeff]
    | succ j => exact ih hp.2 j

private theorem p4DivStep_len {a b : Poly4} (ha : p4Norm a = a) (hb : p4Norm b = b)
    (hb_ne : b ≠ []) (hle : b.length ≤ a.length) :
    let k := a.length - b.length
    let c := f4Mul (p4Coeff a (a.length - 1)) (f4Inv (p4Coeff b (b.length - 1)))
    (p4Add a (p4MonomialShift k c b)).length < a.length := by
  intro k c
  have ha_ne : a ≠ [] := by
    intro h; subst h; simp at hle; exact hb_ne hle
  have ha_len : a.length ≥ 1 := Nat.pos_of_ne_zero (fun h => ha_ne (List.eq_nil_of_length_eq_zero h))
  have hb_len : b.length ≥ 1 := Nat.pos_of_ne_zero (fun h => hb_ne (List.eq_nil_of_length_eq_zero h))
  have hlb := p4Norm_last_ne_zero hb hb_ne
  apply Nat.lt_of_le_of_lt (p4Len_le_of_coeff (p4Norm_idem _) (a.length - 1) _) (by omega)
  intro i hi
  change p4Coeff (p4Norm (p4AddRaw a (p4MonomialShift k c b))) i = .f0
  rw [p4Coeff_norm, p4Coeff_addRaw]
  have hms : ∀ (m : Nat) (q : Poly4) (r : Nat),
      p4Coeff (List.replicate m .f0 ++ q) r = if r < m then .f0 else p4Coeff q (r - m) := by
    intro m q r
    induction m generalizing r with
    | zero => simp
    | succ m' ihm =>
      cases r with
      | zero => simp [List.replicate_succ, p4Coeff]
      | succ r' =>
        simp only [List.replicate_succ, List.cons_append, p4Coeff]
        rw [ihm r']
        by_cases hlt : r' < m'
        · simp [hlt, show r' + 1 < m' + 1 by omega]
        · simp [hlt, show ¬ (r' + 1 < m' + 1) by omega, show r' + 1 - (m' + 1) = r' - m' by omega]
  rw [p4MonomialShift, hms k (p4ScaleRaw c b) i]
  have hik : ¬(i < k) := by omega
  simp only [hik, ↓reduceIte, p4Coeff_scaleRaw]
  by_cases heq : i = a.length - 1
  · subst heq
    rw [show a.length - 1 - k = b.length - 1 by omega]
    have hinv : f4Mul c (p4Coeff b (b.length - 1)) = p4Coeff a (a.length - 1) := by
      dsimp only [c]; rw [f4Mul_assoc, f4Mul_comm (f4Inv _), f4Mul_inv hlb, f4Mul_one_right]
    rw [hinv, f4Add_self]
  · have hgt : a.length ≤ i := by omega
    rw [p4Coeff_ge_len a i hgt, p4Coeff_ge_len b (i - k) (by omega), f4Mul_zero_right, f4Add_zero]

def p4DivModGo (fuel : Nat) (a b : Poly4) : Poly4 × Poly4 :=
  match fuel with
  | 0 => ([], p4Norm a)
  | fuel' + 1 =>
    let a' := p4Norm a
    let b' := p4Norm b
    if b' == [] then ([], a')
    else if a'.length < b'.length then ([], a')
    else
      let k := a'.length - b'.length
      let c := f4Mul (p4Coeff a' (a'.length - 1)) (f4Inv (p4Coeff b' (b'.length - 1)))
      let next := p4Add a' (p4MonomialShift k c b')
      let (q, r) := p4DivModGo fuel' next b'
      (p4Add q (p4Monomial k c), r)

def p4DivMod (a b : Poly4) : Poly4 × Poly4 := p4DivModGo (p4Norm a).length a b
def p4Mod13 (a : Poly4) : Poly4 := (p4DivMod a x13Plus1Poly).2

private theorem p4DivModGo_spec (fuel : Nat) (a b : Poly4) (hb : p4Norm b = b) (hb_ne : b ≠ [])
    (hfuel : (p4Norm a).length ≤ fuel) :
    let res := p4DivModGo fuel a b
    p4Norm res.1 = res.1 ∧ p4Norm res.2 = res.2 ∧
    p4Add (p4Mul b res.1) res.2 = p4Norm a ∧ res.2.length < b.length := by
  induction fuel generalizing a with
  | zero =>
    have hnil : p4Norm a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    have hlen : 0 < b.length := Nat.pos_of_ne_zero (fun h => hb_ne (List.eq_nil_of_length_eq_zero h))
    simp only [p4DivModGo, hnil]
    refine ⟨rfl, rfl, ?_, hlen⟩
    rw [p4Mul_zero_right, p4Add_zero]; rfl
  | succ f ih =>
    simp only [p4DivModGo, hb]
    have hbf : (b == []) = false := by cases b with | nil => exact absurd rfl hb_ne | cons _ _ => rfl
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : (p4Norm a).length < b.length
    · simp only [hlt, ↓reduceIte]
      refine ⟨rfl, p4Norm_idem a, ?_, trivial⟩
      rw [p4Mul_zero_right, p4Add_zero, p4Norm_idem]
    · simp only [hlt, ↓reduceIte]
      have hle : b.length ≤ (p4Norm a).length := Nat.not_lt.mp hlt
      have hstep := p4DivStep_len (p4Norm_idem a) hb hb_ne hle
      have hfuel' : (p4Norm (p4Add (p4Norm a) (p4MonomialShift ((p4Norm a).length - b.length)
          (f4Mul (p4Coeff (p4Norm a) ((p4Norm a).length - 1)) (f4Inv (p4Coeff b (b.length - 1)))) b))).length ≤ f := by
        have hid : p4Norm (p4Add (p4Norm a) (p4MonomialShift ((p4Norm a).length - b.length)
            (f4Mul (p4Coeff (p4Norm a) ((p4Norm a).length - 1)) (f4Inv (p4Coeff b (b.length - 1)))) b)) =
            p4Add (p4Norm a) (p4MonomialShift ((p4Norm a).length - b.length)
            (f4Mul (p4Coeff (p4Norm a) ((p4Norm a).length - 1)) (f4Inv (p4Coeff b (b.length - 1)))) b) := p4Norm_idem _
        rw [hid]; omega
      rcases ih _ hfuel' with ⟨_, hr, heq, hrlen⟩
      refine ⟨p4Norm_idem _, hr, ?_, hrlen⟩
      rw [p4Mul_add_right, p4Add_assoc, p4Add_comm (p4Mul b (p4Monomial _ _)) _, ← p4Add_assoc,
          heq, p4Add_norm_left]
      rw [p4Mul_comm b (p4Monomial _ _), ← p4MonomialShift_eq]
      rw [p4Add_norm_right, p4Add_assoc, p4Add_self, p4Add_zero_right, p4Norm_idem]

private theorem p4DivMod_spec (a b : Poly4) (hb : p4Norm b = b) (hb_ne : b ≠ []) :
    let res := p4DivMod a b
    p4Norm res.1 = res.1 ∧ p4Norm res.2 = res.2 ∧
    p4Add (p4Mul b res.1) res.2 = p4Norm a ∧ res.2.length < b.length :=
  p4DivModGo_spec (p4Norm a).length a b hb hb_ne (Nat.le_refl _)

private theorem p4DivModGo_gf2 (fuel : Nat) (a b : Poly4) (ha : isGF2Poly a = true) (hb : isGF2Poly b = true) :
    let res := p4DivModGo fuel a b
    isGF2Poly res.1 = true ∧ isGF2Poly res.2 = true := by
  have hmon : ∀ k c, (c = .f0 ∨ c = .f1) → isGF2Poly (p4Monomial k c) = true := by
    intro k c hc
    induction k with
    | zero => cases hc with | inl h => subst h; rfl | inr h => subst h; rfl
    | succ m ihm => simp only [p4Monomial, List.replicate_succ, List.cons_append, isGF2Poly, List.all_cons, Bool.and_eq_true]; exact ⟨rfl, ihm⟩
  have hms : ∀ k c bs, (c = .f0 ∨ c = .f1) → isGF2Poly bs = true → isGF2Poly (p4MonomialShift k c bs) = true := by
    intro k c bs hc hbs
    induction k with
    | zero => simp only [p4MonomialShift, List.replicate_zero, List.nil_append]; exact isGF2Poly_scaleRaw c hc bs hbs
    | succ m ihm => simp only [p4MonomialShift, List.replicate_succ, List.cons_append, isGF2Poly, List.all_cons, Bool.and_eq_true]; exact ⟨rfl, ihm⟩
  induction fuel generalizing a b with
  | zero => exact ⟨rfl, isGF2Poly_norm a ha⟩
  | succ f ih =>
    simp only [p4DivModGo]
    cases hb0 : (p4Norm b == [])
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact ⟨rfl, isGF2Poly_norm a ha⟩
      · have ha' := isGF2Poly_norm a ha
        have hb' := isGF2Poly_norm b hb
        have hc : f4Mul (p4Coeff (p4Norm a) ((p4Norm a).length - 1)) (f4Inv (p4Coeff (p4Norm b) ((p4Norm b).length - 1))) = .f0 ∨
            f4Mul (p4Coeff (p4Norm a) ((p4Norm a).length - 1)) (f4Inv (p4Coeff (p4Norm b) ((p4Norm b).length - 1))) = .f1 := by
          cases isGF2Poly_coeff ha' ((p4Norm a).length - 1) with
          | inl h0 => left; rw [h0, f4Mul_zero]
          | inr h1 =>
            cases isGF2Poly_coeff hb' ((p4Norm b).length - 1) with
            | inl h2 => left; rw [h2, f4Inv, f4Mul_zero_right]
            | inr h2 => right; rw [h1, h2]; rfl
        have hnext : isGF2Poly (p4Add (p4Norm a) (p4MonomialShift ((p4Norm a).length - (p4Norm b).length) _ (p4Norm b))) = true :=
          isGF2Poly_add _ _ ha' (hms _ _ _ hc hb')
        rcases ih _ (p4Norm b) hnext hb' with ⟨hq, hr⟩
        exact ⟨isGF2Poly_add _ _ hq (hmon _ _ hc), hr⟩
    · exact ⟨rfl, isGF2Poly_norm a ha⟩

private theorem p4DivMod_gf2 (a b : Poly4) (ha : isGF2Poly a = true) (hb : isGF2Poly b = true) :
    let res := p4DivMod a b
    isGF2Poly res.1 = true ∧ isGF2Poly res.2 = true :=
  p4DivModGo_gf2 (p4Norm a).length a b ha hb

private def p4GcdGo (fuel : Nat) (a b : Poly4) : Poly4 × Poly4 × Poly4 :=
  match fuel with
  | 0 => (p4Norm a, [.f1], [])
  | fuel' + 1 =>
    let a' := p4Norm a
    let b' := p4Norm b
    if b' == [] then (a', [.f1], [])
    else
      let (q, r) := p4DivMod a' b'
      let (g, s, t) := p4GcdGo fuel' b' r
      (g, t, p4Add s (p4Mul t q))

private def p4Gcd (a b : Poly4) : Poly4 × Poly4 × Poly4 := p4GcdGo (p4Norm b).length a b

private theorem p4GcdGo_spec (fuel : Nat) (a b : Poly4) (ha2 : isGF2Poly a = true) (hb2 : isGF2Poly b = true)
    (hfuel : (p4Norm b).length ≤ fuel) :
    let res := p4GcdGo fuel a b
    p4Norm res.1 = res.1 ∧ isGF2Poly res.1 = true ∧
    p4Add (p4Mul res.2.1 a) (p4Mul res.2.2 b) = res.1 ∧
    (∃ u, p4Mul res.1 u = p4Norm a) ∧ (∃ v, p4Mul res.1 v = p4Norm b) := by
  induction fuel generalizing a b with
  | zero =>
    have hb0 : p4Norm b = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    refine ⟨p4Norm_idem a, isGF2Poly_norm a ha2, ?_, ⟨[.f1], by simp only [p4GcdGo]; rw [p4Mul_one_right, p4Norm_idem]⟩, ⟨[], by simp only [p4GcdGo]; rw [p4Mul_zero_right, hb0]⟩⟩
    simp only [p4GcdGo]
    rw [p4Mul_comm [.f1] a, p4Mul_one_right, p4Mul_comm [] b, p4Mul_zero_right, p4Add_zero_right, p4Norm_idem]
  | succ f ih =>
    simp only [p4GcdGo]
    cases hb0 : (p4Norm b == [])
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hb_ne : p4Norm b ≠ [] := fun h => by rw [h] at hb0; cases hb0
      have hdm := p4DivMod_spec (p4Norm a) (p4Norm b) (p4Norm_idem b) hb_ne
      have hdm2 := p4DivMod_gf2 (p4Norm a) (p4Norm b) (isGF2Poly_norm a ha2) (isGF2Poly_norm b hb2)
      have hfuel' : (p4Norm (p4DivMod (p4Norm a) (p4Norm b)).2).length ≤ f := by
        rw [hdm.2.1]; exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hdm.2.2.2 hfuel)
      rcases ih (p4Norm b) (p4DivMod (p4Norm a) (p4Norm b)).2 (isGF2Poly_norm b hb2) hdm2.2 hfuel' with
        ⟨hgN, hg2, hbez, ⟨u, hu⟩, ⟨v, hv⟩⟩
      refine ⟨hgN, hg2, ?_, ?_, ?_⟩
      · have ha' : p4Norm a = p4Add (p4Mul (p4Norm b) (p4DivMod (p4Norm a) (p4Norm b)).1) (p4DivMod (p4Norm a) (p4Norm b)).2 := by
          rw [hdm.2.2.1, p4Norm_idem]
        let gcdRes := p4GcdGo f (p4Norm b) (p4DivMod (p4Norm a) (p4Norm b)).2
        change p4Add (p4Mul gcdRes.2.2 a) (p4Mul (p4Add gcdRes.2.1 (p4Mul gcdRes.2.2 (p4DivMod (p4Norm a) (p4Norm b)).1)) b) = gcdRes.1
        rw [← p4Mul_norm_right gcdRes.2.2 a]
        conv => lhs; arg 1; arg 2; rw [ha']
        rw [p4Mul_add_right, p4Add_mul_left, ← p4Mul_norm_right gcdRes.2.1 b, ← p4Mul_norm_right (p4Mul gcdRes.2.2 _) b]
        have hc1 : p4Mul gcdRes.2.2 (p4Mul (p4Norm b) (p4DivMod (p4Norm a) (p4Norm b)).1) =
            p4Mul (p4Mul gcdRes.2.2 (p4DivMod (p4Norm a) (p4Norm b)).1) (p4Norm b) := by
          rw [p4Mul_comm (p4Norm b) _, ← p4Mul_assoc]
        rw [hc1]
        rw [p4Add_comm (p4Mul (p4Mul gcdRes.2.2 _) (p4Norm b)) _, p4Add_assoc,
            ← p4Add_assoc (p4Mul (p4Mul gcdRes.2.2 _) (p4Norm b)) _ _,
            p4Add_comm (p4Mul (p4Mul gcdRes.2.2 _) (p4Norm b)) _,
            p4Add_assoc (p4Mul gcdRes.2.1 (p4Norm b)) _ _,
            p4Add_self, p4Add_zero_right, p4Add_norm_right, p4Add_comm _ (p4Mul gcdRes.2.1 (p4Norm b))]
        exact hbez
      · refine ⟨p4Add (p4Mul u (p4DivMod (p4Norm a) (p4Norm b)).1) v, ?_⟩
        rw [p4Mul_add_right, ← p4Mul_assoc, hu, p4Mul_norm_left, hv, hdm.2.1, hdm.2.2.1, p4Norm_idem]
      · exact ⟨u, by rw [hu, p4Norm_idem]⟩
    · have hb_nil : p4Norm b = [] := beq_iff_eq.mp hb0
      simp only [↓reduceIte]
      refine ⟨p4Norm_idem a, isGF2Poly_norm a ha2, ?_, ⟨[.f1], by rw [p4Mul_one_right, p4Norm_idem]⟩, ⟨[], by rw [p4Mul_zero_right, hb_nil]⟩⟩
      rw [p4Mul_comm [.f1] a, p4Mul_one_right, p4Mul_comm [] b, p4Mul_zero_right, p4Add_zero_right, p4Norm_idem]

private theorem p4DivMod_uniq {a b q1 r1 q2 r2 : Poly4} (hb : p4Norm b = b) (hb_ne : b ≠ [])
    (hq1 : p4Norm q1 = q1) (hr1 : p4Norm r1 = r1) (h1 : p4Add (p4Mul b q1) r1 = p4Norm a) (hl1 : r1.length < b.length)
    (hq2 : p4Norm q2 = q2) (hr2 : p4Norm r2 = r2) (h2 : p4Add (p4Mul b q2) r2 = p4Norm a) (hl2 : r2.length < b.length) :
    q1 = q2 ∧ r1 = r2 := by
  have hsum : p4Mul b (p4Add q1 q2) = p4Add r1 r2 := by
    have heq : p4Add (p4Mul b q1) r1 = p4Add (p4Mul b q2) r2 := by rw [h1, h2]
    have hadd := congrArg (fun z => p4Add z (p4Add (p4Mul b q2) r1)) heq
    rw [p4Mul_add_right]
    have hL : p4Add (p4Add (p4Mul b q1) r1) (p4Add (p4Mul b q2) r1) = p4Add (p4Mul b q1) (p4Mul b q2) := by
      rw [p4Add_assoc, ← p4Add_assoc r1 (p4Mul b q2) r1, p4Add_comm r1 (p4Mul b q2), p4Add_assoc (p4Mul b q2) r1 r1,
          p4Add_self, p4Add_zero_right, p4Add_norm_right]
    have hR : p4Add (p4Add (p4Mul b q2) r2) (p4Add (p4Mul b q2) r1) = p4Add r1 r2 := by
      rw [p4Add_comm (p4Mul b q2) r2, p4Add_assoc, ← p4Add_assoc (p4Mul b q2) (p4Mul b q2) r1, p4Add_self, p4Add_zero, p4Add_norm_right, p4Add_comm]
    rw [hL, hR] at hadd
    exact hadd
  have hq_eq : q1 = q2 := by
    by_cases hqq : q1 = q2
    · exact hqq
    · have hne' : p4Norm (p4Add q1 q2) ≠ [] := by
        intro h0
        have h0' : p4Add q1 q2 = [] := by rwa [p4Add, p4Norm_idem] at h0
        have := congrArg (fun z => p4Add z q2) h0'
        rw [p4Add_assoc, p4Add_self, p4Add_zero_right, p4Add_zero, hq1, hq2] at this
        exact hqq this
      have hlen := p4Mul_len_eq hb (p4Norm_idem (p4Add q1 q2)) hb_ne hne'
      rw [p4Mul_norm_right, hsum] at hlen
      have hrlen : (p4Add r1 r2).length < b.length := by
        have : (p4Add r1 r2).length ≤ max r1.length r2.length := by
          apply p4Len_le_of_coeff (p4Norm_idem _)
          intro i hi
          change p4Coeff (p4Norm (p4AddRaw r1 r2)) i = .f0
          rw [p4Coeff_norm, p4Coeff_addRaw]
          rw [p4Coeff_ge_len r1 i (by omega), p4Coeff_ge_len r2 i (by omega), f4Add_zero]
        omega
      have : 1 ≤ (p4Norm (p4Add q1 q2)).length :=
        Nat.pos_of_ne_zero (fun h => hne' (List.eq_nil_of_length_eq_zero h))
      omega
  subst hq_eq
  rw [p4Add_self, p4Mul_zero_right] at hsum
  have hr_eq : r1 = r2 := by
    have := congrArg (fun z => p4Add z r2) hsum.symm
    rw [p4Add_zero, p4Add_assoc, p4Add_self, p4Add_zero_right, hr1, hr2] at this
    exact this
  exact ⟨rfl, hr_eq⟩

private theorem p4Mod13_norm (a : Poly4) : p4Norm (p4Mod13 a) = p4Mod13 a := by
  have hxN : p4Norm x13Plus1Poly = x13Plus1Poly := by decide
  have hxNe : x13Plus1Poly ≠ [] := by decide
  exact (p4DivMod_spec a x13Plus1Poly hxN hxNe).2.1

private theorem p4Mod13_len (a : Poly4) : (p4Mod13 a).length < 14 := by
  have hxN : p4Norm x13Plus1Poly = x13Plus1Poly := by decide
  have hxNe : x13Plus1Poly ≠ [] := by decide
  have h1 := (p4DivMod_spec a x13Plus1Poly hxN hxNe).2.2.2
  have hxl : x13Plus1Poly.length = 14 := rfl
  change (p4DivMod a x13Plus1Poly).2.length < 14
  omega

private theorem p4Mod13_self {a : Poly4} (ha : p4Norm a = a) (hlen : a.length < 14) : p4Mod13 a = a := by
  have hxN : p4Norm x13Plus1Poly = x13Plus1Poly := by decide
  have hxNe : x13Plus1Poly ≠ [] := by decide
  have hsp := p4DivMod_spec a x13Plus1Poly hxN hxNe
  have h0 : p4Add (p4Mul x13Plus1Poly []) a = p4Norm a := by rw [p4Mul_zero_right, p4Add_zero]
  exact (p4DivMod_uniq hxN hxNe hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2 rfl ha h0 hlen).2

private theorem p4Mod13_add (a b : Poly4) : p4Mod13 (p4Add a b) = p4Add (p4Mod13 a) (p4Mod13 b) := by
  have hxN : p4Norm x13Plus1Poly = x13Plus1Poly := by decide
  have hxNe : x13Plus1Poly ≠ [] := by decide
  have h1 := p4DivMod_spec a x13Plus1Poly hxN hxNe
  have h2 := p4DivMod_spec b x13Plus1Poly hxN hxNe
  have h3 := p4DivMod_spec (p4Add a b) x13Plus1Poly hxN hxNe
  have hrlen : (p4Add (p4DivMod a x13Plus1Poly).2 (p4DivMod b x13Plus1Poly).2).length < x13Plus1Poly.length := by
    have : (p4Add (p4DivMod a x13Plus1Poly).2 (p4DivMod b x13Plus1Poly).2).length ≤
        max (p4DivMod a x13Plus1Poly).2.length (p4DivMod b x13Plus1Poly).2.length := by
      apply p4Len_le_of_coeff (p4Norm_idem _)
      intro i hi
      change p4Coeff (p4Norm (p4AddRaw (p4DivMod a x13Plus1Poly).2 (p4DivMod b x13Plus1Poly).2)) i = .f0
      rw [p4Coeff_norm, p4Coeff_addRaw, p4Coeff_ge_len _ i (by omega), p4Coeff_ge_len _ i (by omega), f4Add_zero]
    have h1l := h1.2.2.2; have h2l := h2.2.2.2; omega
  have heq : p4Add (p4Mul x13Plus1Poly (p4Add (p4DivMod a x13Plus1Poly).1 (p4DivMod b x13Plus1Poly).1))
      (p4Add (p4DivMod a x13Plus1Poly).2 (p4DivMod b x13Plus1Poly).2) = p4Norm (p4Add a b) := by
    rw [p4Mul_add_right, p4Add_assoc, p4Add_comm (p4Mul x13Plus1Poly (p4DivMod b x13Plus1Poly).1) _]
    rw [p4Add_assoc (p4DivMod a x13Plus1Poly).2 _ _, p4Add_comm (p4DivMod b x13Plus1Poly).2 _]
    rw [h2.2.2.1, ← p4Add_assoc, h1.2.2.1, p4Add_norm_left, p4Add_norm_right]
    exact (p4Norm_idem _).symm
  exact (p4DivMod_uniq hxN hxNe h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 (p4Norm_idem _) (p4Norm_idem _) heq hrlen).2

private theorem p4Mod13_mul_left (a b : Poly4) : p4Mod13 (p4Mul (p4Mod13 a) b) = p4Mod13 (p4Mul a b) := by
  have hxN : p4Norm x13Plus1Poly = x13Plus1Poly := by decide
  have hxNe : x13Plus1Poly ≠ [] := by decide
  have h1 := p4DivMod_spec a x13Plus1Poly hxN hxNe
  have h2 := p4DivMod_spec (p4Mul (p4Mod13 a) b) x13Plus1Poly hxN hxNe
  have h3 := p4DivMod_spec (p4Mul a b) x13Plus1Poly hxN hxNe
  have ha : p4Norm a = p4Add (p4Mul x13Plus1Poly (p4DivMod a x13Plus1Poly).1) (p4Mod13 a) := h1.2.2.1.symm
  have heq : p4Add (p4Mul x13Plus1Poly (p4Add (p4DivMod (p4Mul (p4Mod13 a) b) x13Plus1Poly).1 (p4Mul (p4DivMod a x13Plus1Poly).1 b)))
      (p4DivMod (p4Mul (p4Mod13 a) b) x13Plus1Poly).2 = p4Norm (p4Mul a b) := by
    rw [p4Mul_add_right, p4Add_assoc, p4Add_comm (p4Mul x13Plus1Poly (p4Mul _ b)) _, ← p4Add_assoc]
    rw [h2.2.2.1, p4Add_norm_left, ← p4Mul_assoc, p4Mul_comm (p4Mod13 a) b, p4Mul_comm (p4Mul _ _) b]
    rw [← p4Mul_add_right, p4Add_comm (p4Mod13 a) _, ← ha, p4Mul_norm_right, p4Mul_comm b a, p4Mul, p4Norm_idem]
  exact (p4DivMod_uniq hxN hxNe h3.1 h3.2.1 h3.2.2.1 h3.2.2.2 (p4Norm_idem _) h2.2.1 heq h2.2.2.2).2.symm

private theorem phi13_euclid_gf2 (d r : Poly4) (_hd2 : isGF2Poly d = true) (hr2 : isGF2Poly r = true)
    (hd : p4Norm d = d) (hr : p4Norm r = r) (hd_ne : d ≠ []) (hr_ne : r ≠ [])
    (hd_lt : d.length < 13) (hr_lt : r.length < 13)
    (hdvd : ∃ k, p4Mul phi13Poly k = p4Mul d r) : False := by
  have hphi2 : isGF2Poly phi13Poly = true := by decide
  have hphiN : p4Norm phi13Poly = phi13Poly := by decide
  rcases p4GcdGo_spec (p4Norm r).length phi13Poly r hphi2 hr2 (Nat.le_refl _) with
    ⟨hgN, hg2, hbez, ⟨_, _⟩, ⟨v, hv⟩⟩
  rw [hr] at hgN hg2 hbez hv
  have hg_ne : (p4GcdGo r.length phi13Poly r).1 ≠ [] := by
    intro h0; rw [h0] at hv; exact hr_ne hv.symm
  have hv_ne : p4Norm v ≠ [] := by
    intro h0; rw [← p4Mul_norm_right, h0, p4Mul_zero_right] at hv; exact hr_ne hv.symm
  have hlen_v := p4Mul_len_eq hgN (p4Norm_idem v) hg_ne hv_ne
  rw [p4Mul_norm_right, hv] at hlen_v
  have hv_len : 1 ≤ (p4Norm v).length :=
    Nat.pos_of_ne_zero (fun h => hv_ne (List.eq_nil_of_length_eq_zero h))
  have hg_len : (p4GcdGo r.length phi13Poly r).1.length < 13 := by omega
  let dm := p4DivMod phi13Poly (p4GcdGo r.length phi13Poly r).1
  have hdm := p4DivMod_spec phi13Poly _ hgN hg_ne
  have hdm2 := p4DivMod_gf2 phi13Poly _ hphi2 hg2
  rcases p4GcdGo_spec (p4Norm r).length phi13Poly r hphi2 hr2 (Nat.le_refl _) with
    ⟨_, _, _, ⟨u, hu⟩, _⟩
  rw [hphiN, hr] at hu
  have h0 : p4Add (p4Mul (p4GcdGo r.length phi13Poly r).1 (p4Norm u)) [] = p4Norm phi13Poly := by
    rw [p4Add_zero_right, p4Mul_norm_right, hu, hphiN]
  have hdm_uniq := p4DivMod_uniq hgN hg_ne hdm.1 hdm.2.1 hdm.2.2.1 hdm.2.2.2 (p4Norm_idem u) rfl h0 (by
    exact Nat.pos_of_ne_zero (fun h => hg_ne (List.eq_nil_of_length_eq_zero h)))
  have hgu : p4Mul (p4GcdGo r.length phi13Poly r).1 dm.1 = phi13Poly := by
    have h1 := hdm.2.2.1
    rw [hdm_uniq.2, p4Add_zero_right, hphiN] at h1
    have hnm : p4Norm (p4Mul (p4GcdGo r.length phi13Poly r).1 dm.1) = p4Mul (p4GcdGo r.length phi13Poly r).1 dm.1 := p4Norm_idem _
    rw [hnm] at h1
    exact h1
  have hg_deg : p4Deg (p4GcdGo r.length phi13Poly r).1 = 0 := by
    by_cases h0 : p4Deg (p4GcdGo r.length phi13Poly r).1 = 0
    · exact h0
    · have hpos : 1 ≤ p4Deg (p4GcdGo r.length phi13Poly r).1 := Nat.pos_of_ne_zero h0
      have hu_ne : dm.1 ≠ [] := by
        intro hnil; rw [hnil, p4Mul_zero_right] at hgu; exact absurd hgu.symm (by decide)
      have hlen_u := (p4Mul_len_eq hgN hdm.1 hg_ne hu_ne).2
      rw [hgu] at hlen_u
      have hpl : phi13Poly.length = 13 := rfl
      have hg_l : 1 ≤ (p4GcdGo r.length phi13Poly r).1.length :=
        Nat.pos_of_ne_zero (fun h => hg_ne (List.eq_nil_of_length_eq_zero h))
      have hu_deg : 1 ≤ p4Deg dm.1 := by
        dsimp only [dm]; simp only [p4Deg, hdm.1]; omega
      exact absurd hgu (phi13_irreducible_gf2 _ dm.1 hg2 hdm2.1 hgN hdm.1 hpos hu_deg)
  have hg_len1 : (p4GcdGo r.length phi13Poly r).1.length = 1 := by
    have hg_l : 1 ≤ (p4GcdGo r.length phi13Poly r).1.length :=
      Nat.pos_of_ne_zero (fun h => hg_ne (List.eq_nil_of_length_eq_zero h))
    simp only [p4Deg, hgN] at hg_deg; omega
  have hg_eq1 : (p4GcdGo r.length phi13Poly r).1 = [.f1] := by
    cases hgc : (p4GcdGo r.length phi13Poly r).1 with
    | nil => exact absurd hgc hg_ne
    | cons c cs =>
      have hcs : cs = [] := by
        rw [hgc, List.length_cons] at hg_len1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hcs
      have hc1 : c = .f1 := by
        have hg2' : isGF2Poly (p4GcdGo r.length phi13Poly r).1 = true := hg2
        rw [hgc] at hg2'
        cases isGF2Poly_coeff hg2' 0 with
        | inl h0 =>
          have hgN' : p4Norm (p4GcdGo r.length phi13Poly r).1 = (p4GcdGo r.length phi13Poly r).1 := hgN
          rw [hgc] at hgN'
          have hln := p4Norm_last_ne_zero hgN' (by simp)
          simp [p4Coeff] at hln; exact absurd h0 hln
        | inr h1 => exact h1
      subst hc1; rfl
  rw [hg_eq1] at hbez
  rcases hdvd with ⟨k, hk⟩
  have hmul_d : p4Add (p4Mul d (p4Mul (p4GcdGo r.length phi13Poly r).2.1 phi13Poly))
      (p4Mul d (p4Mul (p4GcdGo r.length phi13Poly r).2.2 r)) = d := by
    rw [← p4Mul_add_right, hbez, p4Mul_one_right, hd]
  have hrew : p4Mul d (p4Mul (p4GcdGo r.length phi13Poly r).2.2 r) =
      p4Mul phi13Poly (p4Mul (p4GcdGo r.length phi13Poly r).2.2 k) := by
    rw [← p4Mul_assoc, p4Mul_comm d _, p4Mul_assoc, ← hk, p4Mul_comm (p4GcdGo _ _ _).2.2 _, p4Mul_assoc, p4Mul_comm k _]
  have hrew1 : p4Mul d (p4Mul (p4GcdGo r.length phi13Poly r).2.1 phi13Poly) =
      p4Mul phi13Poly (p4Mul d (p4GcdGo r.length phi13Poly r).2.1) := by
    rw [p4Mul_comm _ phi13Poly, ← p4Mul_assoc, p4Mul_comm d _, p4Mul_assoc]
  rw [hrew1, hrew, ← p4Mul_add_right] at hmul_d
  have hfac_ne : p4Norm (p4Add (p4Mul d (p4GcdGo r.length phi13Poly r).2.1)
      (p4Mul (p4GcdGo r.length phi13Poly r).2.2 k)) ≠ [] := by
    intro h0; rw [← p4Mul_norm_right, h0, p4Mul_zero_right] at hmul_d; exact hd_ne hmul_d.symm
  have hlen_d := p4Mul_len_eq hphiN (p4Norm_idem _) (by decide) hfac_ne
  rw [p4Mul_norm_right, hmul_d] at hlen_d
  have hfac_l : 1 ≤ (p4Norm (p4Add (p4Mul d (p4GcdGo r.length phi13Poly r).2.1)
      (p4Mul (p4GcdGo r.length phi13Poly r).2.2 k))).length :=
    Nat.pos_of_ne_zero (fun h => hfac_ne (List.eq_nil_of_length_eq_zero h))
  have hpl : phi13Poly.length = 13 := rfl
  omega

private theorem nodup_length_le {α : Type} [DecidableEq α] (xs ys : List α) (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    have ha : a ∈ ys := hsub a (by simp)
    have hnd' := (List.nodup_cons.mp hnd).2
    have hna := (List.nodup_cons.mp hnd).1
    have ih' := ih (ys.erase a) hnd' (fun x hx => by
      have hxys : x ∈ ys := hsub x (by simp [hx])
      exact (List.mem_erase_of_ne (fun h => hna (by rw [← h]; exact hx))).mpr hxys)
    have hlen : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
    have hpos : 1 ≤ ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private def gf2PolysUpTo : Nat → List Poly4
  | 0 => [[]]
  | k + 1 =>
    let prev := gf2PolysUpTo k
    prev.map (fun p => p4Norm (.f0 :: p)) ++ prev.map (fun p => .f1 :: p)

private theorem gf2PolysUpTo_spec (k : Nat) :
    (gf2PolysUpTo k).length = 2 ^ k ∧
    (gf2PolysUpTo k).Nodup ∧
    (∀ p ∈ gf2PolysUpTo k, isGF2Poly p = true ∧ p4Norm p = p ∧ p.length ≤ k) := by
  induction k with
  | zero =>
    refine ⟨rfl, by simp [gf2PolysUpTo], ?_⟩
    intro p hp; simp only [gf2PolysUpTo, List.mem_singleton] at hp; subst hp; exact ⟨rfl, rfl, Nat.zero_le _⟩
  | succ m ih =>
    rcases ih with ⟨hlen, hnd, hmem⟩
    have hinj0 : ∀ p q, p4Norm p = p → p4Norm q = q → p4Norm (.f0 :: p) = p4Norm (.f0 :: q) → p = q := by
      intro p q hp hq heq
      apply p4Norm_eq_of_coeff |> fun f => by
        rw [← hp, ← hq]; apply f; intro i
        have := congrArg (fun x => p4Coeff x (i + 1)) heq
        rwa [p4Coeff_norm, p4Coeff_norm] at this
    have hnd0 : ((gf2PolysUpTo m).map (fun p => p4Norm (.f0 :: p))).Nodup := by
      clear hlen
      suffices h : ∀ xs : List Poly4, xs.Nodup → (∀ p ∈ xs, p4Norm p = p) → (xs.map (fun p => p4Norm (.f0 :: p))).Nodup from
        h (gf2PolysUpTo m) hnd (fun p hp => (hmem p hp).2.1)
      intro xs hxs hnx
      induction xs with
      | nil => simp
      | cons a as iha =>
        have hnd' := List.nodup_cons.mp hxs
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, iha hnd'.2 (fun p hp => hnx p (by simp [hp]))⟩
        rintro ⟨b, hb, heq⟩
        have hab := hinj0 b a (hnx b (by simp [hb])) (hnx a (by simp)) heq
        subst hab; exact hnd'.1 hb
    have hnd1 : ((gf2PolysUpTo m).map (fun p => .f1 :: p)).Nodup := by
      suffices h : ∀ xs : List Poly4, xs.Nodup → (xs.map (fun p => .f1 :: p)).Nodup from h _ hnd
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a as iha =>
        have hnd' := List.nodup_cons.mp hxs
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, iha hnd'.2⟩
        rintro ⟨b, hb, heq⟩; cases heq; exact hnd'.1 hb
    have hdisj : ∀ x ∈ (gf2PolysUpTo m).map (fun p => p4Norm (.f0 :: p)),
        x ∉ (gf2PolysUpTo m).map (fun p => .f1 :: p) := by
      intro x hx0 hx1
      simp only [List.mem_map] at hx0 hx1
      rcases hx0 with ⟨p, _, hp0⟩
      rcases hx1 with ⟨q, _, hq1⟩
      rw [← hq1] at hp0
      simp only [p4Norm] at hp0
      cases hnp : p4Norm p with
      | nil => rw [hnp] at hp0; cases hp0
      | cons d ds => rw [hnp] at hp0; cases hp0
    refine ⟨?_, ?_, ?_⟩
    · simp only [gf2PolysUpTo, List.length_append, List.length_map, hlen, Nat.pow_succ]; omega
    · exact List.nodup_append.mpr ⟨hnd0, hnd1, fun x hx0 y hy1 heq => hdisj x hx0 (heq ▸ hy1)⟩
    · intro p hp
      simp only [gf2PolysUpTo, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · rcases hmem q hq with ⟨hq2, hqN, hql⟩
        have h2 : isGF2Poly (p4Norm (.f0 :: q)) = true :=
          isGF2Poly_norm _ (by simp only [isGF2Poly, List.all_cons, Bool.and_eq_true]; exact ⟨rfl, hq2⟩)
        have hlen' : (p4Norm (.f0 :: q)).length ≤ m + 1 := by
          simp only [p4Norm]; rw [hqN]
          cases q with | nil => simp | cons _ _ => simp at hql ⊢; omega
        exact ⟨h2, p4Norm_idem _, hlen'⟩
      · rcases hmem q hq with ⟨hq2, hqN, hql⟩
        have h2 : isGF2Poly (.f1 :: q) = true := by
          simp only [isGF2Poly, List.all_cons, Bool.and_eq_true]; exact ⟨rfl, hq2⟩
        have hN : p4Norm (.f1 :: q) = .f1 :: q := by
          simp only [p4Norm]; rw [hqN]; cases q <;> rfl
        exact ⟨h2, hN, by simp; omega⟩

private theorem p4Mod13_mul_right (a b : Poly4) : p4Mod13 (p4Mul a (p4Mod13 b)) = p4Mod13 (p4Mul a b) := by
  rw [p4Mul_comm a (p4Mod13 b), p4Mod13_mul_left, p4Mul_comm b a]

private theorem p4Mod13_gf2 (a : Poly4) (ha : isGF2Poly a = true) : isGF2Poly (p4Mod13 a) = true :=
  (p4DivMod_gf2 a x13Plus1Poly ha (by decide)).2

private theorem p4Mul_cons_eq (c : F4) (cs a : Poly4) :
    p4Mul (c :: cs) a = p4Add (p4Scale c a) (p4Mul xPoly (p4Mul cs a)) := by
  apply p4Norm_eq_of_coeff; intro i
  rw [p4Coeff_addRaw, p4Scale, p4Coeff_norm]
  simp only [p4MulRaw, p4Coeff_addRaw]
  congr 1
  rw [p4Mul, p4Coeff_norm]
  simp only [xPoly, p4MulRaw, p4Coeff_addRaw, p4Coeff_scaleRaw]
  cases i with
  | zero => simp [p4Coeff, f4Mul_zero, f4Add_zero]
  | succ j =>
    simp only [p4Coeff, p4Mul, p4Coeff_norm]
    rw [f4Mul_zero, f4Add_zero, p4Coeff_addRaw, p4Coeff_scaleRaw, f4Mul_one, p4Coeff_norm]
    have hz : p4Coeff [.f0] j = .f0 := by cases j <;> rfl
    rw [hz, f4Add_zero_right]

theorem z13_cyclic_binary_rank8_impossible (L : List (Poly4 × Poly4))
    (hNodup : L.Nodup) (hLen : L.length = 256)
    (hMem : ∀ v ∈ L, isGF2Poly v.1 = true ∧ isGF2Poly v.2 = true ∧ p4Norm v.1 = v.1 ∧ p4Norm v.2 = v.2 ∧ v.1.length < 14 ∧ v.2.length < 14)
    (hZero : ([], []) ∈ L)
    (hAdd : ∀ u ∈ L, ∀ v ∈ L, (p4Add u.1 v.1, p4Add u.2 v.2) ∈ L)
    (hShift : ∀ u ∈ L, (p4Mod13 (p4Mul xPoly u.1), p4Mod13 (p4Mul xPoly u.2)) ∈ L) : False := by
  have hmul_mem : ∀ p : Poly4, isGF2Poly p = true → ∀ u ∈ L, (p4Mod13 (p4Mul p u.1), p4Mod13 (p4Mul p u.2)) ∈ L := by
    intro p hp u hu
    rcases hMem u hu with ⟨_, _, hu1N, hu2N, hu1l, hu2l⟩
    induction p with
    | nil =>
      have h01 : p4Mod13 (p4Mul [] u.1) = [] := by
        change p4Mod13 [] = []; exact p4Mod13_self rfl (by decide)
      have h02 : p4Mod13 (p4Mul [] u.2) = [] := by
        change p4Mod13 [] = []; exact p4Mod13_self rfl (by decide)
      rw [h01, h02]; exact hZero
    | cons c cs ih =>
      simp only [isGF2Poly, List.all_cons, Bool.and_eq_true] at hp
      have ih' := ih hp.2
      have hxs := hShift _ ih'
      have hcs1 : p4Mod13 (p4Mul (c :: cs) u.1) =
          p4Add (p4Mod13 (p4Scale c u.1)) (p4Mod13 (p4Mul xPoly (p4Mod13 (p4Mul cs u.1)))) := by
        rw [p4Mul_cons_eq, p4Mod13_add, p4Mod13_mul_right]
      have hcs2 : p4Mod13 (p4Mul (c :: cs) u.2) =
          p4Add (p4Mod13 (p4Scale c u.2)) (p4Mod13 (p4Mul xPoly (p4Mod13 (p4Mul cs u.2)))) := by
        rw [p4Mul_cons_eq, p4Mod13_add, p4Mod13_mul_right]
      rw [hcs1, hcs2]
      have hc01 : c = .f0 ∨ c = .f1 := by cases c <;> simp_all
      cases hc01 with
      | inl h0 =>
        subst h0
        have hs1 : p4Scale .f0 u.1 = [] := by
          change p4Norm (p4ScaleRaw .f0 u.1) = p4Norm []
          apply p4Norm_eq_of_coeff; intro i; rw [p4Coeff_scaleRaw, f4Mul_zero]; rfl
        have hs2 : p4Scale .f0 u.2 = [] := by
          change p4Norm (p4ScaleRaw .f0 u.2) = p4Norm []
          apply p4Norm_eq_of_coeff; intro i; rw [p4Coeff_scaleRaw, f4Mul_zero]; rfl
        have hm0 : p4Mod13 [] = [] := p4Mod13_self rfl (by decide)
        rw [hs1, hs2, hm0, p4Add_zero, p4Add_zero, p4Mod13_norm, p4Mod13_norm]
        exact hxs
      | inr h1 =>
        subst h1
        have hs1 : p4Scale .f1 u.1 = u.1 := by
          change p4Norm (p4ScaleRaw .f1 u.1) = u.1
          conv => rhs; rw [← hu1N]
          apply p4Norm_eq_of_coeff; intro i; rw [p4Coeff_scaleRaw, f4Mul_one]
        have hs2 : p4Scale .f1 u.2 = u.2 := by
          change p4Norm (p4ScaleRaw .f1 u.2) = u.2
          conv => rhs; rw [← hu2N]
          apply p4Norm_eq_of_coeff; intro i; rw [p4Coeff_scaleRaw, f4Mul_one]
        rw [hs1, hs2, p4Mod13_self hu1N hu1l, p4Mod13_self hu2N hu2l]
        exact hAdd u hu _ hxs
  let e1 : Poly4 := p4Add [.f1] phi13Poly
  have he1_gf2 : isGF2Poly e1 = true := by decide
  have hphi_x : p4Mod13 (p4Mul xPoly phi13Poly) = phi13Poly := by decide
  have hphi_m : ∀ a : Poly4, isGF2Poly a = true →
      p4Mod13 (p4Mul a phi13Poly) = [] ∨ p4Mod13 (p4Mul a phi13Poly) = phi13Poly := by
    intro a ha
    induction a with
    | nil => left; exact p4Mod13_self rfl (by decide)
    | cons c cs ih =>
      simp only [isGF2Poly, List.all_cons, Bool.and_eq_true] at ha
      have hstep : p4Mod13 (p4Mul xPoly (p4Mul cs phi13Poly)) = p4Mod13 (p4Mul cs phi13Poly) := by
        rw [p4Mul_comm xPoly (p4Mul cs phi13Poly), p4Mul_assoc, p4Mul_comm phi13Poly xPoly,
            ← p4Mod13_mul_right cs (p4Mul xPoly phi13Poly), hphi_x]
      rw [p4Mul_cons_eq, p4Mod13_add, hstep]
      rcases ih ha.2 with h0 | hp
      · rw [h0, p4Add_zero_right, p4Mod13_norm]
        have hc01 : c = .f0 ∨ c = .f1 := by cases c <;> simp_all
        cases hc01 with
        | inl h => subst h; left; have : p4Scale .f0 phi13Poly = [] := by decide
                   rw [this]; exact p4Mod13_self rfl (by decide)
        | inr h => subst h; right; have : p4Scale .f1 phi13Poly = phi13Poly := by decide
                   rw [this]; exact p4Mod13_self (by decide) (by decide)
      · rw [hp]
        have hc01 : c = .f0 ∨ c = .f1 := by cases c <;> simp_all
        cases hc01 with
        | inl h => subst h; right; have : p4Scale .f0 phi13Poly = [] := by decide
                   rw [this, p4Mod13_self rfl (by decide), p4Add_zero]; decide
        | inr h => subst h; left; have : p4Scale .f1 phi13Poly = phi13Poly := by decide
                   rw [this, p4Mod13_self (by decide) (by decide), p4Add_self]
  by_cases hzero_e1 : ∀ u ∈ L, p4Mod13 (p4Mul e1 u.1) = [] ∧ p4Mod13 (p4Mul e1 u.2) = []
  · let small : List (Poly4 × Poly4) := [([], []), (phi13Poly, []), ([], phi13Poly), (phi13Poly, phi13Poly)]
    have hsub : ∀ u ∈ L, u ∈ small := by
      intro u hu
      rcases hMem u hu with ⟨hu1g, hu2g, hu1N, hu2N, hu1l, hu2l⟩
      have he := hzero_e1 u hu
      have h1 : u.1 = p4Mod13 (p4Mul u.1 phi13Poly) := by
        have hsum : p4Add phi13Poly e1 = [.f1] := by decide
        have ha : u.1 = p4Mod13 (p4Mul [.f1] u.1) := by
          rw [p4Mul_comm, p4Mul_one_right, hu1N, p4Mod13_self hu1N hu1l]
        conv => lhs; rw [ha]
        rw [← hsum, p4Add_mul_left, p4Mod13_add, he.1, p4Add_zero_right, p4Mod13_norm, p4Mul_comm]
      have h2 : u.2 = p4Mod13 (p4Mul u.2 phi13Poly) := by
        have hsum : p4Add phi13Poly e1 = [.f1] := by decide
        have ha : u.2 = p4Mod13 (p4Mul [.f1] u.2) := by
          rw [p4Mul_comm, p4Mul_one_right, hu2N, p4Mod13_self hu2N hu2l]
        conv => lhs; rw [ha]
        rw [← hsum, p4Add_mul_left, p4Mod13_add, he.2, p4Add_zero_right, p4Mod13_norm, p4Mul_comm]
      rcases hphi_m u.1 hu1g with ha0 | ha1 <;> rcases hphi_m u.2 hu2g with hb0 | hb1
      · rw [ha0] at h1; rw [hb0] at h2; cases u; simp only at h1 h2; subst h1; subst h2; simp [small]
      · rw [ha0] at h1; rw [hb1] at h2; cases u; simp only at h1 h2; subst h1; subst h2; simp [small]
      · rw [ha1] at h1; rw [hb0] at h2; cases u; simp only at h1 h2; subst h1; subst h2; simp [small]
      · rw [ha1] at h1; rw [hb1] at h2; cases u; simp only at h1 h2; subst h1; subst h2; simp [small]
    have hle := nodup_length_le L small hNodup hsub
    have hsl : small.length = 4 := rfl
    omega
  · have hex : ∃ u ∈ L, p4Mod13 (p4Mul e1 u.1) ≠ [] ∨ p4Mod13 (p4Mul e1 u.2) ≠ [] := by
      by_cases hnone : ∃ u ∈ L, p4Mod13 (p4Mul e1 u.1) ≠ [] ∨ p4Mod13 (p4Mul e1 u.2) ≠ []
      · exact hnone
      · apply False.elim (hzero_e1 _)
        intro u hu
        by_cases h1 : p4Mod13 (p4Mul e1 u.1) = []
        · by_cases h2 : p4Mod13 (p4Mul e1 u.2) = []
          · exact ⟨h1, h2⟩
          · exact absurd ⟨u, hu, Or.inr h2⟩ hnone
        · exact absurd ⟨u, hu, Or.inl h1⟩ hnone
    rcases hex with ⟨u, hu, hne⟩
    let w : Poly4 × Poly4 := (p4Mod13 (p4Mul e1 u.1), p4Mod13 (p4Mul e1 u.2))
    have hw_mem : w ∈ L := hmul_mem e1 he1_gf2 u hu
    rcases hMem w hw_mem with ⟨hw1g, hw2g, hw1N, hw2N, hw1l, hw2l⟩
    have hxN : p4Norm x13Plus1Poly = x13Plus1Poly := by decide
    have hxNe : x13Plus1Poly ≠ [] := by decide
    have he1_ev : p4Eval1 e1 = .f0 := by decide
    have factor_xPlus1 : ∀ (a x : Poly4), isGF2Poly x = true → p4Norm x = x → x ≠ [] → x.length < 14 →
        x = p4Mod13 (p4Mul e1 a) →
        ∃ r : Poly4, isGF2Poly r = true ∧ p4Norm r = r ∧ r ≠ [] ∧ r.length < 13 ∧ p4Mul xPlus1Poly r = x := by
      intro a x hxg hxN' hxne hxl hxdef
      have hdm := p4DivMod_spec (p4Mul e1 a) x13Plus1Poly hxN hxNe
      have hev_x : p4Eval1 x = .f0 := by
        have hmod : (p4DivMod (p4Mul e1 a) x13Plus1Poly).2 = x := hxdef.symm
        have h0 := congrArg p4Eval1 hdm.2.2.1
        rw [hmod, p4Eval1_norm, p4Eval1_mul, he1_ev, f4Mul_zero] at h0
        have h1 : p4Eval1 (p4Add (p4Mul x13Plus1Poly (p4DivMod (p4Mul e1 a) x13Plus1Poly).1) x) =
            f4Add (p4Eval1 (p4Mul x13Plus1Poly (p4DivMod (p4Mul e1 a) x13Plus1Poly).1)) (p4Eval1 x) := by
          rw [p4Add, p4Eval1_norm, p4Eval1_addRaw]
        rw [h1, p4Eval1_mul, p4Eval1_x13Plus1, f4Mul_zero, f4Add_zero] at h0
        exact h0
      have hx1N : p4Norm xPlus1Poly = xPlus1Poly := by decide
      have hx1Ne : xPlus1Poly ≠ [] := by decide
      have hx12 : isGF2Poly xPlus1Poly = true := by decide
      have hdm1 := p4DivMod_spec x xPlus1Poly hx1N hx1Ne
      have hdm1g := p4DivMod_gf2 x xPlus1Poly hxg hx12
      have hrem_len : (p4DivMod x xPlus1Poly).2.length < 2 := hdm1.2.2.2
      have hrem_ev : p4Eval1 (p4DivMod x xPlus1Poly).2 = .f0 := by
        have h0 := congrArg p4Eval1 hdm1.2.2.1
        rw [p4Eval1_norm, hev_x, p4Add, p4Eval1_norm, p4Eval1_addRaw, p4Eval1_mul,
            (by decide : p4Eval1 xPlus1Poly = .f0), f4Mul_zero, f4Add_zero] at h0
        exact h0
      have hrem_nil : (p4DivMod x xPlus1Poly).2 = [] := by
        cases hr : (p4DivMod x xPlus1Poly).2 with
        | nil => rfl
        | cons c cs =>
          have hcs : cs = [] := by
            rw [hr, List.length_cons] at hrem_len
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hcs
          rw [hr] at hrem_ev
          simp only [p4Eval1, f4Add_zero_right] at hrem_ev
          subst hrem_ev
          have hrN := hdm1.2.1
          rw [hr] at hrN; cases hrN
      have hreq : p4Mul xPlus1Poly (p4DivMod x xPlus1Poly).1 = x := by
        have h1 := hdm1.2.2.1
        rw [hrem_nil, p4Add_zero_right, hxN'] at h1
        have hnm : p4Norm (p4Mul xPlus1Poly (p4DivMod x xPlus1Poly).1) = p4Mul xPlus1Poly (p4DivMod x xPlus1Poly).1 := p4Norm_idem _
        rw [hnm] at h1
        exact h1
      have hrne : (p4DivMod x xPlus1Poly).1 ≠ [] := by
        intro h0; rw [h0, p4Mul_zero_right] at hreq; exact hxne hreq.symm
      have hlen_r := p4Mul_len_eq hx1N hdm1.1 hx1Ne hrne
      rw [hreq] at hlen_r
      have hx1l : xPlus1Poly.length = 2 := rfl
      refine ⟨(p4DivMod x xPlus1Poly).1, hdm1g.1, hdm1.1, hrne, by omega, hreq⟩
    -- Map gf2PolysUpTo 12 into L and prove injectivity
    let P12 := gf2PolysUpTo 12
    have hP12 := gf2PolysUpTo_spec 12
    let f : Poly4 → Poly4 × Poly4 := fun p => (p4Mod13 (p4Mul p w.1), p4Mod13 (p4Mul p w.2))
    have hinj : ∀ p1 ∈ P12, ∀ p2 ∈ P12, f p1 = f p2 → p1 = p2 := by
      intro p1 hp1 p2 hp2 hfeq
      rcases hP12.2.2 p1 hp1 with ⟨hp1g, hp1N, hp1l⟩
      rcases hP12.2.2 p2 hp2 with ⟨hp2g, hp2N, hp2l⟩
      let d := p4Add p1 p2
      have hd_g : isGF2Poly d = true := isGF2Poly_add p1 p2 hp1g hp2g
      have hd_N : p4Norm d = d := p4Norm_idem _
      have hd_lt : d.length < 13 := by
        have hdl : d.length ≤ max p1.length p2.length := by
          apply p4Len_le_of_coeff hd_N
          intro i hi; dsimp only [d]; rw [p4Add, p4Coeff_norm, p4Coeff_addRaw, p4Coeff_ge_len p1 i (by omega), p4Coeff_ge_len p2 i (by omega), f4Add_zero]
        omega
      apply Classical.byContradiction
      intro hne_p
      have hd_ne : d ≠ [] := by
        intro h0
        have := congrArg (fun z => p4Add z p2) h0
        rw [p4Add_assoc, p4Add_self, p4Add_zero_right, p4Add_zero, hp1N, hp2N] at this
        exact hne_p this
      have hf1 : p4Mod13 (p4Mul d w.1) = [] := by
        dsimp only [d]; rw [p4Add_mul_left, p4Mod13_add]
        have h1 := congrArg Prod.fst hfeq; dsimp only [f] at h1
        rw [h1, p4Add_self]
      have hf2 : p4Mod13 (p4Mul d w.2) = [] := by
        dsimp only [d]; rw [p4Add_mul_left, p4Mod13_add]
        have h2 := congrArg Prod.snd hfeq; dsimp only [f] at h2
        rw [h2, p4Add_self]
      have run_euclid : ∀ (a x : Poly4), isGF2Poly x = true → p4Norm x = x → x ≠ [] → x.length < 14 →
          x = p4Mod13 (p4Mul e1 a) → p4Mod13 (p4Mul d x) = [] → False := by
        intro a x hxg hxN' hxne hxl hxdef hmod0
        rcases factor_xPlus1 a x hxg hxN' hxne hxl hxdef with ⟨r, hr2, hrN, hrne, hrl, hrx⟩
        have hdm := p4DivMod_spec (p4Mul d x) x13Plus1Poly hxN hxNe
        change (p4DivMod (p4Mul d x) x13Plus1Poly).2 = [] at hmod0
        have heq1 : p4Mul x13Plus1Poly (p4DivMod (p4Mul d x) x13Plus1Poly).1 = p4Mul d x := by
          have h1 := hdm.2.2.1
          rw [hmod0, p4Add_zero_right] at h1
          have hL : p4Norm (p4Mul x13Plus1Poly (p4DivMod (p4Mul d x) x13Plus1Poly).1) =
              p4Mul x13Plus1Poly (p4DivMod (p4Mul d x) x13Plus1Poly).1 := p4Norm_idem _
          have hR : p4Norm (p4Mul d x) = p4Mul d x := p4Norm_idem _
          rw [hL, hR] at h1
          exact h1
        have heq2 : p4Mul xPlus1Poly (p4Mul phi13Poly (p4DivMod (p4Mul d x) x13Plus1Poly).1) =
            p4Mul xPlus1Poly (p4Mul d r) := by
          rw [← p4Mul_assoc, x13Plus1_eq, heq1, ← hrx, ← p4Mul_assoc, p4Mul_comm d xPlus1Poly, p4Mul_assoc]
        have hcancel := p4Mul_cancel_left (by decide : xPlus1Poly ≠ []) (by decide) heq2
        have hmul_c : p4Mul phi13Poly (p4DivMod (p4Mul d x) x13Plus1Poly).1 = p4Mul d r := by
          have h1 : p4Norm (p4Mul phi13Poly (p4DivMod (p4Mul d x) x13Plus1Poly).1) =
              p4Mul phi13Poly (p4DivMod (p4Mul d x) x13Plus1Poly).1 := by rw [p4Mul, p4Norm_idem]
          have h2 : p4Norm (p4Mul d r) = p4Mul d r := by rw [p4Mul, p4Norm_idem]
          rw [← h1, ← h2]; exact hcancel
        exact phi13_euclid_gf2 d r hd_g hr2 hd_N hrN hd_ne hrne hd_lt hrl ⟨_, hmul_c⟩
      rcases hne with hne1 | hne2
      · exact run_euclid u.1 w.1 hw1g hw1N hne1 hw1l rfl hf1
      · exact run_euclid u.2 w.2 hw2g hw2N hne2 hw2l rfl hf2
    have hmap_nd : (P12.map f).Nodup := by
      clear hP12 hLen hNodup hZero hAdd hShift
      suffices h : ∀ xs : List Poly4, xs.Nodup → (∀ p ∈ xs, p ∈ P12) → (xs.map f).Nodup from
        h P12 (gf2PolysUpTo_spec 12).2.1 (fun _ hp => hp)
      intro xs hxs hsub
      induction xs with
      | nil => simp
      | cons a as iha =>
        have hnd' := List.nodup_cons.mp hxs
        simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, iha hnd'.2 (fun p hp => hsub p (by simp [hp]))⟩
        rintro ⟨b, hb, hfb⟩
        have hab := hinj b (hsub b (by simp [hb])) a (hsub a (by simp)) hfb
        subst hab; exact hnd'.1 hb
    have hmap_sub : ∀ v ∈ P12.map f, v ∈ L := by
      intro v hv
      simp only [List.mem_map] at hv
      rcases hv with ⟨p, hp, rfl⟩
      exact hmul_mem p (hP12.2.2 p hp).1 w hw_mem
    have hle := nodup_length_le (P12.map f) L hmap_nd hmap_sub
    rw [List.length_map, hP12.1, hLen] at hle
    have hpow : 2 ^ 12 = 4096 := by decide
    omega

theorem qecc_13_5_4_z13_cyclic_impossible :
    (∀ g h : Poly4, p4Norm g = g → p4Norm h = h → p4Mul g h = x13Plus1Poly → p4Deg g ≠ 9) ∧
    (∀ d q : Poly4, isGF2Poly d = true → isGF2Poly q = true →
      p4Norm d = d → p4Norm q = q → 1 ≤ p4Deg d → 1 ≤ p4Deg q → p4Mul d q ≠ phi13Poly) ∧
    (∀ L : List (Poly4 × Poly4),
      L.Nodup → L.length = 256 →
      (∀ v ∈ L, isGF2Poly v.1 = true ∧ isGF2Poly v.2 = true ∧ p4Norm v.1 = v.1 ∧ p4Norm v.2 = v.2 ∧ v.1.length < 14 ∧ v.2.length < 14) →
      ([], []) ∈ L →
      (∀ u ∈ L, ∀ v ∈ L, (p4Add u.1 v.1, p4Add u.2 v.2) ∈ L) →
      (∀ u ∈ L, (p4Mod13 (p4Mul xPoly u.1), p4Mod13 (p4Mul xPoly u.2)) ∈ L) → False) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g h hg hh hmul hdeg
    rcases z13_cyclic_f4_divisor_deg g h hg hh hmul with h0 | h1 | h6 | h7 | h12 | h13 <;> omega
  · exact phi13_irreducible_gf2
  · exact z13_cyclic_binary_rank8_impossible

/-! ## Section 4: All 9 CSS Splits MacWilliams Farkas Impossibility & `PG(3, 2)` Cap Bound (`[[13, 5, 4]]`) -/

private def binomNat (n k : Nat) : Nat :=
  if k > n then 0
  else (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1

def kraw2_13 (k x : Nat) : Int :=
  (List.range (k + 1)).foldl (fun acc j =>
    let term : Int := Int.ofNat (binomNat x j * binomNat (13 - x) (k - j))
    if j % 2 == 0 then acc + term else acc - term) 0

private def sumRangeInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => sumRangeInt m f + f m

private def sum1to13 (f : Nat → Int) : Int :=
  sumRangeInt 13 fun i => f (i + 1)

private theorem sum1to13_add (f g : Nat → Int) :
    sum1to13 (fun i => f i + g i) = sum1to13 f + sum1to13 g := by
  unfold sum1to13
  suffices h : ∀ m (a b : Nat → Int), sumRangeInt m (fun i => a i + b i) = sumRangeInt m a + sumRangeInt m b from
    h 13 _ _
  intro m a b
  induction m with
  | zero => simp [sumRangeInt]
  | succ k ih => simp only [sumRangeInt, ih]; omega

private theorem sum1to13_mul_left (c : Int) (f : Nat → Int) :
    sum1to13 (fun i => c * f i) = c * sum1to13 f := by
  unfold sum1to13
  suffices h : ∀ m (a : Nat → Int), sumRangeInt m (fun i => c * a i) = c * sumRangeInt m a from
    h 13 _
  intro m a
  induction m with
  | zero => simp [sumRangeInt]
  | succ k ih => simp only [sumRangeInt, ih, Int.mul_add]

private theorem sum1to13_swap (F : Nat → Nat → Int) :
    sum1to13 (fun w => sum1to13 (fun j => F w j)) =
    sum1to13 (fun j => sum1to13 (fun w => F w j)) := by
  unfold sum1to13
  suffices h : ∀ n m (G : Nat → Nat → Int),
      sumRangeInt n (fun w => sumRangeInt m (fun j => G w j)) =
      sumRangeInt m (fun j => sumRangeInt n (fun w => G w j)) from
    h 13 13 _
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

private theorem sum1to13_nonpos {f g : Nat → Int}
    (hf : ∀ i, 1 ≤ i → i ≤ 13 → f i ≥ 0)
    (hg : ∀ i, 1 ≤ i → i ≤ 13 → g i ≤ 0) :
    sum1to13 (fun i => g i * f i) ≤ 0 := by
  unfold sum1to13
  suffices h : ∀ m, m ≤ 13 → sumRangeInt m (fun i => g (i + 1) * f (i + 1)) ≤ 0 from
    h 13 (Nat.le_refl 13)
  intro m hm
  induction m with
  | zero => simp [sumRangeInt]
  | succ k ih =>
    simp only [sumRangeInt]
    have ih' := ih (Nat.le_trans (Nat.le_succ k) hm)
    have hfk : f (k + 1) ≥ 0 := hf (k + 1) (by omega) hm
    have hgk : g (k + 1) ≤ 0 := hg (k + 1) (by omega) hm
    have hterm : g (k + 1) * f (k + 1) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hgk hfk
    omega

private theorem sum1to13_ge_rhs {f coeff rhs : Nat → Int}
    (hf : ∀ w, 1 ≤ w → w ≤ 13 → f w ≥ rhs w)
    (heq : ∀ w, 1 ≤ w → w ≤ 3 → f w = rhs w)
    (hpos : ∀ w, 4 ≤ w → w ≤ 13 → coeff w ≥ 0) :
    sum1to13 (fun w => coeff w * f w) ≥ sum1to13 (fun w => coeff w * rhs w) := by
  unfold sum1to13
  suffices h : ∀ m, m ≤ 13 →
      sumRangeInt m (fun i => coeff (i + 1) * f (i + 1)) ≥
      sumRangeInt m (fun i => coeff (i + 1) * rhs (i + 1)) from
    h 13 (Nat.le_refl 13)
  intro m hm
  induction m with
  | zero => simp [sumRangeInt]
  | succ k ih =>
    simp only [sumRangeInt]
    have ih' := ih (Nat.le_trans (Nat.le_succ k) hm)
    have hterm : coeff (k + 1) * f (k + 1) ≥ coeff (k + 1) * rhs (k + 1) := by
      by_cases hle3 : k + 1 ≤ 3
      · rw [heq (k + 1) (by omega) hle3]; exact Int.le_refl _
      · have h4 : 4 ≤ k + 1 := by omega
        have hc := hpos (k + 1) h4 hm
        have hf' := hf (k + 1) (by omega) hm
        have hdiff : 0 ≤ coeff (k + 1) * (f (k + 1) - rhs (k + 1)) :=
          Int.mul_nonneg hc (by omega)
        have hd : coeff (k + 1) * (f (k + 1) - rhs (k + 1)) =
            coeff (k + 1) * f (k + 1) - coeff (k + 1) * rhs (k + 1) := Int.mul_sub _ _ _
        omega
    omega

private def kraw13Mat : List (List Int) := [
  [11, 9, 7, 5, 3, 1, -1, -3, -5, -7, -9, -11, -13],
  [54, 34, 18, 6, -2, -6, -6, -2, 6, 18, 34, 54, 78],
  [154, 66, 14, -10, -14, -6, 6, 14, 10, -14, -66, -154, -286],
  [275, 55, -25, -29, -5, 15, 15, -5, -29, -25, 55, 275, 715],
  [297, -33, -63, -9, 25, 15, -15, -25, 9, 63, 33, -297, -1287],
  [132, -132, -36, 36, 20, -20, -20, 20, 36, -36, -132, 132, 1716],
  [-132, -132, 36, 36, -20, -20, 20, 20, -36, -36, 132, 132, -1716],
  [-297, -33, 63, -9, -25, 15, 15, -25, -9, 63, -33, -297, 1287],
  [-275, 55, 25, -29, 5, 15, -15, -5, 29, -25, -55, 275, -715],
  [-154, 66, -14, -10, 14, -6, -6, 14, -10, -14, 66, -154, 286],
  [-54, 34, -18, 6, 2, -6, 6, -2, -6, 18, -34, 54, -78],
  [-11, 9, -7, 5, -3, 1, 1, -3, 5, -7, 9, -11, 13],
  [-1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]
]

private def get13 (m : List Int) (i : Nat) : Int :=
  match m[i - 1]? with | some v => v | none => 0

private def getKraw13 (w j : Nat) : Int :=
  match kraw13Mat[w - 1]? with
  | some row => get13 row j
  | none => 0

private theorem getKraw13_eq :
    allFinN 13 (fun wi => allFinN 13 fun ji =>
      getKraw13 (wi.val + 1) (ji.val + 1) == kraw2_13 (wi.val + 1) (ji.val + 1)) = true := by
  decide

private theorem getKraw13_val {w j : Nat} (hw1 : 1 ≤ w) (hw2 : w ≤ 13) (hj1 : 1 ≤ j) (hj2 : j ≤ 13) :
    getKraw13 w j = kraw2_13 w j := by
  have h1 := allFinN_sound 13 _ getKraw13_eq ⟨w - 1, by omega⟩
  have h2 := allFinN_sound 13 _ h1 ⟨j - 1, by omega⟩
  have hw' : w - 1 + 1 = w := by omega
  have hj' : j - 1 + 1 = j := by omega
  simp only [hw', hj', beq_iff_eq] at h2
  exact h2

def checkCssFarkasDual13 (rX rZ : Nat) (aX aZ : Int) (u v : List Int) : Bool :=
  (u.length == 13) && (v.length == 13) &&
  (allFinN 10 fun k => (get13 u (k.val + 4) ≥ 0) && (get13 v (k.val + 4) ≥ 0)) &&
  (allFinN 13 fun ji =>
    let j := ji.val + 1
    let cX := aX + sum1to13 (fun w => get13 v w * getKraw13 w j) - Int.ofNat (2 ^ rZ) * get13 u j
    let cZ := aZ + sum1to13 (fun w => get13 u w * getKraw13 w j) - Int.ofNat (2 ^ rX) * get13 v j
    (cX ≤ 0) && (cZ ≤ 0)) &&
  (Int.ofNat (2 ^ rX - 1) * aX + Int.ofNat (2 ^ rZ - 1) * aZ -
    sum1to13 (fun w => (get13 u w + get13 v w) * Int.ofNat (binomNat 13 w)) > 0)

theorem css13_macwilliams_farkas_unsat (rX rZ : Nat) (aX aZ : Int) (u v : List Int)
    (hcert : checkCssFarkasDual13 rX rZ aX aZ u v = true)
    (CX CZ : Nat → Int)
    (hNonnegX : ∀ w, 1 ≤ w → w ≤ 13 → CX w ≥ 0)
    (hNonnegZ : ∀ w, 1 ≤ w → w ≤ 13 → CZ w ≥ 0)
    (hSumX : sum1to13 CX = Int.ofNat (2 ^ rX - 1))
    (hSumZ : sum1to13 CZ = Int.ofNat (2 ^ rZ - 1))
    (hMacX : ∀ w, 1 ≤ w → w ≤ 13 →
      sum1to13 (fun j => kraw2_13 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w ≥ -Int.ofNat (binomNat 13 w))
    (hMacXeq : ∀ w, 1 ≤ w → w ≤ 3 →
      sum1to13 (fun j => kraw2_13 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w = -Int.ofNat (binomNat 13 w))
    (hMacZ : ∀ w, 1 ≤ w → w ≤ 13 →
      sum1to13 (fun j => kraw2_13 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w ≥ -Int.ofNat (binomNat 13 w))
    (hMacZeq : ∀ w, 1 ≤ w → w ≤ 3 →
      sum1to13 (fun j => kraw2_13 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w = -Int.ofNat (binomNat 13 w)) :
    False := by
  unfold checkCssFarkasDual13 at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨_, _⟩, huv⟩, hc⟩, hrhs⟩
  have hupos : ∀ w, 4 ≤ w → w ≤ 13 → get13 u w ≥ 0 := by
    intro w hw1 hw2
    have hk := allFinN_sound 10 _ huv ⟨w - 4, by omega⟩
    have hw' : w - 4 + 4 = w := by omega
    simp only [hw', Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.1
  have hvpos : ∀ w, 4 ≤ w → w ≤ 13 → get13 v w ≥ 0 := by
    intro w hw1 hw2
    have hk := allFinN_sound 10 _ huv ⟨w - 4, by omega⟩
    have hw' : w - 4 + 4 = w := by omega
    simp only [hw', Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.2
  have hcX : ∀ j, 1 ≤ j → j ≤ 13 →
      aX + sum1to13 (fun w => get13 v w * kraw2_13 w j) - Int.ofNat (2 ^ rZ) * get13 u j ≤ 0 := by
    intro j hj1 hj2
    have hk := allFinN_sound 13 _ hc ⟨j - 1, by omega⟩
    have hj' : j - 1 + 1 = j := by omega
    simp only [hj', Bool.and_eq_true, decide_eq_true_eq] at hk
    have hkeq : sum1to13 (fun w => get13 v w * getKraw13 w j) =
        sum1to13 (fun w => get13 v w * kraw2_13 w j) := by
      unfold sum1to13
      suffices hs : ∀ m, m ≤ 13 → sumRangeInt m (fun i => get13 v (i + 1) * getKraw13 (i + 1) j) =
          sumRangeInt m (fun i => get13 v (i + 1) * kraw2_13 (i + 1) j) from hs 13 (Nat.le_refl 13)
      intro m hm
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRangeInt, ih (Nat.le_trans (Nat.le_succ k) hm),
          getKraw13_val (by omega) hm hj1 hj2]
    rw [← hkeq]; exact hk.1
  have hcZ : ∀ j, 1 ≤ j → j ≤ 13 →
      aZ + sum1to13 (fun w => get13 u w * kraw2_13 w j) - Int.ofNat (2 ^ rX) * get13 v j ≤ 0 := by
    intro j hj1 hj2
    have hk := allFinN_sound 13 _ hc ⟨j - 1, by omega⟩
    have hj' : j - 1 + 1 = j := by omega
    simp only [hj', Bool.and_eq_true, decide_eq_true_eq] at hk
    have hkeq : sum1to13 (fun w => get13 u w * getKraw13 w j) =
        sum1to13 (fun w => get13 u w * kraw2_13 w j) := by
      unfold sum1to13
      suffices hs : ∀ m, m ≤ 13 → sumRangeInt m (fun i => get13 u (i + 1) * getKraw13 (i + 1) j) =
          sumRangeInt m (fun i => get13 u (i + 1) * kraw2_13 (i + 1) j) from hs 13 (Nat.le_refl 13)
      intro m hm
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRangeInt, ih (Nat.le_trans (Nat.le_succ k) hm),
          getKraw13_val (by omega) hm hj1 hj2]
    rw [← hkeq]; exact hk.2
  have h1 := sum1to13_nonpos hNonnegX hcX
  have h2 := sum1to13_nonpos hNonnegZ hcZ
  have hlbX := sum1to13_ge_rhs hMacX hMacXeq hupos
  have hlbZ := sum1to13_ge_rhs hMacZ hMacZeq hvpos
  have hIdX : sum1to13 (fun j =>
      (aX + sum1to13 (fun w => get13 v w * kraw2_13 w j) - Int.ofNat (2 ^ rZ) * get13 u j) * CX j) =
      aX * sum1to13 CX +
      sum1to13 (fun w => get13 v w * sum1to13 (fun j => kraw2_13 w j * CX j)) -
      sum1to13 (fun w => get13 u w * (Int.ofNat (2 ^ rZ) * CX w)) := by
    have hsplit1 : sum1to13 (fun j =>
        (aX + sum1to13 (fun w => get13 v w * kraw2_13 w j) - Int.ofNat (2 ^ rZ) * get13 u j) * CX j) =
        sum1to13 (fun j => aX * CX j) +
        sum1to13 (fun j => sum1to13 (fun w => get13 v w * kraw2_13 w j) * CX j) +
        sum1to13 (fun j => -(Int.ofNat (2 ^ rZ) * get13 u j * CX j)) := by
      rw [← sum1to13_add, ← sum1to13_add]
      congr 1; funext j; rw [Int.sub_mul, Int.add_mul]; omega
    have hsub1 : sum1to13 (fun j => -(Int.ofNat (2 ^ rZ) * get13 u j * CX j)) =
        -sum1to13 (fun w => get13 u w * (Int.ofNat (2 ^ rZ) * CX w)) := by
      have hfn : (fun j => -(Int.ofNat (2 ^ rZ) * get13 u j * CX j)) =
          (fun w => (-1 : Int) * (get13 u w * (Int.ofNat (2 ^ rZ) * CX w))) := by
        funext j
        have hc : Int.ofNat (2 ^ rZ) * get13 u j = get13 u j * Int.ofNat (2 ^ rZ) := Int.mul_comm _ _
        have hn : (-1 : Int) * (get13 u j * (Int.ofNat (2 ^ rZ) * CX j)) =
            -(get13 u j * (Int.ofNat (2 ^ rZ) * CX j)) := by rw [Int.neg_mul, Int.one_mul]
        rw [hn, ← Int.mul_assoc, ← hc]
      rw [hfn, sum1to13_mul_left]; omega
    have hmid1 : sum1to13 (fun j => sum1to13 (fun w => get13 v w * kraw2_13 w j) * CX j) =
        sum1to13 (fun w => get13 v w * sum1to13 (fun j => kraw2_13 w j * CX j)) := by
      have hL : (fun j => sum1to13 (fun w => get13 v w * kraw2_13 w j) * CX j) =
          (fun j => sum1to13 (fun w => get13 v w * (kraw2_13 w j * CX j))) := by
        funext j
        rw [Int.mul_comm _ (CX j), ← sum1to13_mul_left (CX j)]
        congr 1; funext w; rw [Int.mul_comm (CX j), Int.mul_assoc]
      rw [hL, sum1to13_swap]
      congr 1; funext w; rw [← sum1to13_mul_left (get13 v w)]
    rw [hsplit1, sum1to13_mul_left, hmid1, hsub1]; omega
  have hIdZ : sum1to13 (fun j =>
      (aZ + sum1to13 (fun w => get13 u w * kraw2_13 w j) - Int.ofNat (2 ^ rX) * get13 v j) * CZ j) =
      aZ * sum1to13 CZ +
      sum1to13 (fun w => get13 u w * sum1to13 (fun j => kraw2_13 w j * CZ j)) -
      sum1to13 (fun w => get13 v w * (Int.ofNat (2 ^ rX) * CZ w)) := by
    have hsplit2 : sum1to13 (fun j =>
        (aZ + sum1to13 (fun w => get13 u w * kraw2_13 w j) - Int.ofNat (2 ^ rX) * get13 v j) * CZ j) =
        sum1to13 (fun j => aZ * CZ j) +
        sum1to13 (fun j => sum1to13 (fun w => get13 u w * kraw2_13 w j) * CZ j) +
        sum1to13 (fun j => -(Int.ofNat (2 ^ rX) * get13 v j * CZ j)) := by
      rw [← sum1to13_add, ← sum1to13_add]
      congr 1; funext j; rw [Int.sub_mul, Int.add_mul]; omega
    have hsub2 : sum1to13 (fun j => -(Int.ofNat (2 ^ rX) * get13 v j * CZ j)) =
        -sum1to13 (fun w => get13 v w * (Int.ofNat (2 ^ rX) * CZ w)) := by
      have hfn : (fun j => -(Int.ofNat (2 ^ rX) * get13 v j * CZ j)) =
          (fun w => (-1 : Int) * (get13 v w * (Int.ofNat (2 ^ rX) * CZ w))) := by
        funext j
        have hc : Int.ofNat (2 ^ rX) * get13 v j = get13 v j * Int.ofNat (2 ^ rX) := Int.mul_comm _ _
        have hn : (-1 : Int) * (get13 v j * (Int.ofNat (2 ^ rX) * CZ j)) =
            -(get13 v j * (Int.ofNat (2 ^ rX) * CZ j)) := by rw [Int.neg_mul, Int.one_mul]
        rw [hn, ← Int.mul_assoc, ← hc]
      rw [hfn, sum1to13_mul_left]; omega
    have hmid2 : sum1to13 (fun j => sum1to13 (fun w => get13 u w * kraw2_13 w j) * CZ j) =
        sum1to13 (fun w => get13 u w * sum1to13 (fun j => kraw2_13 w j * CZ j)) := by
      have hL : (fun j => sum1to13 (fun w => get13 u w * kraw2_13 w j) * CZ j) =
          (fun j => sum1to13 (fun w => get13 u w * (kraw2_13 w j * CZ j))) := by
        funext j
        rw [Int.mul_comm _ (CZ j), ← sum1to13_mul_left (CZ j)]
        congr 1; funext w; rw [Int.mul_comm (CZ j), Int.mul_assoc]
      rw [hL, sum1to13_swap]
      congr 1; funext w; rw [← sum1to13_mul_left (get13 u w)]
    rw [hsplit2, sum1to13_mul_left, hmid2, hsub2]; omega
  have hcomb : sum1to13 (fun w => get13 u w * (sum1to13 (fun j => kraw2_13 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w)) +
      sum1to13 (fun w => get13 v w * (sum1to13 (fun j => kraw2_13 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w)) ≥
      sum1to13 (fun w => get13 u w * -Int.ofNat (binomNat 13 w)) +
      sum1to13 (fun w => get13 v w * -Int.ofNat (binomNat 13 w)) := by omega
  have hrewU : sum1to13 (fun w => get13 u w * (sum1to13 (fun j => kraw2_13 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w)) =
      sum1to13 (fun w => get13 u w * sum1to13 (fun j => kraw2_13 w j * CZ j)) -
      sum1to13 (fun w => get13 u w * (Int.ofNat (2 ^ rZ) * CX w)) := by
    have hfn : (fun w => get13 u w * (sum1to13 (fun j => kraw2_13 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w)) =
        (fun w => get13 u w * sum1to13 (fun j => kraw2_13 w j * CZ j) + (-1 : Int) * (get13 u w * (Int.ofNat (2 ^ rZ) * CX w))) := by
      funext w; rw [Int.mul_sub, Int.neg_mul, Int.one_mul]; rfl
    rw [hfn, sum1to13_add, sum1to13_mul_left]; omega
  have hrewV : sum1to13 (fun w => get13 v w * (sum1to13 (fun j => kraw2_13 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w)) =
      sum1to13 (fun w => get13 v w * sum1to13 (fun j => kraw2_13 w j * CX j)) -
      sum1to13 (fun w => get13 v w * (Int.ofNat (2 ^ rX) * CZ w)) := by
    have hfn : (fun w => get13 v w * (sum1to13 (fun j => kraw2_13 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w)) =
        (fun w => get13 v w * sum1to13 (fun j => kraw2_13 w j * CX j) + (-1 : Int) * (get13 v w * (Int.ofNat (2 ^ rX) * CZ w))) := by
      funext w; rw [Int.mul_sub, Int.neg_mul, Int.one_mul]; rfl
    rw [hfn, sum1to13_add, sum1to13_mul_left]; omega
  have hnegB : sum1to13 (fun w => get13 u w * -Int.ofNat (binomNat 13 w)) +
      sum1to13 (fun w => get13 v w * -Int.ofNat (binomNat 13 w)) =
      -sum1to13 (fun w => (get13 u w + get13 v w) * Int.ofNat (binomNat 13 w)) := by
    have hfn : (fun w => (get13 u w + get13 v w) * Int.ofNat (binomNat 13 w)) =
        (fun w => (-1 : Int) * (get13 u w * -Int.ofNat (binomNat 13 w)) +
                  (-1 : Int) * (get13 v w * -Int.ofNat (binomNat 13 w))) := by
      funext w; rw [Int.add_mul]
      have ha : (-1 : Int) * (get13 u w * -Int.ofNat (binomNat 13 w)) = get13 u w * Int.ofNat (binomNat 13 w) := by
        rw [Int.mul_neg, Int.neg_mul, Int.one_mul, Int.neg_neg]
      have hb : (-1 : Int) * (get13 v w * -Int.ofNat (binomNat 13 w)) = get13 v w * Int.ofNat (binomNat 13 w) := by
        rw [Int.mul_neg, Int.neg_mul, Int.one_mul, Int.neg_neg]
      rw [ha, hb]
    rw [hfn, sum1to13_add, sum1to13_mul_left, sum1to13_mul_left]; omega
  rw [hrewU, hrewV, hnegB] at hcomb
  rw [hIdX, hSumX] at h1
  rw [hIdZ, hSumZ] at h2
  have hcX_comm : aX * Int.ofNat (2 ^ rX - 1) = Int.ofNat (2 ^ rX - 1) * aX := Int.mul_comm _ _
  have hcZ_comm : aZ * Int.ofNat (2 ^ rZ - 1) = Int.ofNat (2 ^ rZ - 1) * aZ := Int.mul_comm _ _
  omega

private def css13Cert0 : Int × Int × List Int × List Int :=
  (-86454, -30,
   [0, -8, 0, 1, 0, 2, 0, 0, 0, 0, 0, 7, 0],
   [0, -448, -320, 0, 0, 0, 0, 26, 0, 0, 0, 0, 3584])

private def css13Cert1 : Int × Int × List Int × List Int :=
  (-54448, -3808,
   [204, -184, 82, 0, 0, 0, 133, 0, 0, 0, 0, 0, 244],
   [-8336, -10064, 0, 160, 0, 0, 0, 0, 0, 0, 0, 0, 0])

private def css13Cert2 : Int × Int × List Int × List Int :=
  (-23096, -432,
   [-168, -72, -78, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0],
   [-2840, -2880, -864, 0, 0, 0, 0, 0, 0, 0, 1440, 6296, 5816])

private def css13Cert3 : Int × Int × List Int × List Int :=
  (-3782, -468,
   [-208, -82, -35, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0],
   [-1375, -499, -67, 0, 0, 0, 0, 0, 0, 0, 199, 780, 2246])

private def css13Cert4 : Int × Int × List Int × List Int :=
  (-145765, -887255,
   [-100019, -116300, -34070, 0, 0, 0, 0, 0, 0, 0, 11263, 0, 211299],
   [0, -36325, 0, 78, 0, 3671, 0, 0, 0, 0, 0, 0, 0])

private theorem css13_all_9_duals_valid :
    checkCssFarkasDual13 0 8 css13Cert0.1 css13Cert0.2.1 css13Cert0.2.2.1 css13Cert0.2.2.2 = true ∧
    checkCssFarkasDual13 1 7 css13Cert1.1 css13Cert1.2.1 css13Cert1.2.2.1 css13Cert1.2.2.2 = true ∧
    checkCssFarkasDual13 2 6 css13Cert2.1 css13Cert2.2.1 css13Cert2.2.2.1 css13Cert2.2.2.2 = true ∧
    checkCssFarkasDual13 3 5 css13Cert3.1 css13Cert3.2.1 css13Cert3.2.2.1 css13Cert3.2.2.2 = true ∧
    checkCssFarkasDual13 4 4 css13Cert4.1 css13Cert4.2.1 css13Cert4.2.2.1 css13Cert4.2.2.2 = true ∧
    checkCssFarkasDual13 5 3 css13Cert3.2.1 css13Cert3.1 css13Cert3.2.2.2 css13Cert3.2.2.1 = true ∧
    checkCssFarkasDual13 6 2 css13Cert2.2.1 css13Cert2.1 css13Cert2.2.2.2 css13Cert2.2.2.1 = true ∧
    checkCssFarkasDual13 7 1 css13Cert1.2.1 css13Cert1.1 css13Cert1.2.2.2 css13Cert1.2.2.1 = true ∧
    checkCssFarkasDual13 8 0 css13Cert0.2.1 css13Cert0.1 css13Cert0.2.2.2 css13Cert0.2.2.1 = true := by
  decide

theorem qecc_13_5_4_all_css_impossible (rX : Nat) (hrX : rX ≤ 8) (CX CZ : Nat → Int)
    (hNonnegX : ∀ w, 1 ≤ w → w ≤ 13 → CX w ≥ 0)
    (hNonnegZ : ∀ w, 1 ≤ w → w ≤ 13 → CZ w ≥ 0)
    (hSumX : sum1to13 CX = Int.ofNat (2 ^ rX - 1))
    (hSumZ : sum1to13 CZ = Int.ofNat (2 ^ (8 - rX) - 1))
    (hMacX : ∀ w, 1 ≤ w → w ≤ 13 →
      sum1to13 (fun j => kraw2_13 w j * CZ j) - Int.ofNat (2 ^ (8 - rX)) * CX w ≥ -Int.ofNat (binomNat 13 w))
    (hMacXeq : ∀ w, 1 ≤ w → w ≤ 3 →
      sum1to13 (fun j => kraw2_13 w j * CZ j) - Int.ofNat (2 ^ (8 - rX)) * CX w = -Int.ofNat (binomNat 13 w))
    (hMacZ : ∀ w, 1 ≤ w → w ≤ 13 →
      sum1to13 (fun j => kraw2_13 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w ≥ -Int.ofNat (binomNat 13 w))
    (hMacZeq : ∀ w, 1 ≤ w → w ≤ 3 →
      sum1to13 (fun j => kraw2_13 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w = -Int.ofNat (binomNat 13 w)) :
    False := by
  rcases css13_all_9_duals_valid with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  match rX with
  | 0 => exact css13_macwilliams_farkas_unsat 0 8 css13Cert0.1 css13Cert0.2.1 _ _ h0 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 1 => exact css13_macwilliams_farkas_unsat 1 7 css13Cert1.1 css13Cert1.2.1 _ _ h1 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 2 => exact css13_macwilliams_farkas_unsat 2 6 css13Cert2.1 css13Cert2.2.1 _ _ h2 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 3 => exact css13_macwilliams_farkas_unsat 3 5 css13Cert3.1 css13Cert3.2.1 _ _ h3 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 4 => exact css13_macwilliams_farkas_unsat 4 4 css13Cert4.1 css13Cert4.2.1 _ _ h4 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 5 => exact css13_macwilliams_farkas_unsat 5 3 css13Cert3.2.1 css13Cert3.1 _ _ h5 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 6 => exact css13_macwilliams_farkas_unsat 6 2 css13Cert2.2.1 css13Cert2.1 _ _ h6 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 7 => exact css13_macwilliams_farkas_unsat 7 1 css13Cert1.2.1 css13Cert1.1 _ _ h7 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 8 => exact css13_macwilliams_farkas_unsat 8 0 css13Cert0.2.1 css13Cert0.1 _ _ h8 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | _ + 9 => omega

-- Direct PG(3, 2) cap-bound proof for the symmetric split r_X = 4, r_Z = 4 ([13, 9, 4] impossible)
private def hasCollinearTriple15 (a b : Nat) : Bool :=
  (List.range 15).any fun u0 =>
    let u := u0 + 1
    u != a && u != b &&
    (List.range 15).any fun v0 =>
      let v := v0 + 1
      u < v && v != a && v != b &&
      let w := u ^^^ v
      v < w && w ≤ 15 && w != a && w != b

private theorem all_pairs_have_collinear_triple15 :
    allFinN 15 (fun a => allFinN 15 fun b => hasCollinearTriple15 (a.val + 1) (b.val + 1)) = true := by
  decide

private theorem find_collinear_triple15 {a b : Nat} (ha1 : 1 ≤ a) (ha2 : a ≤ 15) (hb1 : 1 ≤ b) (hb2 : b ≤ 15) :
    ∃ u v w : Nat, 1 ≤ u ∧ u < v ∧ v < w ∧ w ≤ 15 ∧
      u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧ w ≠ a ∧ w ≠ b ∧ u ^^^ v ^^^ w = 0 := by
  have hchk := allFinN_sound 15 _ (allFinN_sound 15 _ all_pairs_have_collinear_triple15 ⟨a - 1, by omega⟩) ⟨b - 1, by omega⟩
  have ha' : a - 1 + 1 = a := by omega
  have hb' : b - 1 + 1 = b := by omega
  rw [ha', hb'] at hchk
  unfold hasCollinearTriple15 at hchk
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨u0, hu0, ⟨⟨hua, hub⟩, ⟨v0, hv0, ⟨⟨⟨huv, hva⟩, hvb⟩, ⟨⟨⟨hvw, hw15⟩, hwa⟩, hwb⟩⟩⟩⟩⟩
  refine ⟨u0 + 1, v0 + 1, (u0 + 1) ^^^ (v0 + 1), by omega, huv, hvw, hw15, hua, hub, hva, hvb, hwa, hwb, ?_⟩
  rw [Nat.xor_self]

theorem binary_13_9_4_pg32_cap_impossible (cols : Fin 13 → Nat)
    (hRange : ∀ i : Fin 13, 1 ≤ cols i ∧ cols i ≤ 15)
    (hInj : ∀ i j : Fin 13, i ≠ j → cols i ≠ cols j) :
    ∃ i j k : Fin 13, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ (cols i ^^^ cols j ^^^ cols k = 0) := by
  let img : List Nat := (List.finRange 13).map cols
  have himg_len : img.length = 13 := by simp [img]
  have himg_nd : img.Nodup := by
    have hfr : (List.finRange 13).Nodup := List.nodup_finRange 13
    suffices h : ∀ xs : List (Fin 13), xs.Nodup → (xs.map cols).Nodup from h _ hfr
    intro xs hxs
    induction xs with
    | nil => simp
    | cons a as ih =>
      have hnd := List.nodup_cons.mp hxs
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih hnd.2⟩
      rintro ⟨b, hb, heq⟩
      by_cases hab : b = a
      · subst hab; exact hnd.1 hb
      · exact hInj b a hab heq
  let pg : List Nat := (List.range 15).map (· + 1)
  let miss : List Nat := pg.filter (fun x => !(img.contains x))
  have hpart : ∀ x ∈ pg, x ∈ img ∨ x ∈ miss := by
    intro x hx
    by_cases h : img.contains x = true
    · left; exact List.mem_of_elem_eq_true h
    · right; simp only [miss, List.mem_filter, hx, Bool.not_eq_true', true_and]
      cases hc : img.contains x with
      | false => rfl
      | true => exact absurd hc h
  have hmiss_sub : ∀ x ∈ miss, x ∈ pg := fun x hx => (List.mem_filter.mp hx).1
  have hpg_nd : pg.Nodup := by decide
  have hmiss_nd : miss.Nodup := by
    clear hmiss_sub hpart
    suffices h : ∀ (xs : List Nat) (p : Nat → Bool), xs.Nodup → (xs.filter p).Nodup from h pg _ hpg_nd
    intro xs p hxs
    induction xs with
    | nil => simp
    | cons a as ih =>
      have hnd := List.nodup_cons.mp hxs
      simp only [List.filter_cons]
      split
      · simp only [List.nodup_cons, List.mem_filter]
        exact ⟨fun hm => hnd.1 hm.1, ih hnd.2⟩
      · exact ih hnd.2
  have himg_sub : ∀ x ∈ img, x ∈ pg := by
    intro x hx
    simp only [img, List.mem_map, List.mem_finRange] at hx
    rcases hx with ⟨i, _, rfl⟩
    have hr := hRange i
    simp only [pg, List.mem_map, List.mem_range]
    exact ⟨cols i - 1, by omega, by omega⟩
  have hmiss_len : miss.length ≤ 2 := by
    have hdisj : ∀ x ∈ img, x ∉ miss := by
      intro x hx hm
      have hf := (List.mem_filter.mp hm).2
      have hc : img.contains x = true := List.elem_eq_true_of_mem hx
      rw [hc] at hf; cases hf
    have hunion : (img ++ miss).Nodup :=
      List.nodup_append.mpr ⟨himg_nd, hmiss_nd, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
    have hsub : ∀ x ∈ img ++ miss, x ∈ pg := by
      intro x hx; rcases List.mem_append.mp hx with h | h; exact himg_sub x h; exact hmiss_sub x h
    have hle := nodup_length_le (img ++ miss) pg hunion hsub
    have hpgl : pg.length = 15 := rfl
    rw [List.length_append, himg_len, hpgl] at hle
    omega
  have hmiss_pos : miss ≠ [] := by
    intro h0
    have hsub : ∀ x ∈ pg, x ∈ img := by
      intro x hx; rcases hpart x hx with h | h; exact h; rw [h0] at h; cases h
    have hle := nodup_length_le pg img hpg_nd hsub
    have hpgl : pg.length = 15 := rfl
    rw [hpgl, himg_len] at hle
    omega
  let a := miss.head hmiss_pos
  let b := match miss with | [x] => x | _ :: y :: _ => y | [] => 1
  have ha_mem : a ∈ miss := List.head_mem hmiss_pos
  have hb_mem : b ∈ miss := by
    cases hm : miss with
    | nil => exact absurd hm hmiss_pos
    | cons x xs =>
      cases xs with
      | nil => dsimp only [b]; rw [hm]; exact List.mem_singleton.mpr rfl
      | cons y ys => dsimp only [b]; rw [hm]; exact List.mem_cons_of_mem x List.mem_cons_self
  have hmiss_range : ∀ x ∈ miss, 1 ≤ x ∧ x ≤ 15 := by
    intro x hx
    have hp := hmiss_sub x hx
    simp only [pg, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩; omega
  have ha_r := hmiss_range a ha_mem
  have hb_r := hmiss_range b hb_mem
  have hmiss_ab : ∀ x ∈ miss, x = a ∨ x = b := by
    intro x hx
    cases hm : miss with
    | nil => exact absurd hm hmiss_pos
    | cons m0 ms =>
      cases ms with
      | nil =>
        rw [hm] at hx; rw [List.mem_singleton] at hx
        left; rw [hx]; dsimp only [a]; simp [hm]
      | cons m1 ms' =>
        cases ms' with
        | nil =>
          rw [hm] at hx
          rcases List.mem_cons.mp hx with h | h
          · left; rw [h]; dsimp only [a]; simp [hm]
          · right; rw [List.mem_singleton.mp h]; dsimp only [b]; simp [hm]
        | cons m2 ms'' =>
          rw [hm] at hmiss_len; simp at hmiss_len
  rcases find_collinear_triple15 ha_r.1 ha_r.2 hb_r.1 hb_r.2 with
    ⟨u, v, w, hu1, huv, hvw, hw15, hua, hub, hva, hvb, hwa, hwb, hxor⟩
  have in_img_of : ∀ x, 1 ≤ x → x ≤ 15 → x ≠ a → x ≠ b → x ∈ img := by
    intro x hx1 hx15 hxa hxb
    have hpg : x ∈ pg := by simp only [pg, List.mem_map, List.mem_range]; exact ⟨x - 1, by omega, by omega⟩
    rcases hpart x hpg with h | h
    · exact h
    · rcases hmiss_ab x h with ha0 | hb0
      · exact absurd ha0 hxa
      · exact absurd hb0 hxb
  have hu_img := in_img_of u hu1 (by omega) hua hub
  have hv_img := in_img_of v (by omega) (by omega) hva hvb
  have hw_img := in_img_of w (by omega) hw15 hwa hwb
  simp only [img, List.mem_map, List.mem_finRange] at hu_img hv_img hw_img
  rcases hu_img with ⟨i, _, hi⟩
  rcases hv_img with ⟨j, _, hj⟩
  rcases hw_img with ⟨k, _, hk⟩
  refine ⟨i, j, k, ?_, ?_, ?_, ?_⟩
  · intro heq; subst heq; rw [hi] at hj; omega
  · intro heq; subst heq; rw [hj] at hk; omega
  · intro heq; subst heq; rw [hi] at hk; omega
  · rw [hi, hj, hk]; exact hxor

#print axioms cws10_d3_shadow_lp_le_24
#print axioms cws11_d3_lp_le_53
#print axioms cws12_d4_shadow_lp_le_20
#print axioms qecc_11_5_3_exact_k32
#print axioms qecc_13_5_4_z13_cyclic_impossible
#print axioms qecc_13_5_4_all_css_impossible
#print axioms binary_13_9_4_pg32_cap_impossible

end Qua.Wave13QeccCwsHardening
