import Qua.QeccCliffordT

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
       weight-5 logical operator `(263200, 3)`.
-/

/-! ## Section 1: Exact 5-Qubit `Z[ζ_8]` `C^3Z` (`T = 15`) Circuit Certification -/

inductive Gate5 where
  | h (q : Nat)
  | t (q : Nat)
  | tdag (q : Nat)
  | cnot (c t : Nat)
  deriving DecidableEq, Repr

def c3z1AncCircuit : List Gate5 := [
  .h 4,
  .t 4,
  .cnot 1 4,
  .tdag 4,
  .cnot 0 4,
  .t 4,
  .cnot 1 4,
  .tdag 4,
  .h 4,
  .t 4,
  .t 2,
  .t 3,
  .cnot 4 2,
  .tdag 2,
  .cnot 4 3,
  .tdag 3,
  .cnot 2 3,
  .tdag 3,
  .cnot 4 3,
  .t 3,
  .cnot 4 3,
  .cnot 2 3,
  .cnot 4 3,
  .cnot 4 2,
  .h 4,
  .t 4,
  .cnot 1 4,
  .tdag 4,
  .cnot 0 4,
  .t 4,
  .cnot 1 4,
  .tdag 4,
  .h 4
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

private theorem c3z_basis_0 : checkC3zCol 0 = true := by decide
private theorem c3z_basis_1 : checkC3zCol 1 = true := by decide
private theorem c3z_basis_2 : checkC3zCol 2 = true := by decide
private theorem c3z_basis_3 : checkC3zCol 3 = true := by decide
private theorem c3z_basis_4 : checkC3zCol 4 = true := by decide
private theorem c3z_basis_5 : checkC3zCol 5 = true := by decide
private theorem c3z_basis_6 : checkC3zCol 6 = true := by decide
private theorem c3z_basis_7 : checkC3zCol 7 = true := by decide
private theorem c3z_basis_8 : checkC3zCol 8 = true := by decide
private theorem c3z_basis_9 : checkC3zCol 9 = true := by decide
private theorem c3z_basis_10 : checkC3zCol 10 = true := by decide
private theorem c3z_basis_11 : checkC3zCol 11 = true := by decide
private theorem c3z_basis_12 : checkC3zCol 12 = true := by decide
private theorem c3z_basis_13 : checkC3zCol 13 = true := by decide
private theorem c3z_basis_14 : checkC3zCol 14 = true := by decide
private theorem c3z_basis_15 : checkC3zCol 15 = true := by decide

theorem c3z_1anc_exact_16_basis_states : ∀ x : Fin 16, checkC3zCol x.val = true := by
  intro ⟨xv, hxv⟩
  match xv with
  | 0 => exact c3z_basis_0
  | 1 => exact c3z_basis_1
  | 2 => exact c3z_basis_2
  | 3 => exact c3z_basis_3
  | 4 => exact c3z_basis_4
  | 5 => exact c3z_basis_5
  | 6 => exact c3z_basis_6
  | 7 => exact c3z_basis_7
  | 8 => exact c3z_basis_8
  | 9 => exact c3z_basis_9
  | 10 => exact c3z_basis_10
  | 11 => exact c3z_basis_11
  | 12 => exact c3z_basis_12
  | 13 => exact c3z_basis_13
  | 14 => exact c3z_basis_14
  | 15 => exact c3z_basis_15
  | _ + 16 => omega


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
  [17, 15, 13, 11, 9, 7, 5, 3, 1, -1, -3, -5, -7, -9, -11, -13, -15, -17, -19],
  [135, 103, 75, 51, 31, 15, 3, -5, -9, -9, -5, 3, 15, 31, 51, 75, 103, 135, 171],
  [663, 425, 247, 121, 39, -7, -25, -23, -9, 9, 23, 25, 7, -39, -121, -247, -425, -663, -969],
  [2244, 1156, 484, 116, -44, -76, -44, 4, 36, 36, 4, -44, -76, -44, 116, 484, 1156, 2244, 3876],
  [5508, 2108, 468, -132, -204, -84, 36, 76, 36, -36, -76, -36, 84, 204, 132, -468, -2108, -5508, -11628],
  [9996, 2380, -196, -532, -196, 92, 140, 28, -84, -84, 28, 140, 92, -196, -532, -196, 2380, 9996, 27132],
  [13260, 884, -1300, -572, 156, 260, 28, -140, -84, 84, 140, -28, -260, -156, 572, 1300, -884, -13260, -50388],
  [11934, -2210, -1794, 78, 494, 78, -210, -98, 126, 126, -98, -210, 78, 494, 78, -1794, -2210, 11934, 75582],
  [4862, -4862, -858, 858, 286, -286, -154, 154, 126, -126, -154, 154, 286, -286, -858, 858, 4862, -4862, -92378],
  [-4862, -4862, 858, 858, -286, -286, 154, 154, -126, -126, 154, 154, -286, -286, 858, 858, -4862, -4862, 92378],
  [-11934, -2210, 1794, 78, -494, 78, 210, -98, -126, 126, 98, -210, -78, 494, -78, -1794, 2210, 11934, -75582],
  [-13260, 884, 1300, -572, -156, 260, -28, -140, 84, 84, -140, -28, 260, -156, -572, 1300, 884, -13260, 50388],
  [-9996, 2380, 196, -532, 196, 92, -140, 28, 84, -84, -28, 140, -92, -196, 532, -196, -2380, 9996, -27132],
  [-5508, 2108, -468, -132, 204, -84, -36, 76, -36, -36, 76, -36, -84, 204, -132, -468, 2108, -5508, 11628],
  [-2244, 1156, -484, 116, 44, -76, 44, 4, -36, 36, -4, -44, 76, -44, -116, 484, -1156, 2244, -3876],
  [-663, 425, -247, 121, -39, -7, 25, -23, 9, 9, -23, 25, -7, -39, 121, -247, 425, -663, 969],
  [-135, 103, -75, 51, -31, 15, -3, -5, 9, -9, 5, 3, -15, 31, -51, 75, -103, 135, -171],
  [-17, 15, -13, 11, -9, 7, -5, 3, -1, -1, 3, -5, 7, -9, 11, -13, 15, -17, 19],
  [-1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]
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

private def css19Cert0 : Int × Int × List Int × List Int :=
  (-116852736, -513,
   [0, -143, 0, -23, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 53, 0, 243, 0],
   [-138240, -5120, -40960, -2048, -7168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])

private def css19Cert1 : Int × Int × List Int × List Int :=
  (158859264, -47412,
   [-88827, -61792, -16487, -12892, 6909, 4056, 9009, 6460, 7221, 7632, 6665, 7572, 7341, 6280, 9249, 3756, 12389, 0, 16761],
   [-44728320, -23855104, -11354112, -4505600, -1228800, 0, 229376, 114688, 0, 0, 81920, 147456, 114688, 0, 0, 573440, 0, 0, 0])

private def css19Cert2 : Int × Int × List Int × List Int :=
  (-14336, -5005,
   [-2925, -1584, -770, -315, -90, 0, 21, 15, 5, 0, 0, 1, 0, 0, 15, 75, 231, 560, 1170],
   [-51200, -32768, -20480, -6656, -2560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])

private def css19Cert3 : Int × Int × List Int × List Int :=
  (4043443200, -158463477,
   [-133812933, -84347472, -35670688, -19207657, -24773, 1826904, 5197412, 2784395, 1767795, 865224, 0, 1232679, 2801059, 4537536, 8565492, 6918059, 11175307, 0, 0],
   [-6320670720, -3371024384, -2120978432, -781097984, -173644800, 0, 32413696, 16206848, 0, 0, 11576320, 20837376, 16206848, 0, 0, 81034240, 0, 0, 0])

private def css19Cert4 : Int × Int × List Int × List Int :=
  (-716445288, -10815570,
   [3254496, -3119440, 929856, -704985, 193720, 0, 0, 51645, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [21327240, -25553000, -19749600, -7807248, -1559392, 0, 0, 0, 15432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 92276184])

private def css19Cert5 : Int × Int × List Int × List Int :=
  (-3577185024, -200950638,
   [0, -59940888, 0, -10621753, 0, 0, 0, 0, 0, 0, 0, 631605, 0, 0, 0, 1147678, 0, 19518168, 0],
   [-1135665552, -541085440, -221552128, -56247296, -6895280, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13582800, 0, 0])

private def css19Cert6 : Int × Int × List Int × List Int :=
  (-3456, -8190,
   [-4680, -2464, -1155, -450, -120, 0, 21, 10, 0, 0, 5, 6, 0, 0, 45, 210, 616, 1440, 2925],
   [-5760, -2688, -1920, -576, -320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])

private def css19Cert7 : Int × Int × List Int × List Int :=
  (-8190, -432,
   [-720, -336, -240, -72, -40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-4680, -2464, -1155, -450, -120, 0, 21, 10, 0, 0, 5, 6, 0, 0, 45, 210, 616, 1440, 2925])

private def css19Cert8 : Int × Int × List Int × List Int :=
  (-4290, -192,
   [-768, -352, -288, -72, -40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-2475, -1320, -630, -252, -70, 0, 15, 10, 3, 0, 0, 0, 0, 8, 45, 150, 385, 840, 1638])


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

def pop4b (x : Nat) : Nat :=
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

def getAtNat (xs : List Nat) (i : Nat) : Nat :=
  match xs[i]? with | some v => v | none => 0

def stdTargetBit (stdS stdP stdQ : List Nat) (i xh xt zt : Nat) : Bool :=
  (popcnt16 (getAtNat stdS i &&& xh) + pop4b (getAtNat stdP i &&& zt) +
   pop4b (getAtNat stdQ i &&& xt)) % 2 == 1

def stdPivotsOk (r pow2R : Nat) (gens : List (Nat × Nat))
    (stdP stdS stdQ : List Nat) : Bool :=
  allFinN r fun i =>
    let g := match gens[i.val]? with | some p => p | none => (0, 0)
    (g.1 % pow2R == 1 <<< i.val) && (g.1 / pow2R == getAtNat stdP i.val) &&
    (g.2 % pow2R == getAtNat stdS i.val) && (g.2 / pow2R == getAtNat stdQ i.val)

def stdSColSymOk (r : Nat) (stdS stdSCol : List Nat) : Bool :=
  allFinN r fun i => allFinN r fun k =>
    ((getAtNat stdSCol k.val >>> i.val) &&& 1) == ((getAtNat stdS i.val >>> k.val) &&& 1)

def stdBaseZhExact (tailDim r : Nat) (stdS stdP stdQ baseZh : List Nat) : Bool :=
  allFinN tailDim fun xt => allFinN tailDim fun zt => allFinN r fun i =>
    ((getAtNat baseZh (xt.val * tailDim + zt.val) >>> i.val) &&& 1 == 1) ==
    stdTargetBit stdS stdP stdQ i.val 0 xt.val zt.val

def stdCheckMask (tailDim minDist : Nat) (skipStab : Bool)
    (stdP stdQ stdSCol baseZh : List Nat) (idxs : List Nat) : Bool :=
  let wx := idxs.length
  let xh := idxs.foldl (fun acc i => acc ||| (1 <<< i)) 0
  let sVal := idxs.foldl (fun acc i => acc ^^^ getAtNat stdSCol i) 0
  let pVal := if skipStab then idxs.foldl (fun acc i => acc ^^^ getAtNat stdP i) 0 else 0
  let qVal := if skipStab then idxs.foldl (fun acc i => acc ^^^ getAtNat stdQ i) 0 else 0
  allFinN tailDim fun xt => allFinN tailDim fun zt =>
    let wtz := pop4b (xt.val ||| zt.val)
    if wx + wtz >= minDist then true
    else if wx == 0 && wtz == 0 then true
    else if skipStab && xt.val == pVal && zt.val == qVal then true
    else
      let zh := sVal ^^^ getAtNat baseZh (xt.val * tailDim + zt.val)
      decide (popcnt16 (xh ||| zh) + wtz >= minDist)

def stdCheckWtLe2 (r tailDim minDist : Nat) (skipStab : Bool)
    (stdP stdQ stdSCol baseZh : List Nat) : Bool :=
  let chk := stdCheckMask tailDim minDist skipStab stdP stdQ stdSCol baseZh
  chk [] &&
  (allFinN r fun i1 => chk [i1.val]) &&
  (allFinN r fun i1 => allFinN (r - 1 - i1.val) fun d2 => chk [i1.val, i1.val + 1 + d2.val])

def stdCheckWt3Range (r tailDim minDist : Nat) (skipStab : Bool)
    (stdP stdQ stdSCol baseZh : List Nat) (lo hi : Nat) : Bool :=
  let chk := stdCheckMask tailDim minDist skipStab stdP stdQ stdSCol baseZh
  allFinN (hi - lo) fun k1 =>
    let i1 := lo + k1.val
    allFinN (r - 1 - i1) fun d2 =>
      let i2 := i1 + 1 + d2.val
      allFinN (r - 1 - i2) fun d3 => chk [i1, i2, i2 + 1 + d3.val]

def stdCheckWt4Range (r tailDim minDist : Nat) (skipStab : Bool)
    (stdP stdQ stdSCol baseZh : List Nat) (i1Lo i1Hi i2Lo i2Hi : Nat) : Bool :=
  let chk := stdCheckMask tailDim minDist skipStab stdP stdQ stdSCol baseZh
  allFinN (i1Hi - i1Lo) fun k1 =>
    let i1 := i1Lo + k1.val
    let a2 := if i2Lo > i1 + 1 then i2Lo else i1 + 1
    let b2 := if i2Hi > a2 then i2Hi - a2 else 0
    allFinN b2 fun k2 =>
      let i2 := a2 + k2.val
      allFinN (r - 1 - i2) fun d3 =>
        let i3 := i2 + 1 + d3.val
        allFinN (r - 1 - i3) fun d4 => chk [i1, i2, i3, i3 + 1 + d4.val]

structure StdFormCode where
  r        : Nat
  tailDim  : Nat
  minDist  : Nat
  pow2R    : Nat
  skipStab : Bool
  gens     : List (Nat × Nat)
  stdP     : List Nat
  stdS     : List Nat
  stdQ     : List Nat
  stdSCol  : List Nat
  baseZh   : List Nat

def StdFormCode.wtLe2Ok (c : StdFormCode) : Bool :=
  stdCheckWtLe2 c.r c.tailDim c.minDist c.skipStab c.stdP c.stdQ c.stdSCol c.baseZh

def StdFormCode.wt3Ok (c : StdFormCode) (lo hi : Nat) : Bool :=
  stdCheckWt3Range c.r c.tailDim c.minDist c.skipStab c.stdP c.stdQ c.stdSCol c.baseZh lo hi

def StdFormCode.wt4Ok (c : StdFormCode) (i1Lo i1Hi i2Lo i2Hi : Nat) : Bool :=
  stdCheckWt4Range c.r c.tailDim c.minDist c.skipStab c.stdP c.stdQ c.stdSCol c.baseZh i1Lo i1Hi i2Lo i2Hi

def StdFormCode.allWtLe4Ok (c : StdFormCode) (wt4Chunks : List (Nat × Nat × Nat × Nat)) : Bool :=
  c.wtLe2Ok && c.wt3Ok 0 c.r &&
  wt4Chunks.all fun (a, b, lo2, hi2) => c.wt4Ok a b lo2 hi2

def StdFormCode.pivotsAndSymOk (c : StdFormCode) : Bool :=
  pairwiseCommute20 c.gens &&
  stdPivotsOk c.r c.pow2R c.gens c.stdP c.stdS c.stdQ &&
  stdSColSymOk c.r c.stdS c.stdSCol

def StdFormCode.baseZhOk (c : StdFormCode) : Bool :=
  stdBaseZhExact c.tailDim c.r c.stdS c.stdP c.stdQ c.baseZh

def StdFormCode.wt5WitnessOk (c : StdFormCode) (n wx wz : Nat) : Bool :=
  decide (wx < 2 ^ n) && decide (wz < 2 ^ n) &&
  commutesAll20 c.gens wx wz &&
  ((wx, wz) != linCombPairs c.gens (wx % c.pow2R)) &&
  (pauliWt20 wx wz == c.minDist)

def qecc19_3_5_gens : List (Nat × Nat) := [
  (1, 206897),
  (393218, 148269),
  (458756, 401592),
  (262152, 1906),
  (262160, 310343),
  (327712, 280388),
  (131136, 469155),
  (393344, 280137),
  (393472, 466885),
  (262656, 140184),
  (66560, 349027),
  (395264, 109510),
  (331776, 104833),
  (401408, 477882),
  (409600, 438377),
  (294912, 405404)
]

private def stdP19 : List Nat := [0, 6, 7, 4, 4, 5, 2, 6, 6, 4, 1, 6, 5, 6, 6, 4]
private def stdS19 : List Nat := [10289, 17197, 8376, 1906, 48199, 18244, 10403, 17993, 8133, 9112, 21347, 43974, 39297, 19130, 45161, 12188]
private def stdQ19 : List Nat := [3, 2, 6, 0, 4, 4, 7, 4, 7, 2, 5, 1, 1, 7, 6, 6]
private def stdSCol19 : List Nat := [21971, 11352, 35122, 57990, 41485, 25679, 19896, 47940, 40746, 44970, 33208, 47441, 21776, 51797, 9378, 22544]
private def baseZhTable19 : List Nat := [0, 5156, 27078, 32226, 64446, 61338, 37496, 34396, 15681, 10597, 21639, 16547, 50943, 53979, 44857, 47901, 58183, 63331, 35457, 40613, 6393, 3293, 28991, 25883, 56838, 51746, 47040, 41956, 9656, 12700, 19582, 22618, 58868, 61904, 35890, 38934, 7754, 2670, 30604, 25512, 55477, 52369, 45427, 42327, 8971, 14127, 19149, 24297, 1715, 4759, 28533, 31569, 64781, 59689, 38091, 33007, 15346, 12246, 21044, 17936, 49228, 54376, 43402, 48558]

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

private theorem qecc19_3_5_std_wt4_c0a : checkWt4Range 0 1 1 5 = true := by decide
private theorem qecc19_3_5_std_wt4_c0b : checkWt4Range 0 1 5 16 = true := by decide
private theorem qecc19_3_5_std_wt4_c1 : checkWt4Range 1 2 0 16 = true := by decide
private theorem qecc19_3_5_std_wt4_c2 : checkWt4Range 2 3 0 16 = true := by decide
private theorem qecc19_3_5_std_wt4_c34 : checkWt4Range 3 5 0 16 = true := by decide
private theorem qecc19_3_5_std_wt4_c57 : checkWt4Range 5 8 0 16 = true := by decide
private theorem qecc19_3_5_std_wt4_c813 : checkWt4Range 8 13 0 16 = true := by decide

theorem qecc19_3_5_std_all_wt_le4_ok :
    checkWtLe2 = true ∧
    checkWt3Range 0 8 = true ∧
    checkWt3Range 8 16 = true ∧
    checkWt4Range 0 1 1 5 = true ∧
    checkWt4Range 0 1 5 16 = true ∧
    checkWt4Range 1 2 0 16 = true ∧
    checkWt4Range 2 3 0 16 = true ∧
    checkWt4Range 3 5 0 16 = true ∧
    checkWt4Range 5 8 0 16 = true ∧
    checkWt4Range 8 13 0 16 = true :=
  ⟨qecc19_3_5_std_wt_le2, qecc19_3_5_std_wt3_lo, qecc19_3_5_std_wt3_hi, qecc19_3_5_std_wt4_c0a, qecc19_3_5_std_wt4_c0b, qecc19_3_5_std_wt4_c1, qecc19_3_5_std_wt4_c2, qecc19_3_5_std_wt4_c34, qecc19_3_5_std_wt4_c57, qecc19_3_5_std_wt4_c813⟩


theorem qecc19_3_5_witness_wt5_logical :
    263200 < 2 ^ 19 ∧ 3 < 2 ^ 19 ∧
    commutesAll20 qecc19_3_5_gens 263200 3 = true ∧
    (263200, 3) != linCombPairs qecc19_3_5_gens (263200 % 65536) ∧
    pauliWt20 263200 3 = 5 := by
  decide

end Qua.Wave7QuantumCert
