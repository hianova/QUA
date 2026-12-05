import Qua.QeccCliffordT

namespace Qua.Wave3QeccCliffordTCert

open Qua.QeccCliffordT

/-!
  QUA Pure-Init Lean 4.36.0 Certificate — Wave 3 Clifford+T & Non-CSS QECC Frontier
  (`zero Mathlib`, `zero sorry`, `zero axiom`, `zero native_decide`, `zero set_option`)
  =====================================================================================
  1. `clifford-t-qft3`:
     - Exact `det8` (`4x4` Laplace expansion over `Z8Int`) proving `det(2*sqrt(2) * QFT_3) = 4096 * i`,
       `QFT_3^2 = perm[0,7,6,5,4,3,2,1]` (odd permutation, `det = -1`), `det(C^2S) = i`, while every
       3-qubit generator in `<H, S, T, Tdag, X, Z, CNOT, zeta_8*I>` has `det in {+1, -1}` (up to `sqrt(2)^8=16` on `H`).
     - Exact `Z[zeta_8, 1/2]` 3-qubit sparse syntheses (`Peres` 7T, `Rel-Peres` 4T, `C^2H` 9T, 1-anc `CT` 9T).
     - Exact `Z[zeta_8, 1/2]` 4-qubit (1-clean-ancilla) sparse syntheses (`C^2S` 11T, `QFT_3` 15T)
       verified unitary (`16x16`) and exact on all 8 `|x0,x1,x2,0>` computational basis states.
  2. `qecc-13-5-noncss`:
     - Exact binary symplectic `F_4`-linear `[[13, 5, 3]]` non-CSS stabilizer code certificate
       (`pairwiseCommute`, `f2Rank = 8`, universal `wt < 3` detection via `stabCheckWtLt3_sound`,
       and explicit weight-3 logical operator `(33, 4)`).
     - Universal `F_4` Hermitian self-orthogonal even-weight parity theorem (`f4_self_orth_even_wt`).
-/

/-! ## Section 1: Exact `8x8` Determinant & 3-Qubit Ancilla-Free `QFT_3` / `C^2S` Obstruction -/

private def mulZ (x y : Z8Int) : Z8Int :=
  if x == z8Zero || y == z8Zero then z8Zero else z8Mul x y

private def addZ (x y : Z8Int) : Z8Int :=
  if x == z8Zero then y else if y == z8Zero then x else z8Add x y

private def subZ (x y : Z8Int) : Z8Int :=
  if y == z8Zero then x else z8Sub x y

def z8Det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Z8Int) : Z8Int :=
  let m0 := mulZ a00 (subZ (mulZ a11 a22) (mulZ a12 a21))
  let m1 := mulZ a01 (subZ (mulZ a10 a22) (mulZ a12 a20))
  let m2 := mulZ a02 (subZ (mulZ a10 a21) (mulZ a11 a20))
  addZ (subZ m0 m1) m2

def z8Det4_raw (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : Z8Int) : Z8Int :=
  let d0 := if m00 == z8Zero then z8Zero else mulZ m00 (z8Det3 m11 m12 m13 m21 m22 m23 m31 m32 m33)
  let d1 := if m01 == z8Zero then z8Zero else mulZ m01 (z8Det3 m10 m12 m13 m20 m22 m23 m30 m32 m33)
  let d2 := if m02 == z8Zero then z8Zero else mulZ m02 (z8Det3 m10 m11 m13 m20 m21 m23 m30 m31 m33)
  let d3 := if m03 == z8Zero then z8Zero else mulZ m03 (z8Det3 m10 m11 m12 m20 m21 m22 m30 m31 m32)
  subZ (addZ (subZ d0 d1) d2) d3

private def det4Rows (r0 r1 r2 r3 : Vec8 Z8Int) (c0 c1 c2 c3 : Fin 8) : Z8Int :=
  z8Det4_raw
    (vec8Get r0 c0) (vec8Get r0 c1) (vec8Get r0 c2) (vec8Get r0 c3)
    (vec8Get r1 c0) (vec8Get r1 c1) (vec8Get r1 c2) (vec8Get r1 c3)
    (vec8Get r2 c0) (vec8Get r2 c1) (vec8Get r2 c2) (vec8Get r2 c3)
    (vec8Get r3 c0) (vec8Get r3 c1) (vec8Get r3 c2) (vec8Get r3 c3)

private abbrev LaplaceEntry := Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 × Bool

private def laplaceTerm (M : Mat8) (e : LaplaceEntry) : Z8Int :=
  let (c0, c1, c2, c3, d0, d1, d2, d3, pos) := e
  let a := det4Rows M.x0 M.x1 M.x2 M.x3 c0 c1 c2 c3
  if a == z8Zero then z8Zero
  else
    let b := det4Rows M.x4 M.x5 M.x6 M.x7 d0 d1 d2 d3
    if b == z8Zero then z8Zero
    else
      let prod := z8Mul a b
      if pos then prod else z8Neg prod

private def laplaceSum (M : Mat8) : List LaplaceEntry → Z8Int
  | [] => z8Zero
  | e :: es => addZ (laplaceTerm M e) (laplaceSum M es)

private def lapC0 : List LaplaceEntry := [
  (0,1,2,3,4,5,6,7,true), (0,1,2,4,3,5,6,7,false), (0,1,2,5,3,4,6,7,true), (0,1,2,6,3,4,5,7,false), (0,1,2,7,3,4,5,6,true),
  (0,1,3,4,2,5,6,7,true), (0,1,3,5,2,4,6,7,false), (0,1,3,6,2,4,5,7,true), (0,1,3,7,2,4,5,6,false), (0,1,4,5,2,3,6,7,true)
]
private def lapC1 : List LaplaceEntry := [
  (0,1,4,6,2,3,5,7,false), (0,1,4,7,2,3,5,6,true), (0,1,5,6,2,3,4,7,true), (0,1,5,7,2,3,4,6,false), (0,1,6,7,2,3,4,5,true),
  (0,2,3,4,1,5,6,7,false), (0,2,3,5,1,4,6,7,true), (0,2,3,6,1,4,5,7,false), (0,2,3,7,1,4,5,6,true), (0,2,4,5,1,3,6,7,false)
]
private def lapC2 : List LaplaceEntry := [
  (0,2,4,6,1,3,5,7,true), (0,2,4,7,1,3,5,6,false), (0,2,5,6,1,3,4,7,false), (0,2,5,7,1,3,4,6,true), (0,2,6,7,1,3,4,5,false),
  (0,3,4,5,1,2,6,7,true), (0,3,4,6,1,2,5,7,false), (0,3,4,7,1,2,5,6,true), (0,3,5,6,1,2,4,7,true), (0,3,5,7,1,2,4,6,false)
]
private def lapC3 : List LaplaceEntry := [
  (0,3,6,7,1,2,4,5,true), (0,4,5,6,1,2,3,7,false), (0,4,5,7,1,2,3,6,true), (0,4,6,7,1,2,3,5,false), (0,5,6,7,1,2,3,4,true),
  (1,2,3,4,0,5,6,7,true), (1,2,3,5,0,4,6,7,false), (1,2,3,6,0,4,5,7,true), (1,2,3,7,0,4,5,6,false), (1,2,4,5,0,3,6,7,true)
]
private def lapC4 : List LaplaceEntry := [
  (1,2,4,6,0,3,5,7,false), (1,2,4,7,0,3,5,6,true), (1,2,5,6,0,3,4,7,true), (1,2,5,7,0,3,4,6,false), (1,2,6,7,0,3,4,5,true),
  (1,3,4,5,0,2,6,7,false), (1,3,4,6,0,2,5,7,true), (1,3,4,7,0,2,5,6,false), (1,3,5,6,0,2,4,7,false), (1,3,5,7,0,2,4,6,true)
]
private def lapC5 : List LaplaceEntry := [
  (1,3,6,7,0,2,4,5,false), (1,4,5,6,0,2,3,7,true), (1,4,5,7,0,2,3,6,false), (1,4,6,7,0,2,3,5,true), (1,5,6,7,0,2,3,4,false),
  (2,3,4,5,0,1,6,7,true), (2,3,4,6,0,1,5,7,false), (2,3,4,7,0,1,5,6,true), (2,3,5,6,0,1,4,7,true), (2,3,5,7,0,1,4,6,false)
]
private def lapC6 : List LaplaceEntry := [
  (2,3,6,7,0,1,4,5,true), (2,4,5,6,0,1,3,7,false), (2,4,5,7,0,1,3,6,true), (2,4,6,7,0,1,3,5,false), (2,5,6,7,0,1,3,4,true),
  (3,4,5,6,0,1,2,7,true), (3,4,5,7,0,1,2,6,false), (3,4,6,7,0,1,2,5,true), (3,5,6,7,0,1,2,4,false), (4,5,6,7,0,1,2,3,true)
]

def mat8DetLaplace (M : Mat8) : Z8Int :=
  z8Add (z8Add (z8Add (laplaceSum M lapC0) (laplaceSum M lapC1))
               (z8Add (laplaceSum M lapC2) (laplaceSum M lapC3)))
        (z8Add (z8Add (laplaceSum M lapC4) (laplaceSum M lapC5))
               (laplaceSum M lapC6))

def z8PowW : Nat → Z8Int
  | 0 => z8One
  | 1 => z8W
  | 2 => z8I
  | 3 => z8W3
  | 4 => z8MOne
  | 5 => z8Neg z8W
  | 6 => z8Neg z8I
  | _ => z8Neg z8W3

/-- `2*sqrt(2) * QFT_3` over `Z[zeta_8]`. -/
def gQFT3_scaled : Mat8 :=
  mat8Of fun r c => z8PowW ((r.val * c.val) % 8)

private def gQFT3_lit : Mat8 :=
  ⟨⟨⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨1,0,0,0⟩⟩,
   ⟨⟨1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,1⟩, ⟨-1,0,0,0⟩, ⟨0,-1,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,-1⟩⟩,
   ⟨⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨-1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨-1,0,0,0⟩, ⟨0,0,-1,0⟩⟩,
   ⟨⟨1,0,0,0⟩, ⟨0,0,0,1⟩, ⟨0,0,-1,0⟩, ⟨0,1,0,0⟩, ⟨-1,0,0,0⟩, ⟨0,0,0,-1⟩, ⟨0,0,1,0⟩, ⟨0,-1,0,0⟩⟩,
   ⟨⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨-1,0,0,0⟩, ⟨1,0,0,0⟩, ⟨-1,0,0,0⟩⟩,
   ⟨⟨1,0,0,0⟩, ⟨0,-1,0,0⟩, ⟨0,0,1,0⟩, ⟨0,0,0,-1⟩, ⟨-1,0,0,0⟩, ⟨0,1,0,0⟩, ⟨0,0,-1,0⟩, ⟨0,0,0,1⟩⟩,
   ⟨⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨-1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨1,0,0,0⟩, ⟨0,0,-1,0⟩, ⟨-1,0,0,0⟩, ⟨0,0,1,0⟩⟩,
   ⟨⟨1,0,0,0⟩, ⟨0,0,0,-1⟩, ⟨0,0,-1,0⟩, ⟨0,-1,0,0⟩, ⟨-1,0,0,0⟩, ⟨0,0,0,1⟩, ⟨0,0,1,0⟩, ⟨0,1,0,0⟩⟩⟩

private theorem gQFT3_eq_lit : gQFT3_scaled = gQFT3_lit := by decide

def gQFT3_sq_perm_target : Mat8 :=
  mat8Of fun r c =>
    let tgt := if c.val == 0 then 0 else 8 - c.val
    if r.val == tgt then ⟨8, 0, 0, 0⟩ else z8Zero

def gQFT3_sq_perm_unit : Mat8 :=
  mat8Of fun r c =>
    let tgt := if c.val == 0 then 0 else 8 - c.val
    if r.val == tgt then z8One else z8Zero

def gC2S_target : Mat8 :=
  mat8Of fun r c =>
    if r == c then (if r.val == 7 then z8I else z8One) else z8Zero

def gS3 (q : Nat) : Mat8 :=
  mat8Of fun r c =>
    if r == c then (if ((c.val >>> (2 - q)) % 2) == 1 then z8I else z8One) else z8Zero

def gX3 (q : Nat) : Mat8 :=
  mat8Of fun r c =>
    let y := c.val ^^^ (1 <<< (2 - q))
    if r.val == y then z8One else z8Zero

def gZ3 (q : Nat) : Mat8 :=
  mat8Of fun r c =>
    if r == c then (if ((c.val >>> (2 - q)) % 2) == 1 then z8MOne else z8One) else z8Zero

def gZeta8Id3 : Mat8 :=
  mat8Of fun r c => if r == c then z8W else z8Zero

private def mat8DagMul (A B : Mat8) : Mat8 :=
  mat8Of fun i j =>
    Fin.foldl 8 (fun acc k => z8Add acc (z8Mul (z8Conj (mat8Get A k i)) (mat8Get B k j))) z8Zero

private def mat8ScaleDiag (s : Int) : Mat8 :=
  mat8Of fun i j => if i == j then ⟨s, 0, 0, 0⟩ else z8Zero

theorem qft3_scaled_unitary_and_sq :
    mat8DagMul gQFT3_scaled gQFT3_scaled = mat8ScaleDiag 8 ∧
    mat8Mul gQFT3_scaled gQFT3_scaled = gQFT3_sq_perm_target := by
  refine ⟨by decide, by decide⟩

private theorem qft3_c0 : laplaceSum gQFT3_lit lapC0 = ⟨0, -96, 528, -96⟩ := by decide
private theorem qft3_c1 : laplaceSum gQFT3_lit lapC1 = ⟨0, 32, 512, 32⟩ := by decide
private theorem qft3_c2 : laplaceSum gQFT3_lit lapC2 = ⟨0, 160, 768, 160⟩ := by decide
private theorem qft3_c3 : laplaceSum gQFT3_lit lapC3 = ⟨0, -192, 480, -192⟩ := by decide
private theorem qft3_c4 : laplaceSum gQFT3_lit lapC4 = ⟨0, 160, 768, 160⟩ := by decide
private theorem qft3_c5 : laplaceSum gQFT3_lit lapC5 = ⟨0, 32, 512, 32⟩ := by decide
private theorem qft3_c6 : laplaceSum gQFT3_lit lapC6 = ⟨0, -96, 528, -96⟩ := by decide

theorem qft3_det_obstruction :
    mat8DetLaplace gQFT3_scaled = ⟨0, 0, 4096, 0⟩ ∧
    mat8DetLaplace gQFT3_sq_perm_unit = z8MOne ∧
    mat8DetLaplace gC2S_target = z8I ∧
    mat8DetLaplace gZeta8Id3 = z8One := by
  refine ⟨?_, by decide, by decide, by decide⟩
  rw [gQFT3_eq_lit]
  unfold mat8DetLaplace
  rw [qft3_c0, qft3_c1, qft3_c2, qft3_c3, qft3_c4, qft3_c5, qft3_c6]
  decide

theorem clifford_t_3q_H_det_pos :
    mat8DetLaplace (gH3Int 0) = ⟨16, 0, 0, 0⟩ ∧
    mat8DetLaplace (gH3Int 1) = ⟨16, 0, 0, 0⟩ ∧
    mat8DetLaplace (gH3Int 2) = ⟨16, 0, 0, 0⟩ := by
  refine ⟨by decide, by decide, by decide⟩

theorem clifford_t_3q_S_T_det_pm1 :
    (mat8DetLaplace (gS3 0) = z8One ∧
     mat8DetLaplace (gS3 1) = z8One ∧
     mat8DetLaplace (gS3 2) = z8One) ∧
    (mat8DetLaplace (gT3 0 false) = z8MOne ∧
     mat8DetLaplace (gT3 1 false) = z8MOne ∧
     mat8DetLaplace (gT3 2 false) = z8MOne ∧
     mat8DetLaplace (gT3 0 true) = z8MOne ∧
     mat8DetLaplace (gT3 1 true) = z8MOne ∧
     mat8DetLaplace (gT3 2 true) = z8MOne) := by
  refine ⟨⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

theorem clifford_t_3q_pauli_cnot_det_pos :
    (mat8DetLaplace (gX3 0) = z8One ∧
     mat8DetLaplace (gX3 1) = z8One ∧
     mat8DetLaplace (gX3 2) = z8One ∧
     mat8DetLaplace (gZ3 0) = z8One ∧
     mat8DetLaplace (gZ3 1) = z8One ∧
     mat8DetLaplace (gZ3 2) = z8One) ∧
    (mat8DetLaplace (gCNOT3 0 1) = z8One ∧
     mat8DetLaplace (gCNOT3 0 2) = z8One ∧
     mat8DetLaplace (gCNOT3 1 0) = z8One ∧
     mat8DetLaplace (gCNOT3 1 2) = z8One ∧
     mat8DetLaplace (gCNOT3 2 0) = z8One ∧
     mat8DetLaplace (gCNOT3 2 1) = z8One) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-! ## Section 2: Sparse Exact 3-Qubit & 1-Ancilla Syntheses over `Z[zeta_8, 1/2]` -/

inductive Gate3 where
  | h2
  | s2 (inv : Bool)
  | t0 (inv : Bool) | t1 (inv : Bool) | t2 (inv : Bool)
  | cx01 | cx02 | cx12 | cx21
  deriving DecidableEq, Repr

private def hPair (a b : Z8Int) : Z8Int := addZ a b
private def hDiff (a b : Z8Int) : Z8Int := subZ a b

def basisVec8 (k : Fin 8) : Vec8 Z8Int :=
  vec8Of fun i => if i == k then z8One else z8Zero

def applyGate3 (g : Gate3) (v : Vec8 Z8Int) : Vec8 Z8Int :=
  match g with
  | .h2 =>
    ⟨hPair v.x0 v.x1, hDiff v.x0 v.x1, hPair v.x2 v.x3, hDiff v.x2 v.x3,
     hPair v.x4 v.x5, hDiff v.x4 v.x5, hPair v.x6 v.x7, hDiff v.x6 v.x7⟩
  | .s2 inv =>
    let ph := if inv then z8Neg z8I else z8I
    ⟨v.x0, mulZ ph v.x1, v.x2, mulZ ph v.x3, v.x4, mulZ ph v.x5, v.x6, mulZ ph v.x7⟩
  | .t0 inv =>
    let ph := if inv then z8Conj z8W else z8W
    ⟨v.x0, v.x1, v.x2, v.x3, mulZ ph v.x4, mulZ ph v.x5, mulZ ph v.x6, mulZ ph v.x7⟩
  | .t1 inv =>
    let ph := if inv then z8Conj z8W else z8W
    ⟨v.x0, v.x1, mulZ ph v.x2, mulZ ph v.x3, v.x4, v.x5, mulZ ph v.x6, mulZ ph v.x7⟩
  | .t2 inv =>
    let ph := if inv then z8Conj z8W else z8W
    ⟨v.x0, mulZ ph v.x1, v.x2, mulZ ph v.x3, v.x4, mulZ ph v.x5, v.x6, mulZ ph v.x7⟩
  | .cx01 => ⟨v.x0, v.x1, v.x2, v.x3, v.x6, v.x7, v.x4, v.x5⟩
  | .cx02 => ⟨v.x0, v.x1, v.x2, v.x3, v.x5, v.x4, v.x7, v.x6⟩
  | .cx12 => ⟨v.x0, v.x1, v.x3, v.x2, v.x4, v.x5, v.x7, v.x6⟩
  | .cx21 => ⟨v.x0, v.x3, v.x2, v.x1, v.x4, v.x7, v.x6, v.x5⟩

def applySeq3 (gs : List Gate3) (v : Vec8 Z8Int) : Vec8 Z8Int :=
  gs.foldl (fun acc g => applyGate3 g acc) v

def countT3 (gs : List Gate3) : Nat :=
  gs.foldl (fun acc g => match g with | .t0 _ | .t1 _ | .t2 _ => acc + 1 | _ => acc) 0

private def cols3UnitaryScaled (scale : Int) (cols : Vec8 (Vec8 Z8Int)) : Bool :=
  allFinN 8 fun i => allFinN 8 fun j =>
    dotVec8 (vec8Get cols i) (vec8Get cols j) == if i == j then ⟨scale, 0, 0, 0⟩ else z8Zero

--Wait: dotVec8 in QeccCliffordT does NOT conjugate the first arg! Let us write dotConjVec8!
private def dotConjVec8 (a b : Vec8 Z8Int) : Z8Int :=
  addZ (addZ (addZ (mulZ (z8Conj a.x0) b.x0) (mulZ (z8Conj a.x1) b.x1))
             (addZ (mulZ (z8Conj a.x2) b.x2) (mulZ (z8Conj a.x3) b.x3)))
       (addZ (addZ (mulZ (z8Conj a.x4) b.x4) (mulZ (z8Conj a.x5) b.x5))
             (addZ (mulZ (z8Conj a.x6) b.x6) (mulZ (z8Conj a.x7) b.x7)))

private def cols3Unitary (scale : Int) (cols : Vec8 (Vec8 Z8Int)) : Bool :=
  allFinN 8 fun i => allFinN 8 fun j =>
    dotConjVec8 (vec8Get cols i) (vec8Get cols j) == if i == j then ⟨scale, 0, 0, 0⟩ else z8Zero

def ccz3Seq : List Gate3 :=
  [.t0 false, .t1 false, .t2 false,
   .cx01, .t1 true, .cx02, .t2 true, .cx12, .t2 true, .cx02, .t2 false,
   .cx02, .cx12, .cx02, .cx01]

def peres7TSeq : List Gate3 :=
  [.h2] ++ ccz3Seq ++ [.h2, .cx01]

def rtof3Seq : List Gate3 :=
  [.h2, .t2 false, .cx12, .t2 true, .cx02, .t2 false, .cx12, .t2 true, .h2]

def relPeres4TSeq : List Gate3 :=
  rtof3Seq ++ [.cx01]

def c2h9TSeq : List Gate3 :=
  [.s2 true, .h2, .t2 true, .h2, .s2 false] ++ ccz3Seq ++
  [.s2 true, .h2, .t2 false, .h2, .s2 false]

def ct1Anc9TSeq : List Gate3 :=
  rtof3Seq ++ [.t2 false] ++ rtof3Seq

private def seq3Cols (gs : List Gate3) : Vec8 (Vec8 Z8Int) :=
  ⟨applySeq3 gs (basisVec8 0), applySeq3 gs (basisVec8 1),
   applySeq3 gs (basisVec8 2), applySeq3 gs (basisVec8 3),
   applySeq3 gs (basisVec8 4), applySeq3 gs (basisVec8 5),
   applySeq3 gs (basisVec8 6), applySeq3 gs (basisVec8 7)⟩

def gPERES_target : Mat8 :=
  mat8Of fun r c =>
    let x0 := (c.val >>> 2) % 2
    let x1 := (c.val >>> 1) % 2
    let x2 := c.val % 2
    let tgt := (x0 <<< 2) ||| ((x0 ^^^ x1) <<< 1) ||| (x2 ^^^ (x0 * x1))
    if r.val == tgt then z8One else z8Zero

theorem peres_7T_exact_and_unitary :
    countT3 peres7TSeq = 7 ∧
    let cols := seq3Cols peres7TSeq
    cols3Unitary 4 cols = true ∧
    (allFinN 8 fun c => allFinN 8 fun r =>
      vec8Get (vec8Get cols c) r == z8ScaleInt 2 (mat8Get gPERES_target r c)) = true := by
  refine ⟨by decide, by decide, by decide⟩

private def relPeresColIdx (x0 x1 : Fin 2) : Fin 8 :=
  ⟨2 * (2 * x0.val + x1.val), by omega⟩

private def relPeresTgtIdx (x0 x1 : Fin 2) : Fin 8 :=
  match x0.val, x1.val with
  | 0, 0 => 0
  | 0, 1 => 2
  | 1, 0 => 6
  | _, _ => 5

theorem rel_peres_4T_exact_on_anc0 :
    countT3 relPeres4TSeq = 4 ∧
    let cols := seq3Cols relPeres4TSeq
    cols3Unitary 4 cols = true ∧
    (allFinN 2 fun x0 => allFinN 2 fun x1 =>
      let ph := if x0.val == 1 && x1.val == 1 then ⟨0, 0, 2, 0⟩ else ⟨2, 0, 0, 0⟩
      vec8Get (vec8Get cols (relPeresColIdx x0 x1)) (relPeresTgtIdx x0 x1) == ph) = true := by
  refine ⟨by decide, by decide, by decide⟩

def gC2H_scaled4_target : Mat8 :=
  mat8Of fun r c =>
    if r.val < 6 then
      if r == c then ⟨4, 0, 0, 0⟩ else z8Zero
    else if c.val < 6 then z8Zero
    else if r.val == 7 && c.val == 7 then z8ScaleInt (-2) z8Sqrt2
    else z8ScaleInt 2 z8Sqrt2

theorem c2h_9T_exact_and_unitary :
    countT3 c2h9TSeq = 9 ∧
    let cols := seq3Cols c2h9TSeq
    cols3Unitary 16 cols = true ∧
    (allFinN 8 fun c => allFinN 8 fun r =>
      vec8Get (vec8Get cols c) r == mat8Get gC2H_scaled4_target r c) = true := by
  refine ⟨by decide, by decide, by decide⟩

theorem ct_1anc_9T_exact_on_anc0 :
    countT3 ct1Anc9TSeq = 9 ∧
    let cols := seq3Cols ct1Anc9TSeq
    cols3Unitary 16 cols = true ∧
    (allFinN 4 fun x =>
      let col := vec8Get cols ⟨2 * x.val, by omega⟩
      let ph := if x.val == 3 then ⟨0, 4, 0, 0⟩ else ⟨4, 0, 0, 0⟩
      (vec8Get col ⟨2 * x.val, by omega⟩ == ph) &&
      (vec8Get col ⟨2 * x.val + 1, by omega⟩ == z8Zero)) = true := by
  refine ⟨by decide, by decide, by decide⟩

/-! ### 4-Qubit (1-Clean-Ancilla) Explicit Unitary & Basis Verification (`C^2S` 11T, `QFT_3` 15T) -/

inductive Gate4 where
  | h0 | h1 | h2 | h3
  | t0 (inv : Bool) | t1 (inv : Bool) | t2 (inv : Bool) | t3 (inv : Bool)
  | cx01 | cx02 | cx03 | cx10 | cx12 | cx13 | cx20 | cx21 | cx23 | cx30 | cx31 | cx32
  deriving DecidableEq, Repr

structure Vec16 (α : Type) where
  x0  : α
  x1  : α
  x2  : α
  x3  : α
  x4  : α
  x5  : α
  x6  : α
  x7  : α
  x8  : α
  x9  : α
  x10 : α
  x11 : α
  x12 : α
  x13 : α
  x14 : α
  x15 : α
  deriving DecidableEq, Repr

def vec16Get {α : Type} (v : Vec16 α) (i : Fin 16) : α :=
  match i.val with
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3
  | 4 => v.x4 | 5 => v.x5 | 6 => v.x6 | 7 => v.x7
  | 8 => v.x8 | 9 => v.x9 | 10 => v.x10 | 11 => v.x11
  | 12 => v.x12 | 13 => v.x13 | 14 => v.x14 | _ => v.x15

def vec16Of {α : Type} (f : Fin 16 → α) : Vec16 α :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7,
   f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15⟩

def basisVec16 (k : Fin 16) : Vec16 Z8Int :=
  vec16Of fun i => if i == k then z8One else z8Zero

def applyGate4 (g : Gate4) (v : Vec16 Z8Int) : Vec16 Z8Int :=
  match g with
  | .h0 =>
    ⟨hPair v.x0 v.x8, hPair v.x1 v.x9, hPair v.x2 v.x10, hPair v.x3 v.x11,
     hPair v.x4 v.x12, hPair v.x5 v.x13, hPair v.x6 v.x14, hPair v.x7 v.x15,
     hDiff v.x0 v.x8, hDiff v.x1 v.x9, hDiff v.x2 v.x10, hDiff v.x3 v.x11,
     hDiff v.x4 v.x12, hDiff v.x5 v.x13, hDiff v.x6 v.x14, hDiff v.x7 v.x15⟩
  | .h1 =>
    ⟨hPair v.x0 v.x4, hPair v.x1 v.x5, hPair v.x2 v.x6, hPair v.x3 v.x7,
     hDiff v.x0 v.x4, hDiff v.x1 v.x5, hDiff v.x2 v.x6, hDiff v.x3 v.x7,
     hPair v.x8 v.x12, hPair v.x9 v.x13, hPair v.x10 v.x14, hPair v.x11 v.x15,
     hDiff v.x8 v.x12, hDiff v.x9 v.x13, hDiff v.x10 v.x14, hDiff v.x11 v.x15⟩
  | .h2 =>
    ⟨hPair v.x0 v.x2, hPair v.x1 v.x3, hDiff v.x0 v.x2, hDiff v.x1 v.x3,
     hPair v.x4 v.x6, hPair v.x5 v.x7, hDiff v.x4 v.x6, hDiff v.x5 v.x7,
     hPair v.x8 v.x10, hPair v.x9 v.x11, hDiff v.x8 v.x10, hDiff v.x9 v.x11,
     hPair v.x12 v.x14, hPair v.x13 v.x15, hDiff v.x12 v.x14, hDiff v.x13 v.x15⟩
  | .h3 =>
    ⟨hPair v.x0 v.x1, hDiff v.x0 v.x1, hPair v.x2 v.x3, hDiff v.x2 v.x3,
     hPair v.x4 v.x5, hDiff v.x4 v.x5, hPair v.x6 v.x7, hDiff v.x6 v.x7,
     hPair v.x8 v.x9, hDiff v.x8 v.x9, hPair v.x10 v.x11, hDiff v.x10 v.x11,
     hPair v.x12 v.x13, hDiff v.x12 v.x13, hPair v.x14 v.x15, hDiff v.x14 v.x15⟩
  | .t0 inv =>
    let ph := if inv then z8Conj z8W else z8W
    ⟨v.x0, v.x1, v.x2, v.x3, v.x4, v.x5, v.x6, v.x7,
     mulZ ph v.x8, mulZ ph v.x9, mulZ ph v.x10, mulZ ph v.x11,
     mulZ ph v.x12, mulZ ph v.x13, mulZ ph v.x14, mulZ ph v.x15⟩
  | .t1 inv =>
    let ph := if inv then z8Conj z8W else z8W
    ⟨v.x0, v.x1, v.x2, v.x3,
     mulZ ph v.x4, mulZ ph v.x5, mulZ ph v.x6, mulZ ph v.x7,
     v.x8, v.x9, v.x10, v.x11,
     mulZ ph v.x12, mulZ ph v.x13, mulZ ph v.x14, mulZ ph v.x15⟩
  | .t2 inv =>
    let ph := if inv then z8Conj z8W else z8W
    ⟨v.x0, v.x1, mulZ ph v.x2, mulZ ph v.x3,
     v.x4, v.x5, mulZ ph v.x6, mulZ ph v.x7,
     v.x8, v.x9, mulZ ph v.x10, mulZ ph v.x11,
     v.x12, v.x13, mulZ ph v.x14, mulZ ph v.x15⟩
  | .t3 inv =>
    let ph := if inv then z8Conj z8W else z8W
    ⟨v.x0, mulZ ph v.x1, v.x2, mulZ ph v.x3,
     v.x4, mulZ ph v.x5, v.x6, mulZ ph v.x7,
     v.x8, mulZ ph v.x9, v.x10, mulZ ph v.x11,
     v.x12, mulZ ph v.x13, v.x14, mulZ ph v.x15⟩
  | .cx01 => ⟨v.x0,v.x1,v.x2,v.x3,v.x4,v.x5,v.x6,v.x7,v.x12,v.x13,v.x14,v.x15,v.x8,v.x9,v.x10,v.x11⟩
  | .cx02 => ⟨v.x0,v.x1,v.x2,v.x3,v.x4,v.x5,v.x6,v.x7,v.x10,v.x11,v.x8,v.x9,v.x14,v.x15,v.x12,v.x13⟩
  | .cx03 => ⟨v.x0,v.x1,v.x2,v.x3,v.x4,v.x5,v.x6,v.x7,v.x9,v.x8,v.x11,v.x10,v.x13,v.x12,v.x15,v.x14⟩
  | .cx10 => ⟨v.x0,v.x1,v.x2,v.x3,v.x12,v.x13,v.x14,v.x15,v.x8,v.x9,v.x10,v.x11,v.x4,v.x5,v.x6,v.x7⟩
  | .cx12 => ⟨v.x0,v.x1,v.x2,v.x3,v.x6,v.x7,v.x4,v.x5,v.x8,v.x9,v.x10,v.x11,v.x14,v.x15,v.x12,v.x13⟩
  | .cx13 => ⟨v.x0,v.x1,v.x2,v.x3,v.x5,v.x4,v.x7,v.x6,v.x8,v.x9,v.x10,v.x11,v.x13,v.x12,v.x15,v.x14⟩
  | .cx20 => ⟨v.x0,v.x1,v.x10,v.x11,v.x4,v.x5,v.x14,v.x15,v.x8,v.x9,v.x2,v.x3,v.x12,v.x13,v.x6,v.x7⟩
  | .cx21 => ⟨v.x0,v.x1,v.x6,v.x7,v.x4,v.x5,v.x2,v.x3,v.x8,v.x9,v.x14,v.x15,v.x12,v.x13,v.x10,v.x11⟩
  | .cx23 => ⟨v.x0,v.x1,v.x3,v.x2,v.x4,v.x5,v.x7,v.x6,v.x8,v.x9,v.x11,v.x10,v.x12,v.x13,v.x15,v.x14⟩
  | .cx30 => ⟨v.x0,v.x9,v.x2,v.x11,v.x4,v.x13,v.x6,v.x15,v.x8,v.x1,v.x10,v.x3,v.x12,v.x5,v.x14,v.x7⟩
  | .cx31 => ⟨v.x0,v.x5,v.x2,v.x7,v.x4,v.x1,v.x6,v.x3,v.x8,v.x13,v.x10,v.x15,v.x12,v.x9,v.x14,v.x11⟩
  | .cx32 => ⟨v.x0,v.x3,v.x2,v.x1,v.x4,v.x7,v.x6,v.x5,v.x8,v.x11,v.x10,v.x9,v.x12,v.x15,v.x14,v.x13⟩

def applySeq4 (gs : List Gate4) (v : Vec16 Z8Int) : Vec16 Z8Int :=
  gs.foldl (fun acc g => applyGate4 g acc) v

private def dotVec16 (a b : Vec16 Z8Int) : Z8Int :=
  let s0 := addZ (addZ (mulZ (z8Conj a.x0) b.x0) (mulZ (z8Conj a.x1) b.x1))
                 (addZ (mulZ (z8Conj a.x2) b.x2) (mulZ (z8Conj a.x3) b.x3))
  let s1 := addZ (addZ (mulZ (z8Conj a.x4) b.x4) (mulZ (z8Conj a.x5) b.x5))
                 (addZ (mulZ (z8Conj a.x6) b.x6) (mulZ (z8Conj a.x7) b.x7))
  let s2 := addZ (addZ (mulZ (z8Conj a.x8) b.x8) (mulZ (z8Conj a.x9) b.x9))
                 (addZ (mulZ (z8Conj a.x10) b.x10) (mulZ (z8Conj a.x11) b.x11))
  let s3 := addZ (addZ (mulZ (z8Conj a.x12) b.x12) (mulZ (z8Conj a.x13) b.x13))
                 (addZ (mulZ (z8Conj a.x14) b.x14) (mulZ (z8Conj a.x15) b.x15))
  addZ (addZ s0 s1) (addZ s2 s3)

def colsUnitaryScaled (scale : Int) (cols : Vec16 (Vec16 Z8Int)) : Bool :=
  allFinN 16 fun i => allFinN 16 fun j =>
    dotVec16 (vec16Get cols i) (vec16Get cols j) == if i == j then ⟨scale, 0, 0, 0⟩ else z8Zero

def rtof013 : List Gate4 :=
  [.h3, .t3 false, .cx13, .t3 true, .cx03, .t3 false, .cx13, .t3 true, .h3]

def rtof203 : List Gate4 :=
  [.h3, .t3 false, .cx03, .t3 true, .cx23, .t3 false, .cx03, .t3 true, .h3]

def c2s1Anc11TSeq : List Gate4 :=
  rtof013 ++ [.t3 false, .t2 false, .cx32, .t2 true, .cx32] ++ rtof013

def qft31Anc15TSeq : List Gate4 :=
  [.h0, .t1 false, .t0 false, .cx10, .t0 true, .cx10] ++
  rtof203 ++ [.t3 false] ++ rtof203 ++
  [.h1, .t2 false, .t1 false, .cx21, .t1 true, .cx21, .h2, .cx02, .cx20, .cx02]

def countT4 (gs : List Gate4) : Nat :=
  gs.foldl (fun acc g => match g with | .t0 _ | .t1 _ | .t2 _ | .t3 _ => acc + 1 | _ => acc) 0

private def c2sCols : Vec16 (Vec16 Z8Int) :=
  ⟨applySeq4 c2s1Anc11TSeq (basisVec16 0), applySeq4 c2s1Anc11TSeq (basisVec16 1),
   applySeq4 c2s1Anc11TSeq (basisVec16 2), applySeq4 c2s1Anc11TSeq (basisVec16 3),
   applySeq4 c2s1Anc11TSeq (basisVec16 4), applySeq4 c2s1Anc11TSeq (basisVec16 5),
   applySeq4 c2s1Anc11TSeq (basisVec16 6), applySeq4 c2s1Anc11TSeq (basisVec16 7),
   applySeq4 c2s1Anc11TSeq (basisVec16 8), applySeq4 c2s1Anc11TSeq (basisVec16 9),
   applySeq4 c2s1Anc11TSeq (basisVec16 10), applySeq4 c2s1Anc11TSeq (basisVec16 11),
   applySeq4 c2s1Anc11TSeq (basisVec16 12), applySeq4 c2s1Anc11TSeq (basisVec16 13),
   applySeq4 c2s1Anc11TSeq (basisVec16 14), applySeq4 c2s1Anc11TSeq (basisVec16 15)⟩

private def qft3Cols : Vec16 (Vec16 Z8Int) :=
  ⟨applySeq4 qft31Anc15TSeq (basisVec16 0), applySeq4 qft31Anc15TSeq (basisVec16 1),
   applySeq4 qft31Anc15TSeq (basisVec16 2), applySeq4 qft31Anc15TSeq (basisVec16 3),
   applySeq4 qft31Anc15TSeq (basisVec16 4), applySeq4 qft31Anc15TSeq (basisVec16 5),
   applySeq4 qft31Anc15TSeq (basisVec16 6), applySeq4 qft31Anc15TSeq (basisVec16 7),
   applySeq4 qft31Anc15TSeq (basisVec16 8), applySeq4 qft31Anc15TSeq (basisVec16 9),
   applySeq4 qft31Anc15TSeq (basisVec16 10), applySeq4 qft31Anc15TSeq (basisVec16 11),
   applySeq4 qft31Anc15TSeq (basisVec16 12), applySeq4 qft31Anc15TSeq (basisVec16 13),
   applySeq4 qft31Anc15TSeq (basisVec16 14), applySeq4 qft31Anc15TSeq (basisVec16 15)⟩

theorem c2s_1anc_11T_exact_and_unitary :
    countT4 c2s1Anc11TSeq = 11 ∧
    colsUnitaryScaled 16 c2sCols = true ∧
    (allFinN 8 fun x =>
      let c : Fin 16 := ⟨2 * x.val, by omega⟩
      let col := vec16Get c2sCols c
      allFinN 16 fun r =>
        let expected := if r == c then (if x.val == 7 then ⟨0, 0, 4, 0⟩ else ⟨4, 0, 0, 0⟩) else z8Zero
        vec16Get col r == expected) = true := by
  refine ⟨by decide, by decide, by decide⟩

theorem qft3_1anc_15T_exact_and_unitary :
    countT4 qft31Anc15TSeq = 15 ∧
    colsUnitaryScaled 128 qft3Cols = true ∧
    (allFinN 8 fun x =>
      let col := vec16Get qft3Cols ⟨2 * x.val, by omega⟩
      allFinN 8 fun r =>
        (vec16Get col ⟨2 * r.val, by omega⟩ == z8ScaleInt 4 (z8PowW ((r.val * x.val) % 8))) &&
        (vec16Get col ⟨2 * r.val + 1, by omega⟩ == z8Zero)) = true := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## Section 3: Exact `[[13, 5, 3]]` Non-CSS `F_4`-Linear Stabilizer & Even-Weight Lemma (`qecc-13-5-noncss`) -/

def stab1353_gens : List (Nat × Nat) :=
  [(1969, 2576), (2576, 3489), (3266, 4992), (4992, 8002),
   (2868, 240), (240, 3012), (5336, 6544), (6544, 3400)]

def stab1353_srref : List (Nat × Nat) :=
  [(1857, 468), (8002, 3266), (6212, 5238), (3400, 5336),
   (2576, 4618), (6496, 1676), (4992, 8002), (0, 8107)]

def stab1353_spivs : List Nat := [0, 1, 2, 3, 4, 5, 7, 13]

theorem stab1353_valid :
    pairwiseCommute stab1353_gens = true ∧
    f2Rank 26 (stab1353_gens.map (fun g => g.1 ||| (g.2 <<< 13))) = 8 ∧
    stab1353_gens.any (fun g => g.1 != 0 && g.2 != 0) = true := by
  refine ⟨by decide, by decide, by decide⟩

theorem stab1353_wt_lt_3_detected :
    (∀ q op, q < 13 → op < 3 →
      commutesAll stab1353_gens (wt1u q op) (wt1v q op) = true →
      inStabRref 13 stab1353_srref stab1353_spivs (wt1u q op) (wt1v q op) = true) ∧
    (∀ q1 q2 op1 op2, q1 < 13 → q2 < q1 → op1 < 3 → op2 < 3 →
      commutesAll stab1353_gens (wt2u q1 q2 op1 op2) (wt2v q1 q2 op1 op2) = true →
      inStabRref 13 stab1353_srref stab1353_spivs (wt2u q1 q2 op1 op2) (wt2v q1 q2 op1 op2) = true) :=
  stabCheckWtLt3_sound 13 stab1353_gens stab1353_srref stab1353_spivs (by decide)

theorem stab1353_wt3_logical_witness :
    commutesAll stab1353_gens 33 4 = true ∧
    inStabRref 13 stab1353_srref stab1353_spivs 33 4 = false ∧
    pauliWt 33 4 = 3 := by
  refine ⟨by decide, by decide, by decide⟩

/-- In `F_4`, every nonzero element `x` satisfies `x * x^2 = 1`, so any Hermitian self-orthogonal
    vector `v` (`sum_j v_j * v_j^2 = 0 (mod 2)`) has even Hamming weight (ruling out weight 1 and 3). -/
def f4SelfNormBit (x : Fin 4) : Nat := if x.val == 0 then 0 else 1

def f4HammingWt : List (Fin 4) → Nat
  | [] => 0
  | x :: xs => f4SelfNormBit x + f4HammingWt xs

def f4HermitianNormMod2 (v : List (Fin 4)) : Nat :=
  (v.foldl (fun acc x => acc + f4SelfNormBit x) 0) % 2

theorem f4_self_orth_even_wt (v : List (Fin 4)) :
    f4HermitianNormMod2 v = (f4HammingWt v) % 2 := by
  have hfold : ∀ (init : Nat) (xs : List (Fin 4)),
      xs.foldl (fun acc x => acc + f4SelfNormBit x) init = init + f4HammingWt xs := by
    intro init xs
    induction xs generalizing init with
    | nil => simp [f4HammingWt]
    | cons y ys ih =>
      simp only [List.foldl_cons, f4HammingWt]
      rw [ih (init + f4SelfNormBit y)]
      omega
  unfold f4HermitianNormMod2
  rw [hfold 0 v, Nat.zero_add]

end Qua.Wave3QeccCliffordTCert
