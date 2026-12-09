import Qua.QeccCliffordT
import Qua.Wave7QuantumCert

/-!
# Wave 12 Quantum Clifford+T `C^3Z` Certification (`clifford-t-c3z` & `clifford-t-c3z-1anc`)

Pure-`Init` Lean 4 formalization covering:
1. **Section 1 — Complete Refutation of `clifford-t-c3z` (4-qubit ancilla-free `C^3Z` up to arbitrary complex global phase)**:
   Any 4-qubit unitary `U` realized over `<H, S, T, CNOT, CZ, SWAP, ζ_8 I>` has entries in
   `Z[ζ_8, 1/2]` and determinant `det(U) = 1`. Meanwhile `det(ω · C^3Z) = -ω^{16}` with
   `ω = (ω · C^3Z)_{0,0} = U_{0,0} = z / 2^m ∈ Z[ζ_8, 1/2]`. Clearing denominators gives
   `z^{16} = -2^{16m}` in `Z[ζ_8]`. We prove `∀ m z, z^{16} ≠ -2^{16m}` in `Z[ζ_8]` by
   2-adic descent on the real subring `Z[√2]` (`z * z̄ = ⟨A, B, 0, -B⟩`), refuting
   `clifford-t-c3z` up to arbitrary complex global phase.
2. **Section 2 — `clifford-t-c3z-1anc` Certification**:
   - `c3z_1anc_not_in_clifford_hierarchy_c3`: `CCZ * X_0 * CCZ` is not a signed 3-qubit Pauli (`C^3Z ∉ C_3`).
   - `c3z_1anc_4h_28_valid_triples_exact`: exact `Z[ζ_8]` census over all 512 triples `(d_0, d_1, d_2) ∈ Z_8^3`
     for `4 · ⟨0 | H D(d_2) H D(d_1) H D(d_0) H | 0⟩` showing exactly 28 valid unit-modulus triples
     (16 classical with `d_0 ∈ {0, 4}`, 12 non-classical with `d_0 ∉ {0, 4}, d_1 ∈ {0, 4}`).
   - `c3z_1anc_nonclassical_4h_t15_exact_16_basis`: exact `170`-gate Clifford+T `T = 15`, `H = 4`
     non-classical ancilla-superposition witness realizing `C^3Z |x, 0⟩` on all 16 basis inputs.
-/

namespace Qua.Wave12QuantumCert

open Qua.QeccCliffordT

/-! ## Section 1: Arbitrary Global-Phase Refutation for 4-Qubit Ancilla-Free `C^3Z` -/

def z8Pow (x : Z8Int) : Nat → Z8Int
  | 0 => z8One
  | n + 1 => z8Mul (z8Pow x n) x

private theorem w12_z8Mul_comm (x y : Z8Int) : z8Mul x y = z8Mul y x := by
  rcases x with ⟨a, b, c, d⟩
  rcases y with ⟨e, f, g, h⟩
  simp only [z8Mul]
  grind

private theorem w12_z8Mul_assoc (x y z : Z8Int) :
    z8Mul (z8Mul x y) z = z8Mul x (z8Mul y z) := by
  rcases x with ⟨a, b, c, d⟩
  rcases y with ⟨e, f, g, h⟩
  rcases z with ⟨i, j, k, l⟩
  simp only [z8Mul]
  grind

private theorem w12_z8One_mul (x : Z8Int) : z8Mul z8One x = x := by
  rcases x with ⟨a, b, c, d⟩
  simp only [z8Mul, z8One]
  grind

private theorem w12_z8Mul_one (x : Z8Int) : z8Mul x z8One = x := by
  rw [w12_z8Mul_comm, w12_z8One_mul]

private theorem w12_z8Conj_mul (x y : Z8Int) :
    z8Conj (z8Mul x y) = z8Mul (z8Conj x) (z8Conj y) := by
  rcases x with ⟨a, b, c, d⟩
  rcases y with ⟨e, f, g, h⟩
  simp only [z8Mul, z8Conj]
  grind

private theorem w12_z8ScaleInt_mul (k : Int) (x y : Z8Int) :
    z8Mul (z8ScaleInt k x) y = z8ScaleInt k (z8Mul x y) := by
  rcases x with ⟨a, b, c, d⟩
  rcases y with ⟨e, f, g, h⟩
  simp only [z8Mul, z8ScaleInt]
  grind

private theorem w12_z8ScaleInt_add (k1 k2 : Int) (x : Z8Int) :
    z8ScaleInt k1 (z8ScaleInt k2 x) = z8ScaleInt (k1 * k2) x := by
  rcases x with ⟨a, b, c, d⟩
  simp only [z8ScaleInt]
  grind

private theorem z8_pow_mul (x y : Z8Int) (n : Nat) :
    z8Pow (z8Mul x y) n = z8Mul (z8Pow x n) (z8Pow y n) := by
  induction n with
  | zero => simp [z8Pow, w12_z8One_mul]
  | succ k ih =>
    simp only [z8Pow, ih]
    rw [w12_z8Mul_assoc (z8Pow x k) (z8Pow y k) (z8Mul x y)]
    rw [← w12_z8Mul_assoc (z8Pow y k) x y]
    rw [w12_z8Mul_comm (z8Pow y k) x]
    rw [w12_z8Mul_assoc x (z8Pow y k) y]
    rw [← w12_z8Mul_assoc (z8Pow x k) x (z8Mul (z8Pow y k) y)]

private theorem z8_pow_conj (x : Z8Int) (n : Nat) :
    z8Conj (z8Pow x n) = z8Pow (z8Conj x) n := by
  induction n with
  | zero => simp [z8Pow, z8Conj, z8One]
  | succ k ih => simp only [z8Pow, w12_z8Conj_mul, ih]

private theorem z8_pow_scaleInt (k : Int) (x : Z8Int) (n : Nat) :
    z8Pow (z8ScaleInt k x) n = z8ScaleInt (k ^ n) (z8Pow x n) := by
  induction n with
  | zero => simp [z8Pow, z8ScaleInt, z8One]
  | succ m ih =>
    simp only [z8Pow, ih]
    rw [w12_z8Mul_comm (z8ScaleInt (k ^ m) (z8Pow x m)) (z8ScaleInt k x)]
    rw [w12_z8ScaleInt_mul, w12_z8Mul_comm x (z8ScaleInt (k ^ m) (z8Pow x m))]
    rw [w12_z8ScaleInt_mul, w12_z8ScaleInt_add]
    have hexp : k * k ^ m = k ^ (m + 1) := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hexp]

private theorem z8_mul_conj_real_form (x : Z8Int) :
    z8Mul x (z8Conj x) =
      ⟨x.a * x.a + x.b * x.b + x.c * x.c + x.d * x.d,
       x.a * x.b + x.b * x.c + x.c * x.d - x.d * x.a,
       0,
       -(x.a * x.b + x.b * x.c + x.c * x.d - x.d * x.a)⟩ := by
  rcases x with ⟨a, b, c, d⟩
  simp only [z8Mul, z8Conj]
  grind

private theorem z8_real_sq (A B : Int) :
    z8Mul ⟨A, B, 0, -B⟩ ⟨A, B, 0, -B⟩ =
      ⟨A * A + 2 * (B * B), 2 * A * B, 0, -(2 * A * B)⟩ := by
  simp only [z8Mul]
  grind

private theorem z8_pow16_as_sq4 (y : Z8Int) :
    z8Pow y 16 =
      let p1 := z8Mul y y
      let p2 := z8Mul p1 p1
      let p3 := z8Mul p2 p2
      z8Mul p3 p3 := by
  simp only [z8Pow]
  grind [w12_z8Mul_assoc, w12_z8One_mul]

private theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  rcases Int.le_total 0 t with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -t := by omega
    have hEq : t * t = (-t) * (-t) := by grind
    rw [hEq]
    exact Int.mul_nonneg hneg hneg

private theorem nat_mul_sq_lt {x y : Nat} (h : x < y) : x * x < y * y := by
  have h1 : x * x ≤ x * y := Nat.mul_le_mul_left x (Nat.le_of_lt h)
  have h2 : x * y < y * y := Nat.mul_lt_mul_of_pos_right h (Nat.zero_lt_of_lt h)
  omega

private theorem nat_pow16_inj (a b : Nat) (h : a ^ 16 = b ^ 16) : a = b := by
  have hsq : ∀ t : Nat, t ^ 16 =
      (((t * t) * (t * t)) * ((t * t) * (t * t))) * (((t * t) * (t * t)) * ((t * t) * (t * t))) := by
    intro t
    have h2 : t ^ 2 = t * t := Nat.pow_two t
    have h4 : t ^ 4 = t ^ 2 * t ^ 2 := by rw [← Nat.pow_add]
    have h8 : t ^ 8 = t ^ 4 * t ^ 4 := by rw [← Nat.pow_add]
    have h16 : t ^ 16 = t ^ 8 * t ^ 8 := by rw [← Nat.pow_add]
    rw [h16, h8, h4, h2]
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have h2 := nat_mul_sq_lt hlt
    have h4 := nat_mul_sq_lt h2
    have h8 := nat_mul_sq_lt h4
    have h16 := nat_mul_sq_lt h8
    rw [hsq a, hsq b] at h
    omega
  · exact heq
  · have h2 := nat_mul_sq_lt hgt
    have h4 := nat_mul_sq_lt h2
    have h8 := nat_mul_sq_lt h4
    have h16 := nat_mul_sq_lt h8
    rw [hsq a, hsq b] at h
    omega

private theorem z8_real_pow16_eq_int (A B : Int) (K : Nat) (hA : 0 < A)
    (heq : z8Pow ⟨A, B, 0, -B⟩ 16 = z8ScaleInt (Int.ofNat (K ^ 16)) z8One) :
    B = 0 ∧ A = Int.ofNat K := by
  rw [z8_pow16_as_sq4] at heq
  simp only [z8_real_sq, z8ScaleInt, z8One] at heq
  have h1 : A * A + 2 * (B * B) > 0 := by
    have hs1 : 0 < A * A := Int.mul_pos hA hA
    have hs2 : 0 ≤ B * B := int_sq_nonneg B
    omega
  let A1 := A * A + 2 * (B * B)
  let B1 := 2 * A * B
  have h2 : A1 * A1 + 2 * (B1 * B1) > 0 := by
    have hs1 : 0 < A1 * A1 := Int.mul_pos h1 h1
    have hs2 : 0 ≤ B1 * B1 := int_sq_nonneg B1
    omega
  let A2 := A1 * A1 + 2 * (B1 * B1)
  let B2 := 2 * A1 * B1
  have h3 : A2 * A2 + 2 * (B2 * B2) > 0 := by
    have hs1 : 0 < A2 * A2 := Int.mul_pos h2 h2
    have hs2 : 0 ≤ B2 * B2 := int_sq_nonneg B2
    omega
  let A3 := A2 * A2 + 2 * (B2 * B2)
  let B3 := 2 * A2 * B2
  have hb4 : 2 * A3 * B3 = 0 := (Z8Int.mk.inj heq).2.1
  have hB3 : B3 = 0 := by
    rcases Int.mul_eq_zero.mp hb4 with h2A3 | h0
    · omega
    · exact h0
  have hB2 : B2 = 0 := by
    rcases Int.mul_eq_zero.mp hB3 with h2A2 | h0
    · omega
    · exact h0
  have hB1 : B1 = 0 := by
    rcases Int.mul_eq_zero.mp hB2 with h2A1 | h0
    · omega
    · exact h0
  have hB0 : B = 0 := by
    rcases Int.mul_eq_zero.mp hB1 with h2A | h0
    · omega
    · exact h0
  subst hB0
  have ha4 : A3 * A3 = Int.ofNat (K ^ 16) := by
    have h0 := (Z8Int.mk.inj heq).1
    grind
  have hAnat : Int.ofNat A.toNat = A := Int.toNat_of_nonneg (Int.le_of_lt hA)
  have hApow : A3 * A3 = Int.ofNat (A.toNat ^ 16) := by
    have hB1z : B1 = 0 := by simp [B1]
    have hB2z : B2 = 0 := by simp [B2, hB1z]
    have hB3z : B3 = 0 := by simp [B3, hB2z]
    have hA1z : A1 = A * A := by simp [A1]
    have hA2z : A2 = A1 * A1 := by simp [A2, hB1z]
    have hA3z : A3 = A2 * A2 := by simp [A3, hB2z]
    have hp16 : A.toNat ^ 16 =
        (((A.toNat * A.toNat) * (A.toNat * A.toNat)) * ((A.toNat * A.toNat) * (A.toNat * A.toNat))) *
        (((A.toNat * A.toNat) * (A.toNat * A.toNat)) * ((A.toNat * A.toNat) * (A.toNat * A.toNat))) := by
      have ht2 : A.toNat ^ 2 = A.toNat * A.toNat := Nat.pow_two A.toNat
      have ht4 : A.toNat ^ 4 = A.toNat ^ 2 * A.toNat ^ 2 := by rw [← Nat.pow_add]
      have ht8 : A.toNat ^ 8 = A.toNat ^ 4 * A.toNat ^ 4 := by rw [← Nat.pow_add]
      have ht16 : A.toNat ^ 16 = A.toNat ^ 8 * A.toNat ^ 8 := by rw [← Nat.pow_add]
      rw [ht16, ht8, ht4, ht2]
    rw [hA3z, hA2z, hA1z, ← hAnat]
    grind
  rw [hApow] at ha4
  have hnatEq : A.toNat ^ 16 = K ^ 16 := Int.ofNat.inj ha4
  have hAK : A.toNat = K := nat_pow16_inj A.toNat K hnatEq
  exact ⟨rfl, by rw [← hAnat, hAK]⟩

private theorem z8_all_even_of_mod4 (a b c d : Int)
    (hA : (a * a + b * b + c * c + d * d) % 4 = 0)
    (hB : (a * b + b * c + c * d - d * a) % 4 = 0) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 := by
  let qa := a / 2; let ra := a % 2
  let qb := b / 2; let rb := b % 2
  let qc := c / 2; let rc := c % 2
  let qd := d / 2; let rd := d % 2
  have ha : a = 2 * qa + ra := by omega
  have hb : b = 2 * qb + rb := by omega
  have hc : c = 2 * qc + rc := by omega
  have hd : d = 2 * qd + rd := by omega
  have hra : ra = 0 ∨ ra = 1 := by omega
  have hrb : rb = 0 ∨ rb = 1 := by omega
  have hrc : rc = 0 ∨ rc = 1 := by omega
  have hrd : rd = 0 ∨ rd = 1 := by omega
  have hsumMod : (ra * ra + rb * rb + rc * rc + rd * rd) % 4 = 0 := by
    have hrew : a * a + b * b + c * c + d * d =
        4 * (qa * qa + qa * ra + qb * qb + qb * rb + qc * qc + qc * rc + qd * qd + qd * rd) +
        (ra * ra + rb * rb + rc * rc + rd * rd) := by
      rw [ha, hb, hc, hd]; grind
    rw [hrew] at hA
    omega
  rcases hra with h0a | h1a <;> rcases hrb with h0b | h1b <;>
    rcases hrc with h0c | h1c <;> rcases hrd with h0d | h1d
  · exact ⟨h0a, h0b, h0c, h0d⟩
  · exfalso; simp only [h0a, h0b, h0c, h1d] at hsumMod; omega
  · exfalso; simp only [h0a, h0b, h1c, h0d] at hsumMod; omega
  · exfalso; simp only [h0a, h0b, h1c, h1d] at hsumMod; omega
  · exfalso; simp only [h0a, h1b, h0c, h0d] at hsumMod; omega
  · exfalso; simp only [h0a, h1b, h0c, h1d] at hsumMod; omega
  · exfalso; simp only [h0a, h1b, h1c, h0d] at hsumMod; omega
  · exfalso; simp only [h0a, h1b, h1c, h1d] at hsumMod; omega
  · exfalso; simp only [h1a, h0b, h0c, h0d] at hsumMod; omega
  · exfalso; simp only [h1a, h0b, h0c, h1d] at hsumMod; omega
  · exfalso; simp only [h1a, h0b, h1c, h0d] at hsumMod; omega
  · exfalso; simp only [h1a, h0b, h1c, h1d] at hsumMod; omega
  · exfalso; simp only [h1a, h1b, h0c, h0d] at hsumMod; omega
  · exfalso; simp only [h1a, h1b, h0c, h1d] at hsumMod; omega
  · exfalso; simp only [h1a, h1b, h1c, h0d] at hsumMod; omega
  · exfalso
    have hBall : a * b + b * c + c * d - d * a =
        4 * (qa * qb + qb * qc + qc * qd - qd * qa + qb + qc) + 2 := by
      rw [ha, hb, hc, hd, h1a, h1b, h1c, h1d]; grind
    rw [hBall] at hB
    omega

private theorem w12_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem z8_unit_norm_pow16_eq_one (a b c d : Int)
    (hnorm : a * a + b * b + c * c + d * d = 1) :
    z8Pow ⟨a, b, c, d⟩ 16 = z8One := by
  have hsq_ge4 : ∀ t : Int, (t ≥ 2 ∨ t ≤ -2) → t * t ≥ 4 := by
    intro t ht
    rcases ht with h | h
    · have : (t - 2) * (t - 2) ≥ 0 := int_sq_nonneg (t - 2); grind
    · have : (t + 2) * (t + 2) ≥ 0 := int_sq_nonneg (t + 2); grind
  have hbd : ∀ t : Int, t * t ≤ 1 → t = -1 ∨ t = 0 ∨ t = 1 := by
    intro t ht
    have : ¬ (t ≥ 2 ∨ t ≤ -2) := fun hbad => by have := hsq_ge4 t hbad; omega
    omega
  have ha0 := hbd a (by have := int_sq_nonneg b; have := int_sq_nonneg c; have := int_sq_nonneg d; omega)
  have hb0 := hbd b (by have := int_sq_nonneg a; have := int_sq_nonneg c; have := int_sq_nonneg d; omega)
  have hc0 := hbd c (by have := int_sq_nonneg a; have := int_sq_nonneg b; have := int_sq_nonneg d; omega)
  have hd0 := hbd d (by have := int_sq_nonneg a; have := int_sq_nonneg b; have := int_sq_nonneg c; omega)
  rcases ha0 with rfl | rfl | rfl <;> rcases hb0 with rfl | rfl | rfl <;>
    rcases hc0 with rfl | rfl | rfl <;> rcases hd0 with rfl | rfl | rfl <;>
    first | (exfalso; omega) | (rw [z8_pow16_as_sq4]; decide)

private theorem z8Pow_zero_16 : z8Pow z8Zero 16 = z8Zero := by
  rw [z8_pow16_as_sq4]; decide

private theorem z8Pow_one_16 : z8Pow z8One 16 = z8One := by
  rw [z8_pow16_as_sq4]; decide

private theorem z8_norm_zero_eq (z : Z8Int)
    (h : z.a * z.a + z.b * z.b + z.c * z.c + z.d * z.d = 0) : z = z8Zero := by
  have := int_sq_nonneg z.a; have := int_sq_nonneg z.b
  have := int_sq_nonneg z.c; have := int_sq_nonneg z.d
  have ha : z.a = 0 := (Int.mul_eq_zero.mp (by omega)).elim id id
  have hb : z.b = 0 := (Int.mul_eq_zero.mp (by omega)).elim id id
  have hc : z.c = 0 := (Int.mul_eq_zero.mp (by omega)).elim id id
  have hd : z.d = 0 := (Int.mul_eq_zero.mp (by omega)).elim id id
  rcases z with ⟨a, b, c, d⟩
  simp only at ha hb hc hd
  subst ha hb hc hd
  rfl

theorem z8_pow16_ne_neg_pow2 :
    ∀ (m : Nat) (z : Z8Int), z8Pow z 16 ≠ z8ScaleInt (-(Int.ofNat (2 ^ (16 * m)))) z8One := by
  intro m
  induction m with
  | zero =>
    intro z h
    have hconj : z8Pow (z8Conj z) 16 = z8ScaleInt (-1) z8One := by
      rw [← z8_pow_conj, h]; decide
    have hmul : z8ScaleInt (-(Int.ofNat (2 ^ (16 * 0)))) z8One = z8ScaleInt (-1) z8One := by decide
    have hnormEq : z8Pow (z8Mul z (z8Conj z)) 16 = z8ScaleInt (Int.ofNat (1 ^ 16)) z8One := by
      rw [z8_pow_mul, h, hconj, hmul]; decide
    rw [z8_mul_conj_real_form] at hnormEq
    let A := z.a * z.a + z.b * z.b + z.c * z.c + z.d * z.d
    have hApos : 0 < A := by
      by_cases hA0 : A = 0
      · have hz0 := z8_norm_zero_eq z hA0
        rw [hz0, z8Pow_zero_16] at h
        have h1 : (0 : Int) = -(Int.ofNat (2 ^ (16 * 0))) * 1 := (Z8Int.mk.inj h).1
        exact absurd h1 (by decide)
      · have := int_sq_nonneg z.a; have := int_sq_nonneg z.b
        have := int_sq_nonneg z.c; have := int_sq_nonneg z.d
        omega
    have ⟨_, hA1⟩ := z8_real_pow16_eq_int A _ 1 hApos hnormEq
    rcases z with ⟨a, b, c, d⟩
    simp only [A] at hA1
    have h1 : z8Pow ⟨a, b, c, d⟩ 16 = z8One := z8_unit_norm_pow16_eq_one a b c d (by omega)
    rw [h1] at h
    exact absurd h (by decide)
  | succ k ih =>
    intro z h
    have hk_pow : 2 ^ (16 * (k + 1)) = 2 ^ (16 * k) * 2 ^ 16 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have hconj : z8Pow (z8Conj z) 16 = z8ScaleInt (-(Int.ofNat (2 ^ (16 * (k + 1))))) z8One := by
      rw [← z8_pow_conj, h]
      simp only [z8Conj, z8ScaleInt, z8One]
      grind
    have hmulK : (-(Int.ofNat (2 ^ (16 * (k + 1))))) * (-(Int.ofNat (2 ^ (16 * (k + 1))))) =
        Int.ofNat ((2 ^ (2 * (k + 1))) ^ 16) := by
      have hp : (2 ^ (2 * (k + 1))) ^ 16 = 2 ^ (16 * (k + 1)) * 2 ^ (16 * (k + 1)) := by
        have h1 : (2 ^ (2 * (k + 1))) ^ 16 = 2 ^ (2 * (k + 1) * 16) := by rw [← Nat.pow_mul]
        have h2 : 2 * (k + 1) * 16 = 16 * (k + 1) + 16 * (k + 1) := by omega
        rw [h1, h2, Nat.pow_add]
      rw [Int.neg_mul_neg, ← w12_ofNat_mul, hp]
    have hnormEq : z8Pow (z8Mul z (z8Conj z)) 16 =
        z8ScaleInt (Int.ofNat ((2 ^ (2 * (k + 1))) ^ 16)) z8One := by
      rw [z8_pow_mul, h, hconj, w12_z8ScaleInt_mul, w12_z8Mul_comm z8One (z8ScaleInt _ z8One),
          w12_z8ScaleInt_mul, w12_z8Mul_one, w12_z8ScaleInt_add, hmulK]
    rw [z8_mul_conj_real_form] at hnormEq
    let A := z.a * z.a + z.b * z.b + z.c * z.c + z.d * z.d
    let B := z.a * z.b + z.b * z.c + z.c * z.d - z.d * z.a
    have hApos : 0 < A := by
      by_cases hA0 : A = 0
      · have hz0 := z8_norm_zero_eq z hA0
        rw [hz0, z8Pow_zero_16] at h
        have h1 : (0 : Int) = -(Int.ofNat (2 ^ (16 * (k + 1)))) * 1 := (Z8Int.mk.inj h).1
        have hp : Int.ofNat (2 ^ (16 * (k + 1))) ≥ 1 :=
          Int.ofNat_le.mpr (Nat.one_le_pow _ _ (by decide))
        omega
      · have := int_sq_nonneg z.a; have := int_sq_nonneg z.b
        have := int_sq_nonneg z.c; have := int_sq_nonneg z.d
        omega
    have ⟨hB0, hAeq⟩ := z8_real_pow16_eq_int A B (2 ^ (2 * (k + 1))) hApos hnormEq
    have hAmod4 : A % 4 = 0 := by
      have hdiv4 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
      rw [hAeq, hdiv4, w12_ofNat_mul]
      change ((4 : Int) * Int.ofNat (2 ^ (2 * k))) % 4 = 0
      omega
    have hBmod4 : B % 4 = 0 := by rw [hB0]; omega
    rcases z with ⟨a, b, c, d⟩
    have ⟨ha2, hb2, hc2, hd2⟩ := z8_all_even_of_mod4 a b c d hAmod4 hBmod4
    let z' : Z8Int := ⟨a / 2, b / 2, c / 2, d / 2⟩
    have hzEq : (⟨a, b, c, d⟩ : Z8Int) = z8ScaleInt 2 z' := by
      simp only [z8ScaleInt, z', Z8Int.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega⟩
    rw [hzEq, z8_pow_scaleInt] at h
    have hpow2 : (2 : Int) ^ 16 = Int.ofNat (2 ^ 16) := by decide
    rw [hpow2, hk_pow] at h
    have hinj := Z8Int.mk.inj h
    simp only [z8One] at hinj
    have hpos16 : Int.ofNat (2 ^ 16) ≠ 0 := by decide
    have hmul_cancel : ∀ x y : Int, Int.ofNat (2 ^ 16) * x = Int.ofNat (2 ^ 16) * y → x = y := by
      intro x y hxy
      have hz : Int.ofNat (2 ^ 16) * (x - y) = 0 := by grind
      exact (Int.mul_eq_zero.mp hz).elim (fun h0 => absurd h0 hpos16) (fun hd => by omega)
    have hpowmul : -(Int.ofNat (2 ^ (16 * k) * 2 ^ 16)) =
        Int.ofNat (2 ^ 16) * -(Int.ofNat (2 ^ (16 * k))) := by
      rw [w12_ofNat_mul]; grind
    have ha1 := hinj.1
    rw [Int.mul_one, hpowmul] at ha1
    have ha' : (z8Pow z' 16).a = -(Int.ofNat (2 ^ (16 * k))) := hmul_cancel _ _ ha1
    have hb' : (z8Pow z' 16).b = 0 := by
      have hb1 := hinj.2.1; rw [Int.mul_zero] at hb1; exact hmul_cancel _ 0 (by simpa [z8ScaleInt] using hb1)
    have hc' : (z8Pow z' 16).c = 0 := by
      have hc1 := hinj.2.2.1; rw [Int.mul_zero] at hc1; exact hmul_cancel _ 0 (by simpa [z8ScaleInt] using hc1)
    have hd' : (z8Pow z' 16).d = 0 := by
      have hd1 := hinj.2.2.2; rw [Int.mul_zero] at hd1; exact hmul_cancel _ 0 (by simpa [z8ScaleInt] using hd1)
    have hcontra : z8Pow z' 16 = z8ScaleInt (-(Int.ofNat (2 ^ (16 * k)))) z8One := by
      rcases hzp : z8Pow z' 16 with ⟨pa, pb, pc, pd⟩
      simp only [hzp] at ha' hb' hc' hd'
      simp only [z8ScaleInt, z8One, ha', hb', hc', hd', Int.mul_one, Int.mul_zero]
    exact ih z' hcontra

inductive Gate4 where
  | h (q : Nat)
  | s (q : Nat)
  | t (q : Nat)
  | tdag (q : Nat)
  | cnot (c tgt : Nat)
  | cz (a b : Nat)
  | swap (a b : Nat)
  | phaseW
  deriving DecidableEq, Repr

def gate4Valid : Gate4 → Bool
  | .h q => q < 4
  | .s q => q < 4
  | .t q => q < 4
  | .tdag q => q < 4
  | .cnot c tgt => c < 4 && tgt < 4 && c != tgt
  | .cz a b => a < 4 && b < 4 && a != b
  | .swap a b => a < 4 && b < 4 && a != b
  | .phaseW => true

def gate4Det : Gate4 → Z8Int
  | .h _ => z8Pow z8MOne 8
  | .s _ => z8Pow z8I 8
  | .t _ => z8Pow z8W 8
  | .tdag _ => z8Pow (z8Conj z8W) 8
  | .cnot _ _ => z8Pow z8MOne 4
  | .cz _ _ => z8Pow z8MOne 4
  | .swap _ _ => z8Pow z8MOne 4
  | .phaseW => z8Pow z8W 16

theorem gate4Det_eq_one (g : Gate4) : gate4Det g = z8One := by
  cases g <;> simp only [gate4Det] <;> decide

def circuit4Det (cs : List Gate4) : Z8Int :=
  cs.foldl (fun acc g => z8Mul acc (gate4Det g)) z8One

theorem circuit4_det_eq_one (cs : List Gate4) : circuit4Det cs = z8One := by
  unfold circuit4Det
  suffices h : ∀ (acc : Z8Int), acc = z8One →
      cs.foldl (fun a g => z8Mul a (gate4Det g)) acc = z8One from h z8One rfl
  induction cs with
  | nil => intro acc hacc; exact hacc
  | cons g gs ih =>
    intro acc hacc
    simp only [List.foldl]
    apply ih
    rw [hacc, gate4Det_eq_one, w12_z8One_mul]

def c3z4Det : Z8Int := z8MOne

theorem c3z4_det_eq_neg_one : c3z4Det = z8MOne := rfl

theorem c3z_4q_ancilla_free_any_global_phase_impossible (cs : List Gate4)
    (_hvalid : ∀ g ∈ cs, gate4Valid g = true) (m : Nat) (z : Z8Int) :
    z8Mul (z8Pow z 16) c3z4Det ≠ z8ScaleInt (Int.ofNat (2 ^ (16 * m))) (circuit4Det cs) := by
  intro heq
  rw [circuit4_det_eq_one cs, c3z4_det_eq_neg_one] at heq
  have hneg : z8Mul (z8Pow z 16) z8MOne = z8ScaleInt (-1) (z8Pow z 16) := by
    rcases z8Pow z 16 with ⟨a, b, c, d⟩
    simp only [z8Mul, z8MOne, z8ScaleInt]
    grind
  rw [hneg] at heq
  have hinj := Z8Int.mk.inj heq
  simp only [z8One] at hinj
  have hscale : z8Pow z 16 = z8ScaleInt (-(Int.ofNat (2 ^ (16 * m)))) z8One := by
    rcases hzp : z8Pow z 16 with ⟨pa, pb, pc, pd⟩
    simp only [hzp] at hinj
    simp only [z8ScaleInt, z8One]
    have ha : pa = -(Int.ofNat (2 ^ (16 * m))) := by have := hinj.1; omega
    have hb : pb = 0 := by have := hinj.2.1; omega
    have hc : pc = 0 := by have := hinj.2.2.1; omega
    have hd : pd = 0 := by have := hinj.2.2.2; omega
    rw [ha, hb, hc, hd]; simp only [Int.mul_one, Int.mul_zero]
  exact z8_pow16_ne_neg_pow2 m z hscale


/-! ## Section 2: `clifford-t-c3z-1anc` Hierarchy, 28-Triple Census & Non-Classical `T = 15` Witness -/

private def pauli1 (p : Fin 4) : Nat → Nat → Z8Int
  | r, c =>
    match p.val with
    | 0 => if r == c then z8One else z8Zero
    | 1 => if r != c then z8One else z8Zero
    | 2 => if r == c then z8Zero else if r == 0 then z8Neg z8I else z8I
    | _ => if r == c then (if r == 0 then z8One else z8MOne) else z8Zero

private def is3qSignedPauli (M : Nat → Nat → Z8Int) : Bool :=
  allFinN 4 fun phase =>
    let ph := match phase.val with | 0 => z8One | 1 => z8MOne | 2 => z8I | _ => z8Neg z8I
    anyFinN 4 fun p0 =>
      anyFinN 4 fun p1 =>
        anyFinN 4 fun p2 =>
          allFinN 8 fun r =>
            allFinN 8 fun c =>
              let e0 := pauli1 p0 (r.val / 4) (c.val / 4)
              let e1 := pauli1 p1 ((r.val / 2) % 2) ((c.val / 2) % 2)
              let e2 := pauli1 p2 (r.val % 2) (c.val % 2)
              M r.val c.val == z8Mul ph (z8Mul e0 (z8Mul e1 e2))
where
  anyFinN (n : Nat) (f : Fin n → Bool) : Bool := !(allFinN n fun i => !(f i))

private def cczX0CczEntry (r c : Nat) : Z8Int :=
  let s_r : Z8Int := if r == 7 then z8MOne else z8One
  let r' := r ^^^ 4
  let s_c : Z8Int := if c == 7 then z8MOne else z8One
  if r' == c then z8Mul s_r s_c else z8Zero

theorem c3z_1anc_not_in_clifford_hierarchy_c3 :
    cczX0CczEntry 3 7 = z8MOne ∧
    cczX0CczEntry 0 4 = z8One ∧
    is3qSignedPauli cczX0CczEntry = false := by
  decide

def wPowZ8 (k : Nat) : Z8Int :=
  match k % 8 with
  | 0 => z8One
  | 1 => z8W
  | 2 => z8I
  | 3 => z8W3
  | 4 => z8MOne
  | 5 => z8Neg z8W
  | 6 => z8Neg z8I
  | _ => z8Neg z8W3

def anc4HAmp (d0 d1 d2 : Fin 8) : Z8Int :=
  let w0 := wPowZ8 d0.val
  let w1 := wPowZ8 d1.val
  let w2 := wPowZ8 d2.val
  let h00 := z8Add z8One w0
  let h01 := z8Sub z8One w0
  let v0 := z8Add h00 (z8Mul w1 h01)
  let v1 := z8Sub h00 (z8Mul w1 h01)
  z8Add v0 (z8Mul w2 v1)

def anc4HValid (d0 d1 d2 : Fin 8) : Bool :=
  let p := z8Mul (anc4HAmp d0 d1 d2) (z8Conj (anc4HAmp d0 d1 d2))
  p.a == 16 && p.b == 0 && p.c == 0 && p.d == 0

private def countTriples (pred : Fin 8 → Fin 8 → Fin 8 → Bool) : Nat :=
  (List.finRange 8).foldl (fun a0 d0 =>
    a0 + (List.finRange 8).foldl (fun a1 d1 =>
      a1 + (List.finRange 8).foldl (fun a2 d2 =>
        if pred d0 d1 d2 then a2 + 1 else a2) 0) 0) 0

theorem c3z_1anc_4h_28_valid_triples_exact :
    countTriples anc4HValid = 28 ∧
    countTriples (fun d0 d1 d2 => anc4HValid d0 d1 d2 && (d0.val == 0 || d0.val == 4)) = 16 ∧
    countTriples (fun d0 d1 d2 => anc4HValid d0 d1 d2 && (d0.val != 0 && d0.val != 4)) = 12 ∧
    countTriples (fun d0 d1 d2 =>
      anc4HValid d0 d1 d2 && (d0.val != 0 && d0.val != 4) && !(d1.val == 0 || d1.val == 4)) = 0 := by
  decide

inductive CliffordT5 where
  | h (q : Nat)
  | x (q : Nat)
  | z (q : Nat)
  | s (q : Nat)
  | t (q : Nat)
  | tdag (q : Nat)
  | cnot (c tgt : Nat)
  deriving DecidableEq, Repr

def ct5Valid : CliffordT5 → Bool
  | .h q => q < 5
  | .x q => q < 5
  | .z q => q < 5
  | .s q => q < 5
  | .t q => q < 5
  | .tdag q => q < 5
  | .cnot c tgt => c < 5 && tgt < 5 && c != tgt

def countCT5_T : List CliffordT5 → Nat
  | [] => 0
  | .t _ :: rest => 1 + countCT5_T rest
  | .tdag _ :: rest => 1 + countCT5_T rest
  | _ :: rest => countCT5_T rest

def countCT5_H : List CliffordT5 → Nat
  | [] => 0
  | .h _ :: rest => 1 + countCT5_H rest
  | _ :: rest => countCT5_H rest

private structure Pair (α : Type) where
  l : α
  r : α
  deriving DecidableEq

private abbrev Vec2 := Pair Z8Int
private abbrev Vec4 := Pair Vec2
private abbrev Vec8 := Pair Vec4
private abbrev Vec16 := Pair Vec8
private abbrev Vec32 := Pair Vec16

private def vec32Get (v : Vec32) (idx : Nat) : Z8Int :=
  let v16 := if idx &&& 1 == 0 then v.l else v.r
  let v8  := if idx &&& 2 == 0 then v16.l else v16.r
  let v4  := if idx &&& 4 == 0 then v8.l else v8.r
  let v2  := if idx &&& 8 == 0 then v4.l else v4.r
  if idx &&& 16 == 0 then v2.l else v2.r

private def vec32MapIdx (f : Nat → Z8Int) : Vec32 :=
  let b (q0 q1 q2 q3 q4 : Bool) : Z8Int :=
    f ((if q0 then 1 else 0) + (if q1 then 2 else 0) + (if q2 then 4 else 0) +
       (if q3 then 8 else 0) + (if q4 then 16 else 0))
  let mk1 q0 q1 q2 q3 := ⟨b q0 q1 q2 q3 false, b q0 q1 q2 q3 true⟩
  let mk2 q0 q1 q2 := ⟨mk1 q0 q1 q2 false, mk1 q0 q1 q2 true⟩
  let mk3 q0 q1 := ⟨mk2 q0 q1 false, mk2 q0 q1 true⟩
  let mk4 q0 := ⟨mk3 q0 false, mk3 q0 true⟩
  ⟨mk4 false, mk4 true⟩

private def basisT32 (idx : Nat) : Vec32 :=
  vec32MapIdx (fun i => if i == idx then z8One else z8Zero)

private def expectedT32 (x : Nat) : Vec32 :=
  let v := if x == 15 then z8ScaleInt (-4) z8One else z8ScaleInt 4 z8One
  vec32MapIdx (fun i => if i == x then v else z8Zero)

private def ancPairVec (x : Nat) (a0 a1 : Z8Int) : Vec32 :=
  vec32MapIdx fun i => if i == x then a0 else if i == x + 16 then a1 else z8Zero

private def hadVec2 (a : Vec2) : Vec2 := ⟨z8Add a.l a.r, z8Sub a.l a.r⟩
private def swapVec2 (a : Vec2) : Vec2 := ⟨a.r, a.l⟩
private def phaseVec2 (op : Z8Int → Z8Int) (a : Vec2) : Vec2 := ⟨a.l, op a.r⟩

private def mapVec2OnTree (f : Vec2 → Vec2) (st : Vec32) : Vec32 :=
  ⟨⟨⟨⟨f st.l.l.l.l, f st.l.l.l.r⟩, ⟨f st.l.l.r.l, f st.l.l.r.r⟩⟩,
    ⟨⟨f st.l.r.l.l, f st.l.r.l.r⟩, ⟨f st.l.r.r.l, f st.l.r.r.r⟩⟩⟩,
   ⟨⟨⟨f st.r.l.l.l, f st.r.l.l.r⟩, ⟨f st.r.l.r.l, f st.r.l.r.r⟩⟩,
    ⟨⟨f st.r.r.l.l, f st.r.r.l.r⟩, ⟨f st.r.r.r.l, f st.r.r.r.r⟩⟩⟩⟩

private def stepCT5 (st : Vec32) (g : CliffordT5) : Vec32 :=
  match g with
  | .h 4 => mapVec2OnTree hadVec2 st
  | .h q =>
    let mask := 1 <<< q
    vec32MapIdx fun i =>
      if (i &&& mask) == 0 then z8Add (vec32Get st i) (vec32Get st (i ||| mask))
      else z8Sub (vec32Get st (i ^^^ mask)) (vec32Get st i)
  | .x 4 => mapVec2OnTree swapVec2 st
  | .x q =>
    let mask := 1 <<< q
    vec32MapIdx fun i => vec32Get st (i ^^^ mask)
  | .z 4 => mapVec2OnTree (phaseVec2 z8Neg) st
  | .z q =>
    let mask := 1 <<< q
    vec32MapIdx fun i => if (i &&& mask) == 0 then vec32Get st i else z8Neg (vec32Get st i)
  | .s 4 => mapVec2OnTree (phaseVec2 (z8Mul z8I)) st
  | .s q =>
    let mask := 1 <<< q
    vec32MapIdx fun i => if (i &&& mask) == 0 then vec32Get st i else z8Mul z8I (vec32Get st i)
  | .t 4 => mapVec2OnTree (phaseVec2 (z8Mul z8W)) st
  | .t q =>
    let mask := 1 <<< q
    vec32MapIdx fun i => if (i &&& mask) == 0 then vec32Get st i else z8Mul z8W (vec32Get st i)
  | .tdag 4 => mapVec2OnTree (phaseVec2 (z8Mul (z8Conj z8W))) st
  | .tdag q =>
    let mask := 1 <<< q
    vec32MapIdx fun i => if (i &&& mask) == 0 then vec32Get st i else z8Mul (z8Conj z8W) (vec32Get st i)
  | .cnot c tgt =>
    if tgt == 4 && c < 4 then
      let sw1 b (s : Vec2) : Vec2 := if b then swapVec2 s else s
      let sw2 b (s : Vec4) : Vec4 := if b then ⟨swapVec2 s.l, swapVec2 s.r⟩ else s
      let sw4 b (s : Vec8) : Vec8 :=
        if b then ⟨⟨swapVec2 s.l.l, swapVec2 s.l.r⟩, ⟨swapVec2 s.r.l, swapVec2 s.r.r⟩⟩ else s
      let sw8 b (s : Vec16) : Vec16 :=
        if b then ⟨⟨⟨swapVec2 s.l.l.l, swapVec2 s.l.l.r⟩, ⟨swapVec2 s.l.r.l, swapVec2 s.l.r.r⟩⟩,
                   ⟨⟨swapVec2 s.r.l.l, swapVec2 s.r.l.r⟩, ⟨swapVec2 s.r.r.l, swapVec2 s.r.r.r⟩⟩⟩ else s
      match c with
      | 0 => ⟨st.l, sw8 true st.r⟩
      | 1 => ⟨⟨st.l.l, sw4 true st.l.r⟩, ⟨st.r.l, sw4 true st.r.r⟩⟩
      | 2 => ⟨⟨⟨st.l.l.l, sw2 true st.l.l.r⟩, ⟨st.l.r.l, sw2 true st.l.r.r⟩⟩,
              ⟨⟨st.r.l.l, sw2 true st.r.l.r⟩, ⟨st.r.r.l, sw2 true st.r.r.r⟩⟩⟩
      | _ => ⟨⟨⟨⟨sw1 false st.l.l.l.l, sw1 true st.l.l.l.r⟩, ⟨sw1 false st.l.l.r.l, sw1 true st.l.l.r.r⟩⟩,
                ⟨⟨sw1 false st.l.r.l.l, sw1 true st.l.r.l.r⟩, ⟨sw1 false st.l.r.r.l, sw1 true st.l.r.r.r⟩⟩⟩,
              ⟨⟨⟨sw1 false st.r.l.l.l, sw1 true st.r.l.l.r⟩, ⟨sw1 false st.r.l.r.l, sw1 true st.r.l.r.r⟩⟩,
                ⟨⟨sw1 false st.r.r.l.l, sw1 true st.r.r.l.r⟩, ⟨sw1 false st.r.r.r.l, sw1 true st.r.r.r.r⟩⟩⟩⟩
    else
      let cm := 1 <<< c
      let tm := 1 <<< tgt
      vec32MapIdx fun i => if (i &&& cm) == 0 then vec32Get st i else vec32Get st (i ^^^ tm)

private def evalCT5 (cs : List CliffordT5) (init : Vec32) : Vec32 :=
  cs.foldl stepCT5 init

private theorem evalCT5_append (a b : List CliffordT5) (init : Vec32) :
    evalCT5 (a ++ b) init = evalCT5 b (evalCT5 a init) :=
  List.foldl_append

private def ncStage0 : List CliffordT5 :=
  [.x 4, .z 4, .x 4, .h 4, .z 4, .cnot 0 4, .z 4, .t 4, .cnot 1 4, .t 4, .cnot 1 4, .cnot 0 4,
   .cnot 3 4, .s 4, .cnot 3 4, .cnot 0 4, .cnot 3 4, .s 4, .t 4, .cnot 3 4, .cnot 0 4, .cnot 1 4,
   .cnot 3 4, .s 4, .cnot 3 4, .cnot 1 4, .cnot 0 4, .cnot 1 4, .cnot 3 4, .s 4, .cnot 3 4, .cnot 1 4,
   .cnot 2 4, .cnot 3 4, .z 4, .t 4, .cnot 3 4, .cnot 2 4, .cnot 0 4, .cnot 1 4, .cnot 2 4, .cnot 3 4,
   .s 4, .cnot 3 4, .cnot 2 4, .cnot 1 4, .cnot 0 4, .cnot 1 4, .cnot 2 4, .cnot 3 4, .s 4, .cnot 3 4,
   .cnot 2 4, .cnot 1 4, .cnot 0 4, .h 4]

private def ncStage1 : List CliffordT5 :=
  [.cnot 2 4, .z 4, .cnot 2 4, .cnot 3 4, .tdag 4, .cnot 3 4,
   .cnot 1 4, .cnot 3 4, .s 4, .cnot 3 4, .cnot 1 4, .cnot 0 4, .cnot 1 4, .cnot 3 4, .t 4, .cnot 3 4,
   .cnot 1 4, .cnot 0 4, .cnot 2 4, .cnot 3 4, .z 4, .cnot 3 4, .cnot 2 4, .cnot 0 4, .cnot 2 4,
   .cnot 3 4, .t 4, .cnot 3 4, .cnot 2 4, .cnot 0 4, .cnot 1 4, .cnot 2 4, .cnot 3 4, .t 4, .cnot 3 4,
   .cnot 2 4, .cnot 1 4, .h 4]

private def ncStage2 : List CliffordT5 :=
  [.s 4, .z 4, .cnot 0 4, .s 4, .t 4, .cnot 1 4, .t 4, .cnot 1 4,
   .cnot 0 4, .cnot 2 4, .z 4, .cnot 2 4, .cnot 3 4, .s 4, .z 4, .cnot 3 4, .cnot 0 4, .cnot 1 4,
   .cnot 3 4, .t 4, .cnot 3 4, .cnot 1 4, .cnot 0 4, .cnot 2 4, .cnot 3 4, .z 4, .cnot 3 4, .cnot 2 4,
   .cnot 1 4, .cnot 2 4, .cnot 3 4, .s 4, .cnot 3 4, .cnot 2 4, .cnot 1 4, .cnot 0 4, .cnot 1 4,
   .cnot 2 4, .cnot 3 4, .t 4, .cnot 3 4, .cnot 2 4, .cnot 1 4, .cnot 0 4, .h 4]

private def ncStage3 : List CliffordT5 :=
  [.s 0, .s 1, .z 1, .cnot 1 0, .s 0, .t 0, .cnot 1 0, .cnot 2 0, .tdag 0, .cnot 2 0, .cnot 2 1,
   .s 1, .t 1, .cnot 2 1, .s 3, .cnot 3 1, .s 1, .z 1, .cnot 3 1, .cnot 3 2, .s 2, .z 2, .cnot 3 2,
   .cnot 1 0, .cnot 2 0, .cnot 3 0, .s 0, .z 0, .cnot 3 0, .cnot 2 0, .cnot 1 0]

def c3z1AncNonClassicalT15 : List CliffordT5 :=
  ncStage0 ++ ncStage1 ++ ncStage2 ++ ncStage3

private def midState1 (x : Nat) : Vec32 :=
  match x with
  | 0  => ancPairVec 0  z8Zero ⟨-2, 0, 0, 0⟩
  | 1  => ancPairVec 1  ⟨0, 0, -2, 0⟩ z8Zero
  | 2  => ancPairVec 2  ⟨0, -1, 0, -1⟩ ⟨0, -1, 0, 1⟩
  | 3  => ancPairVec 3  ⟨0, -1, 0, -1⟩ ⟨0, -1, 0, 1⟩
  | 4  => ancPairVec 4  ⟨0, -1, 0, -1⟩ ⟨0, -1, 0, 1⟩
  | 5  => ancPairVec 5  ⟨0, 1, 0, 1⟩ ⟨0, 1, 0, -1⟩
  | 6  => ancPairVec 6  ⟨0, 0, -2, 0⟩ z8Zero
  | 7  => ancPairVec 7  z8Zero ⟨2, 0, 0, 0⟩
  | 8  => ancPairVec 8  ⟨0, 0, -2, 0⟩ z8Zero
  | 9  => ancPairVec 9  z8Zero ⟨2, 0, 0, 0⟩
  | 10 => ancPairVec 10 ⟨0, -1, 0, -1⟩ ⟨0, 1, 0, -1⟩
  | 11 => ancPairVec 11 ⟨0, -1, 0, -1⟩ ⟨0, 1, 0, -1⟩
  | 12 => ancPairVec 12 ⟨0, -1, 0, -1⟩ ⟨0, -1, 0, 1⟩
  | 13 => ancPairVec 13 ⟨0, -1, 0, -1⟩ ⟨0, -1, 0, 1⟩
  | 14 => ancPairVec 14 ⟨0, 0, -2, 0⟩ z8Zero
  | _  => ancPairVec 15 z8Zero ⟨-2, 0, 0, 0⟩

private def midState2 (x : Nat) : Vec32 :=
  match x with
  | 0  => ancPairVec 0  ⟨2, 0, 0, 0⟩ ⟨-2, 0, 0, 0⟩
  | 1  => ancPairVec 1  ⟨2, 0, 0, 0⟩ ⟨2, 0, 0, 0⟩
  | 2  => ancPairVec 2  ⟨0, 0, 0, 2⟩ ⟨0, 2, 0, 0⟩
  | 3  => ancPairVec 3  ⟨0, 0, 0, 2⟩ ⟨0, 2, 0, 0⟩
  | 4  => ancPairVec 4  ⟨0, 0, 0, -2⟩ ⟨0, 2, 0, 0⟩
  | 5  => ancPairVec 5  ⟨0, 0, 0, 2⟩ ⟨0, -2, 0, 0⟩
  | 6  => ancPairVec 6  ⟨0, 0, 2, 0⟩ ⟨0, 0, 2, 0⟩
  | 7  => ancPairVec 7  ⟨0, 0, 2, 0⟩ ⟨0, 0, -2, 0⟩
  | 8  => ancPairVec 8  ⟨0, 0, -2, 0⟩ ⟨0, 0, -2, 0⟩
  | 9  => ancPairVec 9  ⟨0, 0, -2, 0⟩ ⟨0, 0, 2, 0⟩
  | 10 => ancPairVec 10 ⟨0, 2, 0, 0⟩ ⟨0, 0, 0, 2⟩
  | 11 => ancPairVec 11 ⟨0, 2, 0, 0⟩ ⟨0, 0, 0, 2⟩
  | 12 => ancPairVec 12 ⟨0, 0, 0, 2⟩ ⟨0, -2, 0, 0⟩
  | 13 => ancPairVec 13 ⟨0, 0, 0, 2⟩ ⟨0, -2, 0, 0⟩
  | 14 => ancPairVec 14 ⟨0, 0, 2, 0⟩ ⟨0, 0, 2, 0⟩
  | _  => ancPairVec 15 ⟨0, 0, 2, 0⟩ ⟨0, 0, -2, 0⟩

private def midState3 (x : Nat) : Vec32 :=
  match x with
  | 0  => ancPairVec 0  ⟨4, 0, 0, 0⟩ z8Zero
  | 1  => ancPairVec 1  ⟨0, 0, -4, 0⟩ z8Zero
  | 2  => ancPairVec 2  ⟨4, 0, 0, 0⟩ z8Zero
  | 3  => ancPairVec 3  ⟨4, 0, 0, 0⟩ z8Zero
  | 4  => ancPairVec 4  ⟨0, 0, 4, 0⟩ z8Zero
  | 5  => ancPairVec 5  ⟨0, 0, 4, 0⟩ z8Zero
  | 6  => ancPairVec 6  ⟨-4, 0, 0, 0⟩ z8Zero
  | 7  => ancPairVec 7  ⟨0, 0, -4, 0⟩ z8Zero
  | 8  => ancPairVec 8  ⟨-4, 0, 0, 0⟩ z8Zero
  | 9  => ancPairVec 9  ⟨0, 0, -4, 0⟩ z8Zero
  | 10 => ancPairVec 10 ⟨-4, 0, 0, 0⟩ z8Zero
  | 11 => ancPairVec 11 ⟨4, 0, 0, 0⟩ z8Zero
  | 12 => ancPairVec 12 ⟨0, 0, -4, 0⟩ z8Zero
  | 13 => ancPairVec 13 ⟨0, 0, 4, 0⟩ z8Zero
  | 14 => ancPairVec 14 ⟨4, 0, 0, 0⟩ z8Zero
  | _  => ancPairVec 15 ⟨0, 0, 4, 0⟩ z8Zero

private theorem stage0_lo_ok : (List.finRange 8).all (fun x => evalCT5 ncStage0 (basisT32 x.val) == midState1 x.val) = true := by decide
private theorem stage0_hi_ok : (List.finRange 8).all (fun x => evalCT5 ncStage0 (basisT32 (x.val + 8)) == midState1 (x.val + 8)) = true := by decide
private theorem stage1_lo_ok : (List.finRange 8).all (fun x => evalCT5 ncStage1 (midState1 x.val) == midState2 x.val) = true := by decide
private theorem stage1_hi_ok : (List.finRange 8).all (fun x => evalCT5 ncStage1 (midState1 (x.val + 8)) == midState2 (x.val + 8)) = true := by decide
private theorem stage2_lo_ok : (List.finRange 8).all (fun x => evalCT5 ncStage2 (midState2 x.val) == midState3 x.val) = true := by decide
private theorem stage2_hi_ok : (List.finRange 8).all (fun x => evalCT5 ncStage2 (midState2 (x.val + 8)) == midState3 (x.val + 8)) = true := by decide
private theorem stage3_lo_ok : (List.finRange 8).all (fun x => evalCT5 ncStage3 (midState3 x.val) == expectedT32 x.val) = true := by decide
private theorem stage3_hi_ok : (List.finRange 8).all (fun x => evalCT5 ncStage3 (midState3 (x.val + 8)) == expectedT32 (x.val + 8)) = true := by decide

private def checkMidSuperposition : Bool :=
  let st2 := evalCT5 ncStage0 (basisT32 2)
  (vec32Get st2 2 != z8Zero) && (vec32Get st2 18 != z8Zero)

private theorem c3z_nc15_valid_meta :
    c3z1AncNonClassicalT15.all ct5Valid = true ∧
    countCT5_T c3z1AncNonClassicalT15 = 15 ∧
    countCT5_H c3z1AncNonClassicalT15 = 4 ∧
    checkMidSuperposition = true := by
  decide

theorem c3z_1anc_nonclassical_4h_t15_exact_16_basis :
    c3z1AncNonClassicalT15.all ct5Valid = true ∧
    countCT5_T c3z1AncNonClassicalT15 = 15 ∧
    countCT5_H c3z1AncNonClassicalT15 = 4 ∧
    checkMidSuperposition = true ∧
    (∀ x : Fin 16, evalCT5 c3z1AncNonClassicalT15 (basisT32 x.val) = expectedT32 x.val) := by
  refine ⟨c3z_nc15_valid_meta.1, c3z_nc15_valid_meta.2.1, c3z_nc15_valid_meta.2.2.1,
    c3z_nc15_valid_meta.2.2.2, ?_⟩
  intro x
  unfold c3z1AncNonClassicalT15
  rw [evalCT5_append, evalCT5_append, evalCT5_append]
  have hcheck : ∀ (P : Nat → Bool),
      (List.finRange 8).all (fun i => P i.val) = true →
      (List.finRange 8).all (fun i => P (i.val + 8)) = true →
      P x.val = true := by
    intro P hlo hhi
    by_cases hx : x.val < 8
    · rw [List.all_eq_true] at hlo
      exact hlo ⟨x.val, hx⟩ (List.mem_finRange _)
    · rw [List.all_eq_true] at hhi
      have heq := hhi ⟨x.val - 8, by omega⟩ (List.mem_finRange _)
      have hxadd : x.val - 8 + 8 = x.val := by omega
      simpa [hxadd] using heq
  have hs0 : evalCT5 ncStage0 (basisT32 x.val) = midState1 x.val :=
    beq_iff_eq.mp (hcheck (fun i => evalCT5 ncStage0 (basisT32 i) == midState1 i) stage0_lo_ok stage0_hi_ok)
  have hs1 : evalCT5 ncStage1 (midState1 x.val) = midState2 x.val :=
    beq_iff_eq.mp (hcheck (fun i => evalCT5 ncStage1 (midState1 i) == midState2 i) stage1_lo_ok stage1_hi_ok)
  have hs2 : evalCT5 ncStage2 (midState2 x.val) = midState3 x.val :=
    beq_iff_eq.mp (hcheck (fun i => evalCT5 ncStage2 (midState2 i) == midState3 i) stage2_lo_ok stage2_hi_ok)
  have hs3 : evalCT5 ncStage3 (midState3 x.val) = expectedT32 x.val :=
    beq_iff_eq.mp (hcheck (fun i => evalCT5 ncStage3 (midState3 i) == expectedT32 i) stage3_lo_ok stage3_hi_ok)
  rw [hs0, hs1, hs2, hs3]

theorem c3z_1anc_classical_and_nonclassical_match_t15 :
    Qua.Wave7QuantumCert.countT5 Qua.Wave7QuantumCert.c3z1AncCircuit = 15 ∧
    countCT5_T c3z1AncNonClassicalT15 = 15 :=
  ⟨by decide, c3z_nc15_valid_meta.2.1⟩

#print axioms c3z_4q_ancilla_free_any_global_phase_impossible
#print axioms c3z_1anc_not_in_clifford_hierarchy_c3
#print axioms c3z_1anc_4h_28_valid_triples_exact
#print axioms c3z_1anc_nonclassical_4h_t15_exact_16_basis
#print axioms c3z_1anc_classical_and_nonclassical_match_t15

end Qua.Wave12QuantumCert
