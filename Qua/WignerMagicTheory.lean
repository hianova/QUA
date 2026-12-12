/-!
  QUA Pure-Init Lean 4.36.0 Certificate — Discrete Wigner Function, Magic States & Contextuality
  (`zero Mathlib`, `zero sorry`, `zero axiom`, `zero native_decide`, `zero set_option`)
  ==============================================================================================
  1. Exact Eisenstein integer ring `Z[ω]` (`ω² + ω + 1 = 0`) and Gross discrete Wigner
     phase-point operators `A_{q,p}` on `Z_3 × Z_3` (`Theorem W1`: Hermitian, trace `1`,
     orthonormal `Tr(A_u A_v) = 3 δ_{u,v}`, complete `∑_{q,p} A_{q,p} = 3 I_3`).
  2. Exhaustive verification (`Theorem W2`) that all `12` pure qutrit stabilizer states
     (the `4` mutually unbiased bases: eigenstates of `Z, X, XZ, XZ²`) have imaginary part `0`,
     non-negative Wigner quasi-probabilities `W(q,p) ≥ 0`, and unit sum `∑ W(q,p) = 1`.
  3. Universal convexity preservation (`Theorem W3`): any non-negative rational mixture of
     Wigner-nonnegative states (and in particular any convex combination of the `12` stabilizer
     states) remains Wigner-nonnegative.
  4. Strict Wigner negativity of the Strange state `|S⟩ ~ (0, 1, -1)` (`W_S(0,0) = -1/3 < 0`)
     and Norrell state `|N⟩ ~ (-1, 2, -1)` (`W_N(0,0) = -1/6 < 0`), proving both lie strictly
     outside the stabilizer / classical non-negative Wigner polytope (`Theorem W4`).
  5. Exact integer `4 × 4` Peres–Mermin Magic Square state-independent contextuality
     (`Theorem W5`: quantum row products `+I, +I, +I` and column products `+I, +I, -I` vs
     impossibility of any classical `{-1, +1}` value assignment).
  6. Strange-state Weyl–Heisenberg orbit forming the `9`-element Hesse SIC-POVM over `Z[ω]`
     (`Theorem W6`: exact Welch-bound saturation `|⟨v_i, v_j⟩|² = 1` with `‖v_i‖² = 2`,
     resolution of the identity `∑ |v_k⟩⟨v_k| = 6 I_3`, strict Complex-vs-Real Gerzon separation
     `9 > 6`, and strict Wigner negativity `-1/3` for all `9` states).
-/

namespace Qua.WignerMagicTheory

/-! ## Bounded Quantifiers over `Fin 3` and `Fin 12` -/

def allFin3 (p : Fin 3 → Bool) : Bool :=
  p 0 && p 1 && p 2

theorem allFin3_sound (p : Fin 3 → Bool) (h : allFin3 p = true) : ∀ i : Fin 3, p i = true := by
  intro ⟨i, hi⟩
  unfold allFin3 at h
  simp only [Bool.and_eq_true] at h
  match i with
  | 0 => exact h.1.1
  | 1 => exact h.1.2
  | 2 => exact h.2
  | n + 3 => omega

def allFin12 (p : Fin 12 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 &&
  p 6 && p 7 && p 8 && p 9 && p 10 && p 11

theorem allFin12_sound (p : Fin 12 → Bool) (h : allFin12 p = true) : ∀ i : Fin 12, p i = true := by
  intro ⟨i, hi⟩
  unfold allFin12 at h
  simp only [Bool.and_eq_true] at h
  match i with
  | 0 => exact h.1.1.1.1.1.1.1.1.1.1.1
  | 1 => exact h.1.1.1.1.1.1.1.1.1.1.2
  | 2 => exact h.1.1.1.1.1.1.1.1.1.2
  | 3 => exact h.1.1.1.1.1.1.1.1.2
  | 4 => exact h.1.1.1.1.1.1.1.2
  | 5 => exact h.1.1.1.1.1.1.2
  | 6 => exact h.1.1.1.1.1.2
  | 7 => exact h.1.1.1.1.2
  | 8 => exact h.1.1.1.2
  | 9 => exact h.1.1.2
  | 10 => exact h.1.2
  | 11 => exact h.2
  | n + 12 => omega

/-! ## Section 1: Exact Eisenstein Integers `Z[ω]` (`ω² + ω + 1 = 0`) and Rationals `QRat` / `ERat` -/

/-- Exact element `a + b * ω` of `Z[ω]`, where `ω² + ω + 1 = 0`. -/
structure EInt where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace EInt

def zero : EInt := ⟨0, 0⟩
def one : EInt := ⟨1, 0⟩
def omega : EInt := ⟨0, 1⟩
def omega2 : EInt := ⟨-1, -1⟩

def ofInt (k : Int) : EInt := ⟨k, 0⟩

def omegaPow (k : Nat) : EInt :=
  match k % 3 with
  | 0 => one
  | 1 => omega
  | _ => omega2

def add (x y : EInt) : EInt := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : EInt) : EInt := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : EInt) : EInt := ⟨-x.a, -x.b⟩
def scale (k : Int) (x : EInt) : EInt := ⟨k * x.a, k * x.b⟩

/-- `(a1 + b1 ω)(a2 + b2 ω) = (a1 a2 - b1 b2) + (a1 b2 + b1 a2 - b1 b2) ω` using `ω² = -1 - ω`. -/
def mul (x y : EInt) : EInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Complex conjugation in `Z[ω]`: `conj(a + b ω) = (a - b) - b ω`. -/
def conj (x : EInt) : EInt := ⟨x.a - x.b, -x.b⟩

/-- Norm squared `|x|² = x * conj(x) = a² - a b + b²`. -/
def normSq (x : EInt) : Int := x.a * x.a - x.a * x.b + x.b * x.b

/-- `a + b ω` has imaginary part `0` iff `b = 0`. -/
def isReal (x : EInt) : Bool := x.b == 0

/-- `a + b ω` is real and non-negative iff `b = 0` and `a ≥ 0`. -/
def isNonneg (x : EInt) : Bool := (x.b == 0) && decide (0 ≤ x.a)

/-- `a + b ω` is real and strictly negative iff `b = 0` and `a < 0`. -/
def isNeg (x : EInt) : Bool := (x.b == 0) && decide (x.a < 0)

theorem omega_minimal_poly : add (add (mul omega omega) omega) one = zero := by
  decide

theorem add_comm (x y : EInt) : add x y = add y x := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  simp only [add]; grind

theorem add_assoc (x y z : EInt) : add (add x y) z = add x (add y z) := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩; rcases z with ⟨a3, b3⟩
  simp only [add]; grind

theorem zero_add (x : EInt) : add zero x = x := by
  rcases x with ⟨a, b⟩
  simp only [add, zero]; grind

theorem add_zero (x : EInt) : add x zero = x := by
  rw [add_comm, zero_add]

theorem mul_comm (x y : EInt) : mul x y = mul y x := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  simp only [mul]; grind

theorem mul_assoc (x y z : EInt) : mul (mul x y) z = mul x (mul y z) := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩; rcases z with ⟨a3, b3⟩
  simp only [mul]; grind

theorem mul_add (x y z : EInt) : mul x (add y z) = add (mul x y) (mul x z) := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩; rcases z with ⟨a3, b3⟩
  simp only [mul, add]; grind

theorem add_mul (x y z : EInt) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem scale_add (k : Int) (x y : EInt) : scale k (add x y) = add (scale k x) (scale k y) := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  simp only [scale, add]; grind

theorem scale_scale (k1 k2 : Int) (x : EInt) : scale k1 (scale k2 x) = scale (k1 * k2) x := by
  rcases x with ⟨a, b⟩
  simp only [scale]; grind

theorem scale_mul_left (k : Int) (x y : EInt) : mul (scale k x) y = scale k (mul x y) := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  simp only [scale, mul]; grind

theorem scale_mul_right (k : Int) (x y : EInt) : mul x (scale k y) = scale k (mul x y) := by
  rw [mul_comm, scale_mul_left, mul_comm]

theorem scale_ofInt (k1 k2 : Int) : scale k1 (ofInt k2) = ofInt (k1 * k2) := by
  simp only [scale, ofInt, Int.mul_zero]

theorem isReal_add (x y : EInt) (hx : x.isReal = true) (hy : y.isReal = true) :
    (add x y).isReal = true := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  simp only [isReal, beq_iff_eq] at hx hy ⊢
  simp only [add]; omega

theorem isNonneg_add (x y : EInt) (hx : x.isNonneg = true) (hy : y.isNonneg = true) :
    (add x y).isNonneg = true := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  simp only [isNonneg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx hy ⊢
  simp only [add]
  exact ⟨by omega, by omega⟩

theorem isReal_scale (k : Int) (x : EInt) (hx : x.isReal = true) :
    (scale k x).isReal = true := by
  rcases x with ⟨a, b⟩
  simp only [isReal, beq_iff_eq] at hx ⊢
  simp only [scale, hx, Int.mul_zero]

theorem isNonneg_scale (k : Int) (hk : 0 ≤ k) (x : EInt) (hx : x.isNonneg = true) :
    (scale k x).isNonneg = true := by
  rcases x with ⟨a, b⟩
  simp only [isNonneg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx ⊢
  simp only [scale, hx.1, Int.mul_zero, true_and]
  exact Int.mul_nonneg hk hx.2

end EInt

/-- Exact positive-denominator rational number `num / den`. -/
structure QRat where
  num : Int
  den : Int
  den_pos : 0 < den

namespace QRat

def zero : QRat := ⟨0, 1, by omega⟩
def one : QRat := ⟨1, 1, by omega⟩

def add (x y : QRat) : QRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def equiv (x y : QRat) : Prop :=
  x.num * y.den = y.num * x.den

def sumList : List QRat → QRat
  | [] => zero
  | x :: xs => add x (sumList xs)

end QRat

/-- Exact positive-denominator element `(a + b ω) / den` of `Q(ω)`. -/
structure ERat where
  num : EInt
  den : Int
  den_pos : 0 < den

namespace ERat

def zero : ERat := ⟨EInt.zero, 1, by omega⟩
def one : ERat := ⟨EInt.one, 1, by omega⟩

def add (x y : ERat) : ERat :=
  ⟨EInt.add (EInt.scale y.den x.num) (EInt.scale x.den y.num),
   x.den * y.den,
   Int.mul_pos x.den_pos y.den_pos⟩

def mulQRat (c : QRat) (x : ERat) : ERat :=
  ⟨EInt.scale c.num x.num, c.den * x.den, Int.mul_pos c.den_pos x.den_pos⟩

def equiv (x y : ERat) : Prop :=
  EInt.scale y.den x.num = EInt.scale x.den y.num

def isReal (x : ERat) : Bool := x.num.isReal
def isNonneg (x : ERat) : Bool := x.num.isNonneg
def isNeg (x : ERat) : Bool := x.num.isNeg

def exactReal (x : ERat) (n d : Int) : Prop :=
  x.num.b = 0 ∧ x.num.a * d = n * x.den

theorem equiv_refl (x : ERat) : equiv x x := rfl

theorem equiv_symm {x y : ERat} (h : equiv x y) : equiv y x := h.symm

theorem equiv_trans {x y z : ERat} (hxy : equiv x y) (hyz : equiv y z) : equiv x z := by
  rcases x with ⟨⟨xa, xb⟩, xd, hxd⟩
  rcases y with ⟨⟨ya, yb⟩, yd, hyd⟩
  rcases z with ⟨⟨za, zb⟩, zd, hzd⟩
  simp only [equiv, EInt.scale] at hxy hyz ⊢
  have hxa : yd * xa = xd * ya := congrArg EInt.a hxy
  have hxb : yd * xb = xd * yb := congrArg EInt.b hxy
  have hya : zd * ya = yd * za := congrArg EInt.a hyz
  have hyb : zd * yb = yd * zb := congrArg EInt.b hyz
  have ha0 : yd * (zd * xa) = yd * (xd * za) := by
    calc yd * (zd * xa) = zd * (yd * xa) := by grind
      _ = zd * (xd * ya) := by rw [hxa]
      _ = xd * (zd * ya) := by grind
      _ = xd * (yd * za) := by rw [hya]
      _ = yd * (xd * za) := by grind
  have hb0 : yd * (zd * xb) = yd * (xd * zb) := by
    calc yd * (zd * xb) = zd * (yd * xb) := by grind
      _ = zd * (xd * yb) := by rw [hxb]
      _ = xd * (zd * yb) := by grind
      _ = xd * (yd * zb) := by rw [hyb]
      _ = yd * (xd * zb) := by grind
  have ha : zd * xa = xd * za := Int.eq_of_mul_eq_mul_left (by omega) ha0
  have hb : zd * xb = xd * zb := Int.eq_of_mul_eq_mul_left (by omega) hb0
  simp only [ha, hb]

theorem isNonneg_of_equiv {x y : ERat} (heq : equiv x y) (hx : x.isNonneg = true) :
    y.isNonneg = true := by
  rcases x with ⟨⟨xa, xb⟩, xd, hxd⟩
  rcases y with ⟨⟨ya, yb⟩, yd, hyd⟩
  simp only [equiv, EInt.scale] at heq
  have ha : yd * xa = xd * ya := congrArg EInt.a heq
  have hb : yd * xb = xd * yb := congrArg EInt.b heq
  simp only [isNonneg, EInt.isNonneg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx ⊢
  have hxb : xb = 0 := hx.1
  have hxa : 0 ≤ xa := hx.2
  have hyb0 : xd * yb = 0 := by rw [← hb, hxb, Int.mul_zero]
  have hyb : yb = 0 := by
    rcases Int.mul_eq_zero.mp hyb0 with h0 | h0
    · omega
    · exact h0
  have hprod : 0 ≤ xd * ya := by
    rw [← ha]
    exact Int.mul_nonneg (by omega) hxa
  have hya : 0 ≤ ya := by
    by_cases hlt : ya < 0
    · have hneg : xd * ya < 0 := Int.mul_neg_of_pos_of_neg hxd hlt
      omega
    · omega
  exact ⟨hyb, hya⟩

theorem exactReal_not_isNonneg {x : ERat} {n d : Int} (hd : 0 < d) (hn : n < 0)
    (hex : exactReal x n d) : x.isNonneg = false := by
  rcases x with ⟨⟨xa, xb⟩, xd, hxd⟩
  simp only [exactReal] at hex
  simp only [isNonneg, EInt.isNonneg, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not, Int.not_le]
  right
  have hneg : xa * d < 0 := by
    rw [hex.2]
    exact Int.mul_neg_of_neg_of_pos hn hxd
  by_cases hlt : xa < 0
  · exact hlt
  · have hnonneg : 0 ≤ xa * d := Int.mul_nonneg (by omega) (by omega)
    omega

theorem exactReal_one_of_equiv_one {x : ERat} (h : equiv x one) : exactReal x 1 1 := by
  rcases x with ⟨⟨xa, xb⟩, xd, hxd⟩
  simp only [equiv, EInt.scale, one, EInt.one] at h
  have ha : 1 * xa = xd * 1 := congrArg EInt.a h
  have hb : 1 * xb = xd * 0 := congrArg EInt.b h
  simp only [exactReal]
  exact ⟨by omega, by omega⟩

end ERat

/-! ## Section 2: `3 × 3` Matrices over `Z[ω]` & Gross Qutrit Wigner Phase Space (`Theorem W1`) -/

structure Vec3 where
  v0 : EInt
  v1 : EInt
  v2 : EInt
  deriving DecidableEq, Repr

namespace Vec3

def get (v : Vec3) (i : Fin 3) : EInt :=
  match i.val with
  | 0 => v.v0
  | 1 => v.v1
  | _ => v.v2

def mkFn (f : Fin 3 → EInt) : Vec3 :=
  ⟨f 0, f 1, f 2⟩

def inner (u v : Vec3) : EInt :=
  EInt.add (EInt.add (EInt.mul (EInt.conj u.v0) v.v0) (EInt.mul (EInt.conj u.v1) v.v1))
           (EInt.mul (EInt.conj u.v2) v.v2)

def scale (c : EInt) (v : Vec3) : Vec3 :=
  ⟨EInt.mul c v.v0, EInt.mul c v.v1, EInt.mul c v.v2⟩

theorem ext {u v : Vec3} (h0 : u.v0 = v.v0) (h1 : u.v1 = v.v1) (h2 : u.v2 = v.v2) : u = v := by
  rcases u with ⟨_, _, _⟩; rcases v with ⟨_, _, _⟩
  dsimp only at h0 h1 h2
  subst h0; subst h1; subst h2
  rfl

theorem get_mkFn (f : Fin 3 → EInt) (i : Fin 3) : (mkFn f).get i = f i := by
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => omega

end Vec3

structure Mat3 where
  r0 : Vec3
  r1 : Vec3
  r2 : Vec3
  deriving DecidableEq, Repr

namespace Mat3

def row (m : Mat3) (i : Fin 3) : Vec3 :=
  match i.val with
  | 0 => m.r0
  | 1 => m.r1
  | _ => m.r2

def get (m : Mat3) (i j : Fin 3) : EInt :=
  (m.row i).get j

def mkFn (f : Fin 3 → Fin 3 → EInt) : Mat3 :=
  ⟨Vec3.mkFn (f 0), Vec3.mkFn (f 1), Vec3.mkFn (f 2)⟩

theorem ext {m1 m2 : Mat3} (h : ∀ i j : Fin 3, m1.get i j = m2.get i j) : m1 = m2 := by
  rcases m1 with ⟨r10, r11, r12⟩; rcases m2 with ⟨r20, r21, r22⟩
  have hr0 : r10 = r20 := Vec3.ext (h 0 0) (h 0 1) (h 0 2)
  have hr1 : r11 = r21 := Vec3.ext (h 1 0) (h 1 1) (h 1 2)
  have hr2 : r12 = r22 := Vec3.ext (h 2 0) (h 2 1) (h 2 2)
  simp only [hr0, hr1, hr2]

theorem get_mkFn (f : Fin 3 → Fin 3 → EInt) (i j : Fin 3) : (mkFn f).get i j = f i j := by
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => exact Vec3.get_mkFn (f 0) j
  | 1 => exact Vec3.get_mkFn (f 1) j
  | 2 => exact Vec3.get_mkFn (f 2) j
  | n + 3 => omega

def zero : Mat3 :=
  ⟨⟨EInt.zero, EInt.zero, EInt.zero⟩,
   ⟨EInt.zero, EInt.zero, EInt.zero⟩,
   ⟨EInt.zero, EInt.zero, EInt.zero⟩⟩

def identity : Mat3 :=
  ⟨⟨EInt.one, EInt.zero, EInt.zero⟩,
   ⟨EInt.zero, EInt.one, EInt.zero⟩,
   ⟨EInt.zero, EInt.zero, EInt.one⟩⟩

def add (m1 m2 : Mat3) : Mat3 :=
  mkFn fun i j => EInt.add (m1.get i j) (m2.get i j)

def scaleInt (k : Int) (m : Mat3) : Mat3 :=
  mkFn fun i j => EInt.scale k (m.get i j)

def scale (c : EInt) (m : Mat3) : Mat3 :=
  mkFn fun i j => EInt.mul c (m.get i j)

def mul (m1 m2 : Mat3) : Mat3 :=
  mkFn fun i j =>
    EInt.add (EInt.add (EInt.mul (m1.get i 0) (m2.get 0 j))
                       (EInt.mul (m1.get i 1) (m2.get 1 j)))
             (EInt.mul (m1.get i 2) (m2.get 2 j))

def mulVec (m : Mat3) (v : Vec3) : Vec3 :=
  Vec3.mkFn fun i =>
    EInt.add (EInt.add (EInt.mul (m.get i 0) v.v0) (EInt.mul (m.get i 1) v.v1))
             (EInt.mul (m.get i 2) v.v2)

def conjTranspose (m : Mat3) : Mat3 :=
  mkFn fun i j => EInt.conj (m.get j i)

def trace (m : Mat3) : EInt :=
  EInt.add (EInt.add (m.get 0 0) (m.get 1 1)) (m.get 2 2)

def outer (u v : Vec3) : Mat3 :=
  mkFn fun i j => EInt.mul (u.get i) (EInt.conj (v.get j))

theorem trace_add (m1 m2 : Mat3) : trace (add m1 m2) = EInt.add (trace m1) (trace m2) := by
  simp only [trace, add, get_mkFn]
  rcases m1.get 0 0 with ⟨a0, b0⟩; rcases m1.get 1 1 with ⟨a1, b1⟩; rcases m1.get 2 2 with ⟨a2, b2⟩
  rcases m2.get 0 0 with ⟨c0, d0⟩; rcases m2.get 1 1 with ⟨c1, d1⟩; rcases m2.get 2 2 with ⟨c2, d2⟩
  simp only [EInt.add]
  grind

theorem trace_scaleInt (k : Int) (m : Mat3) : trace (scaleInt k m) = EInt.scale k (trace m) := by
  simp only [trace, scaleInt, get_mkFn]
  rcases m.get 0 0 with ⟨a0, b0⟩; rcases m.get 1 1 with ⟨a1, b1⟩; rcases m.get 2 2 with ⟨a2, b2⟩
  simp only [EInt.scale, EInt.add]
  grind

theorem mul_zero_left (m : Mat3) : mul zero m = zero := by
  apply ext
  intro i j
  simp only [mul, get_mkFn]
  have hz0 : zero.get i 0 = EInt.zero := by rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => rfl | n + 3 => omega
  have hz1 : zero.get i 1 = EInt.zero := by rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => rfl | n + 3 => omega
  have hz2 : zero.get i 2 = EInt.zero := by rcases i with ⟨iv, hi⟩; match iv with | 0 | 1 | 2 => rfl | n + 3 => omega
  have hzj : zero.get i j = EInt.zero := by
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match iv, jv with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => rfl
    | _ + 3, _ | _, _ + 3 => omega
  rw [hz0, hz1, hz2, hzj]
  rcases m.get 0 j with ⟨a0, b0⟩; rcases m.get 1 j with ⟨a1, b1⟩; rcases m.get 2 j with ⟨a2, b2⟩
  simp only [EInt.zero, EInt.mul, EInt.add]
  grind

theorem mul_add_left (m1 m2 a : Mat3) : mul (add m1 m2) a = add (mul m1 a) (mul m2 a) := by
  apply ext
  intro i j
  simp only [mul, add, get_mkFn]
  rcases m1.get i 0 with ⟨x0r, x0i⟩; rcases m1.get i 1 with ⟨x1r, x1i⟩; rcases m1.get i 2 with ⟨x2r, x2i⟩
  rcases m2.get i 0 with ⟨y0r, y0i⟩; rcases m2.get i 1 with ⟨y1r, y1i⟩; rcases m2.get i 2 with ⟨y2r, y2i⟩
  rcases a.get 0 j with ⟨z0r, z0i⟩; rcases a.get 1 j with ⟨z1r, z1i⟩; rcases a.get 2 j with ⟨z2r, z2i⟩
  simp only [EInt.add, EInt.mul]
  grind

theorem mul_scaleInt_left (k : Int) (m a : Mat3) :
    mul (scaleInt k m) a = scaleInt k (mul m a) := by
  apply ext
  intro i j
  simp only [mul, scaleInt, get_mkFn]
  rcases m.get i 0 with ⟨x0r, x0i⟩; rcases m.get i 1 with ⟨x1r, x1i⟩; rcases m.get i 2 with ⟨x2r, x2i⟩
  rcases a.get 0 j with ⟨z0r, z0i⟩; rcases a.get 1 j with ⟨z1r, z1i⟩; rcases a.get 2 j with ⟨z2r, z2i⟩
  simp only [EInt.scale, EInt.add, EInt.mul]
  grind

theorem mul_add_right (m a b : Mat3) : mul m (add a b) = add (mul m a) (mul m b) := by
  apply ext
  intro i j
  simp only [mul, add, get_mkFn]
  rcases m.get i 0 with ⟨x0r, x0i⟩; rcases m.get i 1 with ⟨x1r, x1i⟩; rcases m.get i 2 with ⟨x2r, x2i⟩
  rcases a.get 0 j with ⟨y0r, y0i⟩; rcases a.get 1 j with ⟨y1r, y1i⟩; rcases a.get 2 j with ⟨y2r, y2i⟩
  rcases b.get 0 j with ⟨z0r, z0i⟩; rcases b.get 1 j with ⟨z1r, z1i⟩; rcases b.get 2 j with ⟨z2r, z2i⟩
  simp only [EInt.add, EInt.mul]
  grind

theorem mul_scaleInt_right (k : Int) (m a : Mat3) :
    mul m (scaleInt k a) = scaleInt k (mul m a) := by
  apply ext
  intro i j
  simp only [mul, scaleInt, get_mkFn]
  rcases m.get i 0 with ⟨x0r, x0i⟩; rcases m.get i 1 with ⟨x1r, x1i⟩; rcases m.get i 2 with ⟨x2r, x2i⟩
  rcases a.get 0 j with ⟨z0r, z0i⟩; rcases a.get 1 j with ⟨z1r, z1i⟩; rcases a.get 2 j with ⟨z2r, z2i⟩
  simp only [EInt.scale, EInt.add, EInt.mul]
  grind

theorem mul_identity_right (m : Mat3) : mul m identity = m := by
  apply ext
  intro i j
  simp only [mul, get_mkFn]
  have hid00 : identity.get 0 0 = EInt.one := rfl
  have hid10 : identity.get 1 0 = EInt.zero := rfl
  have hid20 : identity.get 2 0 = EInt.zero := rfl
  have hid01 : identity.get 0 1 = EInt.zero := rfl
  have hid11 : identity.get 1 1 = EInt.one := rfl
  have hid21 : identity.get 2 1 = EInt.zero := rfl
  have hid02 : identity.get 0 2 = EInt.zero := rfl
  have hid12 : identity.get 1 2 = EInt.zero := rfl
  have hid22 : identity.get 2 2 = EInt.one := rfl
  rcases j with ⟨jv, hjv⟩
  match jv with
  | 0 =>
    change EInt.add (EInt.add (EInt.mul (m.get i 0) (identity.get 0 0))
                              (EInt.mul (m.get i 1) (identity.get 1 0)))
                    (EInt.mul (m.get i 2) (identity.get 2 0)) = m.get i 0
    rw [hid00, hid10, hid20]
    rcases m.get i 0 with ⟨a, b⟩; rcases m.get i 1 with ⟨c, d⟩; rcases m.get i 2 with ⟨e, f⟩
    simp only [EInt.one, EInt.zero, EInt.mul, EInt.add]; grind
  | 1 =>
    change EInt.add (EInt.add (EInt.mul (m.get i 0) (identity.get 0 1))
                              (EInt.mul (m.get i 1) (identity.get 1 1)))
                    (EInt.mul (m.get i 2) (identity.get 2 1)) = m.get i 1
    rw [hid01, hid11, hid21]
    rcases m.get i 0 with ⟨a, b⟩; rcases m.get i 1 with ⟨c, d⟩; rcases m.get i 2 with ⟨e, f⟩
    simp only [EInt.one, EInt.zero, EInt.mul, EInt.add]; grind
  | 2 =>
    change EInt.add (EInt.add (EInt.mul (m.get i 0) (identity.get 0 2))
                              (EInt.mul (m.get i 1) (identity.get 1 2)))
                    (EInt.mul (m.get i 2) (identity.get 2 2)) = m.get i 2
    rw [hid02, hid12, hid22]
    rcases m.get i 0 with ⟨a, b⟩; rcases m.get i 1 with ⟨c, d⟩; rcases m.get i 2 with ⟨e, f⟩
    simp only [EInt.one, EInt.zero, EInt.mul, EInt.add]; grind
  | n + 3 => omega

end Mat3

/-- Qutrit shift operator `X_3`: `X_3 |j⟩ = |j + 1 mod 3⟩`. -/
def pauliX3 : Mat3 :=
  Mat3.mkFn fun i j => if i.val == (j.val + 1) % 3 then EInt.one else EInt.zero

/-- Qutrit clock operator `Z_3`: `Z_3 |j⟩ = ω^j |j⟩`. -/
def pauliZ3 : Mat3 :=
  Mat3.mkFn fun i j => if i.val == j.val then EInt.omegaPow j.val else EInt.zero

/-- Qutrit Clifford operator `X_3 Z_3`. -/
def pauliXZ3 : Mat3 := Mat3.mul pauliX3 pauliZ3

/-- Qutrit Clifford operator `X_3 Z_3²`. -/
def pauliXZ2_3 : Mat3 := Mat3.mul pauliX3 (Mat3.mul pauliZ3 pauliZ3)

/-- Weyl-Heisenberg displacement operator `D_{q,p} = ω^{2 q p} X_3^q Z_3^p`. -/
def weylD (q p : Fin 3) : Mat3 :=
  Mat3.mkFn fun i j =>
    if i.val == (j.val + q.val) % 3 then
      EInt.omegaPow (2 * q.val * p.val + p.val * j.val)
    else
      EInt.zero

/-- Sum of all 9 Weyl-Heisenberg displacement operators over `Z_3 × Z_3`. -/
def weylSum : Mat3 :=
  let rowSum (q : Fin 3) := Mat3.add (Mat3.add (weylD q 0) (weylD q 1)) (weylD q 2)
  Mat3.add (Mat3.add (rowSum 0) (rowSum 1)) (rowSum 2)

/-- Gross phase-point operator `A_{q,p}` on `Z_3 × Z_3`:
    `(A_{q,p})_{i,j} = ω^{p (i - j)} δ_{i + j ≡ 2 q (mod 3)}`. -/
def phasePoint (q p : Fin 3) : Mat3 :=
  Mat3.mkFn fun i j =>
    if (i.val + j.val) % 3 == (2 * q.val) % 3 then
      EInt.omegaPow (p.val * (i.val + 2 * j.val))
    else
      EInt.zero

/-- Sum of all 9 phase-point operators `∑_{q,p ∈ Z_3} A_{q,p}`. -/
def phasePointSum : Mat3 :=
  let rowSum (q : Fin 3) := Mat3.add (Mat3.add (phasePoint q 0) (phasePoint q 1)) (phasePoint q 2)
  Mat3.add (Mat3.add (rowSum 0) (rowSum 1)) (rowSum 2)

theorem weyl_zx_commutation :
    Mat3.mul pauliZ3 pauliX3 = Mat3.scale EInt.omega (Mat3.mul pauliX3 pauliZ3) := by
  decide

theorem weyl_adjoint :
    ∀ q p : Fin 3,
      Mat3.conjTranspose (weylD q p) =
        weylD ⟨(3 - q.val) % 3, Nat.mod_lt _ (by omega)⟩
              ⟨(3 - p.val) % 3, Nat.mod_lt _ (by omega)⟩ := by
  have h : allFin3 (fun q => allFin3 (fun p =>
      Mat3.conjTranspose (weylD q p) ==
        weylD ⟨(3 - q.val) % 3, Nat.mod_lt _ (by omega)⟩
              ⟨(3 - p.val) % 3, Nat.mod_lt _ (by omega)⟩)) = true := by
    decide
  intro q p
  exact eq_of_beq (allFin3_sound _ (allFin3_sound _ h q) p)

theorem phasePoint00_eq_weyl_sum :
    Mat3.scaleInt 3 (phasePoint 0 0) = weylSum := by
  decide

theorem phasePoint_eq_weyl_conjugate :
    ∀ q p : Fin 3,
      phasePoint q p = Mat3.mul (Mat3.mul (weylD q p) (phasePoint 0 0)) (Mat3.conjTranspose (weylD q p)) := by
  have h : allFin3 (fun q => allFin3 (fun p =>
      phasePoint q p == Mat3.mul (Mat3.mul (weylD q p) (phasePoint 0 0)) (Mat3.conjTranspose (weylD q p)))) = true := by
    decide
  intro q p
  exact eq_of_beq (allFin3_sound _ (allFin3_sound _ h q) p)

/-- **Theorem W1a**: Every phase-point operator `A_{q,p}` is Hermitian (`A_{q,p}† = A_{q,p}`). -/
theorem phasePoint_hermitian :
    ∀ q p : Fin 3, Mat3.conjTranspose (phasePoint q p) = phasePoint q p := by
  have h : allFin3 (fun q => allFin3 (fun p =>
      Mat3.conjTranspose (phasePoint q p) == phasePoint q p)) = true := by
    decide
  intro q p
  exact eq_of_beq (allFin3_sound _ (allFin3_sound _ h q) p)

/-- **Theorem W1b**: Every phase-point operator `A_{q,p}` has unit trace (`Tr(A_{q,p}) = 1`). -/
theorem phasePoint_trace_one :
    ∀ q p : Fin 3, Mat3.trace (phasePoint q p) = EInt.one := by
  have h : allFin3 (fun q => allFin3 (fun p =>
      Mat3.trace (phasePoint q p) == EInt.one)) = true := by
    decide
  intro q p
  exact eq_of_beq (allFin3_sound _ (allFin3_sound _ h q) p)

/-- **Theorem W1c**: Phase-point operators are orthogonal with Hilbert–Schmidt norm `Tr(A_u A_v) = 3 δ_{u,v}`. -/
theorem phasePoint_orthonormal :
    ∀ q1 p1 q2 p2 : Fin 3,
      Mat3.trace (Mat3.mul (phasePoint q1 p1) (phasePoint q2 p2)) =
        if q1 == q2 && p1 == p2 then EInt.ofInt 3 else EInt.zero := by
  have h : allFin3 (fun q1 => allFin3 (fun p1 => allFin3 (fun q2 => allFin3 (fun p2 =>
      Mat3.trace (Mat3.mul (phasePoint q1 p1) (phasePoint q2 p2)) ==
        if q1 == q2 && p1 == p2 then EInt.ofInt 3 else EInt.zero)))) = true := by
    decide
  intro q1 p1 q2 p2
  exact eq_of_beq (allFin3_sound _ (allFin3_sound _ (allFin3_sound _ (allFin3_sound _ h q1) p1) q2) p2)

/-- **Theorem W1d**: Phase-point operators satisfy the resolution of identity `∑_{q,p} A_{q,p} = 3 I_3`. -/
theorem phasePoint_complete :
    phasePointSum = Mat3.scaleInt 3 Mat3.identity := by
  decide

/-- **Theorem W1 (Combined)**: Gross discrete Wigner phase-point operators on `Z_3 × Z_3`
    are Hermitian, trace `1`, orthonormal (`Tr(A_u A_v) = 3 δ_{u,v}`), and complete (`∑ A_{q,p} = 3 I_3`). -/
theorem gross_phase_point_axioms :
    (∀ q p : Fin 3, Mat3.conjTranspose (phasePoint q p) = phasePoint q p) ∧
    (∀ q p : Fin 3, Mat3.trace (phasePoint q p) = EInt.one) ∧
    (∀ q1 p1 q2 p2 : Fin 3,
      Mat3.trace (Mat3.mul (phasePoint q1 p1) (phasePoint q2 p2)) =
        if q1 == q2 && p1 == p2 then EInt.ofInt 3 else EInt.zero) ∧
    phasePointSum = Mat3.scaleInt 3 Mat3.identity :=
  ⟨phasePoint_hermitian, phasePoint_trace_one, phasePoint_orthonormal, phasePoint_complete⟩

/-! ## Section 3: Qutrit States, 12 Stabilizer States, Convexity & Magic States (`W2`–`W4`) -/

/-- Unnormalized pure qutrit state `|ψ⟩ ∈ Z[ω]^3` with exact positive integer norm squared `⟨ψ|ψ⟩ = normSq`. -/
structure QutritPureState where
  vec : Vec3
  normSq : Int
  normSq_pos : 0 < normSq
  norm_ok : Vec3.inner vec vec = EInt.ofInt normSq

/-- Exact rational qutrit density matrix `ρ = (1 / den) * mat` with `den > 0`. -/
structure QutritDensity where
  mat : Mat3
  den : Int
  den_pos : 0 < den

def pureToDensity (ψ : QutritPureState) : QutritDensity :=
  ⟨Mat3.outer ψ.vec ψ.vec, ψ.normSq, ψ.normSq_pos⟩

/-- Two density matrices represent the same physical operator `M_1 / d_1 = M_2 / d_2` iff `d_2 M_1 = d_1 M_2`. -/
def densityMatEq (ρ1 ρ2 : QutritDensity) : Prop :=
  Mat3.scaleInt ρ2.den ρ1.mat = Mat3.scaleInt ρ1.den ρ2.mat

/-- Discrete Wigner quasi-probability `W_ρ(q,p) = Tr(ρ A_{q,p}) / 3 = Tr(M A_{q,p}) / (3 d)`. -/
def wignerDensity (ρ : QutritDensity) (q p : Fin 3) : ERat :=
  ⟨Mat3.trace (Mat3.mul ρ.mat (phasePoint q p)), 3 * ρ.den, by have := ρ.den_pos; omega⟩

/-- Sum of discrete Wigner quasi-probabilities over all 9 phase-space points `Z_3 × Z_3`. -/
def wignerDensitySum (ρ : QutritDensity) : ERat :=
  ⟨Mat3.trace (Mat3.mul ρ.mat phasePointSum), 3 * ρ.den, by have := ρ.den_pos; omega⟩

def wignerGridSum (f : Fin 3 → Fin 3 → ERat) : ERat :=
  let rowSum (q : Fin 3) := ERat.add (ERat.add (f q 0) (f q 1)) (f q 2)
  ERat.add (ERat.add (rowSum 0) (rowSum 1)) (rowSum 2)

theorem wignerDensity_grid_sum_eq (ρ : QutritDensity) :
    ERat.equiv (wignerGridSum (wignerDensity ρ)) (wignerDensitySum ρ) := by
  have htr :
      Mat3.trace (Mat3.mul ρ.mat phasePointSum) =
        let rsum (q : Fin 3) :=
          EInt.add (EInt.add (Mat3.trace (Mat3.mul ρ.mat (phasePoint q 0)))
                             (Mat3.trace (Mat3.mul ρ.mat (phasePoint q 1))))
                   (Mat3.trace (Mat3.mul ρ.mat (phasePoint q 2)))
        EInt.add (EInt.add (rsum 0) (rsum 1)) (rsum 2) := by
    simp only [phasePointSum, Mat3.mul_add_right, Mat3.trace_add]
  unfold wignerGridSum wignerDensitySum wignerDensity ERat.equiv ERat.add
  rw [htr]
  rcases Mat3.trace (Mat3.mul ρ.mat (phasePoint 0 0)) with ⟨a00, b00⟩
  rcases Mat3.trace (Mat3.mul ρ.mat (phasePoint 0 1)) with ⟨a01, b01⟩
  rcases Mat3.trace (Mat3.mul ρ.mat (phasePoint 0 2)) with ⟨a02, b02⟩
  rcases Mat3.trace (Mat3.mul ρ.mat (phasePoint 1 0)) with ⟨a10, b10⟩
  rcases Mat3.trace (Mat3.mul ρ.mat (phasePoint 1 1)) with ⟨a11, b11⟩
  rcases Mat3.trace (Mat3.mul ρ.mat (phasePoint 1 2)) with ⟨a12, b12⟩
  rcases Mat3.trace (Mat3.mul ρ.mat (phasePoint 2 0)) with ⟨a20, b20⟩
  rcases Mat3.trace (Mat3.mul ρ.mat (phasePoint 2 1)) with ⟨a21, b21⟩
  rcases Mat3.trace (Mat3.mul ρ.mat (phasePoint 2 2)) with ⟨a22, b22⟩
  simp only [EInt.scale, EInt.add]
  grind

theorem wignerDensitySum_eq_one_of_trace (ρ : QutritDensity)
    (htr : Mat3.trace ρ.mat = EInt.ofInt ρ.den) :
    ERat.equiv (wignerDensitySum ρ) ERat.one := by
  unfold wignerDensitySum ERat.equiv ERat.one
  rw [phasePoint_complete, Mat3.mul_scaleInt_right, Mat3.mul_identity_right,
      Mat3.trace_scaleInt, htr, EInt.scale_ofInt]
  simp only [EInt.scale, EInt.one, EInt.ofInt]
  grind

theorem wignerGridSum_eq_one_of_trace (ρ : QutritDensity)
    (htr : Mat3.trace ρ.mat = EInt.ofInt ρ.den) :
    ERat.exactReal (wignerGridSum (wignerDensity ρ)) 1 1 :=
  ERat.exactReal_one_of_equiv_one
    (ERat.equiv_trans (wignerDensity_grid_sum_eq ρ) (wignerDensitySum_eq_one_of_trace ρ htr))

theorem wignerDensity_eq_of_densityMatEq {ρ1 ρ2 : QutritDensity} (heq : densityMatEq ρ1 ρ2)
    (q p : Fin 3) : ERat.equiv (wignerDensity ρ1 q p) (wignerDensity ρ2 q p) := by
  unfold densityMatEq at heq
  unfold wignerDensity ERat.equiv
  have hmul : Mat3.mul (Mat3.scaleInt ρ2.den ρ1.mat) (phasePoint q p) =
      Mat3.mul (Mat3.scaleInt ρ1.den ρ2.mat) (phasePoint q p) := by
    rw [heq]
  rw [Mat3.mul_scaleInt_left, Mat3.mul_scaleInt_left] at hmul
  have htr : Mat3.trace (Mat3.scaleInt ρ2.den (Mat3.mul ρ1.mat (phasePoint q p))) =
      Mat3.trace (Mat3.scaleInt ρ1.den (Mat3.mul ρ2.mat (phasePoint q p))) := by
    rw [hmul]
  rw [Mat3.trace_scaleInt, Mat3.trace_scaleInt] at htr
  calc EInt.scale (3 * ρ2.den) (Mat3.trace (Mat3.mul ρ1.mat (phasePoint q p)))
      = EInt.scale 3 (EInt.scale ρ2.den (Mat3.trace (Mat3.mul ρ1.mat (phasePoint q p)))) := by
          rw [EInt.scale_scale]
    _ = EInt.scale 3 (EInt.scale ρ1.den (Mat3.trace (Mat3.mul ρ2.mat (phasePoint q p)))) := by
          rw [htr]
    _ = EInt.scale (3 * ρ1.den) (Mat3.trace (Mat3.mul ρ2.mat (phasePoint q p))) := by
          rw [EInt.scale_scale]

/-! ### The 12 Pure Qutrit Stabilizer States (4 Mutually Unbiased Bases) -/

def zEigenVec (k : Fin 3) : Vec3 :=
  match k.val with
  | 0 => ⟨EInt.one, EInt.zero, EInt.zero⟩
  | 1 => ⟨EInt.zero, EInt.one, EInt.zero⟩
  | _ => ⟨EInt.zero, EInt.zero, EInt.one⟩

def xEigenVec (k : Fin 3) : Vec3 :=
  ⟨EInt.one, EInt.omegaPow (2 * k.val), EInt.omegaPow k.val⟩

def xzEigenVec (k : Fin 3) : Vec3 :=
  ⟨EInt.one, EInt.omegaPow (2 * k.val), EInt.omegaPow (k.val + 1)⟩

def xz2EigenVec (k : Fin 3) : Vec3 :=
  ⟨EInt.one, EInt.omegaPow (2 * k.val), EInt.omegaPow (k.val + 2)⟩

def stabilizerVec (i : Fin 12) : Vec3 :=
  let k : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
  match i.val / 3 with
  | 0 => zEigenVec k
  | 1 => xEigenVec k
  | 2 => xzEigenVec k
  | _ => xz2EigenVec k

def stabilizerNormSq (i : Fin 12) : Int :=
  if i.val / 3 == 0 then 1 else 3

theorem stabilizer_normSq_pos (i : Fin 12) : 0 < stabilizerNormSq i := by
  unfold stabilizerNormSq
  cases h : (i.val / 3 == 0) <;> simp <;> omega

theorem stabilizer_norm_ok :
    ∀ i : Fin 12, Vec3.inner (stabilizerVec i) (stabilizerVec i) = EInt.ofInt (stabilizerNormSq i) := by
  have h : allFin12 (fun i =>
      Vec3.inner (stabilizerVec i) (stabilizerVec i) == EInt.ofInt (stabilizerNormSq i)) = true := by
    decide
  intro i
  exact eq_of_beq (allFin12_sound _ h i)

def stabilizerPureState (i : Fin 12) : QutritPureState :=
  ⟨stabilizerVec i, stabilizerNormSq i, stabilizer_normSq_pos i, stabilizer_norm_ok i⟩

def stabilizerDensity (i : Fin 12) : QutritDensity :=
  pureToDensity (stabilizerPureState i)

def basisPauliOp (b : Nat) : Mat3 :=
  match b with
  | 0 => pauliZ3
  | 1 => pauliX3
  | 2 => pauliXZ3
  | _ => pauliXZ2_3

theorem stabilizer_eigenstates_exact :
    ∀ i : Fin 12,
      Mat3.mulVec (basisPauliOp (i.val / 3)) (stabilizerPureState i).vec =
        Vec3.scale (EInt.omegaPow (i.val % 3)) (stabilizerPureState i).vec := by
  have h : allFin12 (fun i =>
      Mat3.mulVec (basisPauliOp (i.val / 3)) (stabilizerPureState i).vec ==
        Vec3.scale (EInt.omegaPow (i.val % 3)) (stabilizerPureState i).vec) = true := by
    decide
  intro i
  exact eq_of_beq (allFin12_sound _ h i)

theorem stabilizer_same_basis_orthogonal :
    ∀ i j : Fin 12, i.val / 3 = j.val / 3 → i ≠ j →
      Vec3.inner (stabilizerPureState i).vec (stabilizerPureState j).vec = EInt.zero := by
  have h : allFin12 (fun i => allFin12 (fun j =>
      if (i.val / 3 == j.val / 3) && (i != j) then
        Vec3.inner (stabilizerPureState i).vec (stabilizerPureState j).vec == EInt.zero
      else true)) = true := by
    decide
  intro i j hbas hne
  have hij := allFin12_sound _ (allFin12_sound _ h i) j
  have hcond : ((i.val / 3 == j.val / 3) && (i != j)) = true := by
    simp [hbas, hne]
  rw [hcond] at hij
  exact eq_of_beq hij

theorem stabilizer_different_basis_unbiased :
    ∀ i j : Fin 12, i.val / 3 ≠ j.val / 3 →
      3 * EInt.normSq (Vec3.inner (stabilizerPureState i).vec (stabilizerPureState j).vec) =
        (stabilizerPureState i).normSq * (stabilizerPureState j).normSq := by
  have h : allFin12 (fun i => allFin12 (fun j =>
      if i.val / 3 != j.val / 3 then
        3 * EInt.normSq (Vec3.inner (stabilizerPureState i).vec (stabilizerPureState j).vec) ==
          (stabilizerPureState i).normSq * (stabilizerPureState j).normSq
      else true)) = true := by
    decide
  intro i j hne
  have hij := allFin12_sound _ (allFin12_sound _ h i) j
  have hcond : (i.val / 3 != j.val / 3) = true := bne_iff_ne.mpr hne
  rw [hcond] at hij
  exact eq_of_beq hij

theorem stabilizer_trace_normalized :
    ∀ i : Fin 12, Mat3.trace (stabilizerDensity i).mat = EInt.ofInt (stabilizerDensity i).den := by
  have h : allFin12 (fun i =>
      Mat3.trace (stabilizerDensity i).mat == EInt.ofInt (stabilizerDensity i).den) = true := by
    decide
  intro i
  exact eq_of_beq (allFin12_sound _ h i)

/-- **Theorem W2**: All 12 pure qutrit stabilizer states (the 4 mutually unbiased bases
    of `Z, X, XZ, XZ²`) have imaginary part `0`, non-negative Wigner quasi-probability
    `W(q,p) ≥ 0` on every point `(q,p) ∈ Z_3 × Z_3`, and sum to `1` (`∑ W(q,p) = 1`). -/
theorem all_12_qutrit_stabilizers_wigner_nonneg :
    ∀ i : Fin 12,
      (∀ q p : Fin 3,
        (wignerDensity (stabilizerDensity i) q p).isReal = true ∧
        (wignerDensity (stabilizerDensity i) q p).isNonneg = true) ∧
      ERat.exactReal (wignerGridSum (wignerDensity (stabilizerDensity i))) 1 1 ∧
      ERat.exactReal (wignerDensitySum (stabilizerDensity i)) 1 1 := by
  have hW : allFin12 (fun i => allFin3 (fun q => allFin3 (fun p =>
      (wignerDensity (stabilizerDensity i) q p).isReal &&
      (wignerDensity (stabilizerDensity i) q p).isNonneg))) = true := by
    decide
  intro i
  refine ⟨?_, ?_, ?_⟩
  · intro q p
    have hqp := allFin3_sound _ (allFin3_sound _ (allFin12_sound _ hW i) q) p
    simp only [Bool.and_eq_true] at hqp
    exact hqp
  · exact wignerGridSum_eq_one_of_trace (stabilizerDensity i) (stabilizer_trace_normalized i)
  · exact ERat.exactReal_one_of_equiv_one
      (wignerDensitySum_eq_one_of_trace (stabilizerDensity i) (stabilizer_trace_normalized i))

/-! ### Convex Mixtures Preserve Wigner Non-Negativity (`Theorem W3`) -/

/-- A qutrit density operator is Wigner-nonnegative if every phase-space point has real, non-negative `W(q,p)`. -/
def WignerNonneg (ρ : QutritDensity) : Prop :=
  ∀ q p : Fin 3,
    (wignerDensity ρ q p).isReal = true ∧ (wignerDensity ρ q p).isNonneg = true

def zeroDensity : QutritDensity := ⟨Mat3.zero, 1, by omega⟩

def scaleDensity (c : QRat) (ρ : QutritDensity) : QutritDensity :=
  ⟨Mat3.scaleInt c.num ρ.mat, c.den * ρ.den, Int.mul_pos c.den_pos ρ.den_pos⟩

def addDensity (ρ1 ρ2 : QutritDensity) : QutritDensity :=
  ⟨Mat3.add (Mat3.scaleInt ρ2.den ρ1.mat) (Mat3.scaleInt ρ1.den ρ2.mat),
   ρ1.den * ρ2.den,
   Int.mul_pos ρ1.den_pos ρ2.den_pos⟩

def mixDensities : List (QRat × QutritDensity) → QutritDensity
  | [] => zeroDensity
  | (c, ρ) :: rest => addDensity (scaleDensity c ρ) (mixDensities rest)

def mixStabilizers (weights : List (QRat × Fin 12)) : QutritDensity :=
  mixDensities (weights.map fun (c, i) => (c, stabilizerDensity i))

theorem zeroDensity_wigner_nonneg : WignerNonneg zeroDensity := by
  intro q p
  simp only [wignerDensity, zeroDensity, ERat.isReal, ERat.isNonneg]
  rw [Mat3.mul_zero_left]
  exact ⟨rfl, rfl⟩

theorem scaleDensity_wigner_nonneg (c : QRat) (hc : 0 ≤ c.num) (ρ : QutritDensity)
    (hρ : WignerNonneg ρ) : WignerNonneg (scaleDensity c ρ) := by
  intro q p
  have hqp := hρ q p
  simp only [wignerDensity, scaleDensity, ERat.isReal, ERat.isNonneg] at hqp ⊢
  rw [Mat3.mul_scaleInt_left, Mat3.trace_scaleInt]
  exact ⟨EInt.isReal_scale c.num _ hqp.1, EInt.isNonneg_scale c.num hc _ hqp.2⟩

theorem addDensity_wigner_nonneg (ρ1 ρ2 : QutritDensity)
    (h1 : WignerNonneg ρ1) (h2 : WignerNonneg ρ2) : WignerNonneg (addDensity ρ1 ρ2) := by
  intro q p
  have h1qp := h1 q p
  have h2qp := h2 q p
  simp only [wignerDensity, addDensity, ERat.isReal, ERat.isNonneg] at h1qp h2qp ⊢
  rw [Mat3.mul_add_left, Mat3.mul_scaleInt_left, Mat3.mul_scaleInt_left,
      Mat3.trace_add, Mat3.trace_scaleInt, Mat3.trace_scaleInt]
  have hd1 : 0 ≤ ρ1.den := by have := ρ1.den_pos; omega
  have hd2 : 0 ≤ ρ2.den := by have := ρ2.den_pos; omega
  exact ⟨EInt.isReal_add _ _ (EInt.isReal_scale ρ2.den _ h1qp.1) (EInt.isReal_scale ρ1.den _ h2qp.1),
         EInt.isNonneg_add _ _ (EInt.isNonneg_scale ρ2.den hd2 _ h1qp.2)
                               (EInt.isNonneg_scale ρ1.den hd1 _ h2qp.2)⟩

/-- **Theorem W3**: Any finite non-negative rational mixture of Wigner-nonnegative states
    preserves Wigner non-negativity across all of `Z_3 × Z_3`. -/
theorem convex_mixture_wigner_nonneg :
    ∀ mix : List (QRat × QutritDensity),
      (∀ item ∈ mix, 0 ≤ item.1.num ∧ WignerNonneg item.2) →
      WignerNonneg (mixDensities mix)
  | [], _ => zeroDensity_wigner_nonneg
  | (c, ρ) :: rest, h => by
    have hhead := h (c, ρ) (by simp)
    have hrest := convex_mixture_wigner_nonneg rest (fun item hmem => h item (by simp [hmem]))
    exact addDensity_wigner_nonneg _ _ (scaleDensity_wigner_nonneg c hhead.1 ρ hhead.2) hrest

theorem stabilizer_wigner_nonneg (i : Fin 12) : WignerNonneg (stabilizerDensity i) :=
  (all_12_qutrit_stabilizers_wigner_nonneg i).1

/-- **Theorem W3 (Stabilizer Polytope Corollary)**: Every convex / non-negative rational mixture
    of the 12 qutrit stabilizer states is Wigner-nonnegative everywhere on `Z_3 × Z_3`. -/
theorem stabilizer_convex_mixture_wigner_nonneg (weights : List (QRat × Fin 12))
    (hw : ∀ w ∈ weights, 0 ≤ w.1.num) :
    WignerNonneg (mixStabilizers weights) := by
  apply convex_mixture_wigner_nonneg
  intro item hmem
  simp only [List.mem_map] at hmem
  rcases hmem with ⟨⟨c, i⟩, hmemw, rfl⟩
  exact ⟨hw (c, i) hmemw, stabilizer_wigner_nonneg i⟩

/-! ### Magic States: Strange `|S⟩` and Norrell `|N⟩` (`Theorem W4`) -/

/-- Strange qutrit magic state `|S⟩ = (0, 1, -1) / √2`. -/
def strangeState : QutritPureState :=
  ⟨⟨EInt.zero, EInt.one, EInt.ofInt (-1)⟩, 2, by omega, by decide⟩

def strangeDensity : QutritDensity := pureToDensity strangeState

/-- Norrell qutrit magic state `|N⟩ = (-1, 2, -1) / √6`. -/
def norrellState : QutritPureState :=
  ⟨⟨EInt.ofInt (-1), EInt.ofInt 2, EInt.ofInt (-1)⟩, 6, by omega, by decide⟩

def norrellDensity : QutritDensity := pureToDensity norrellState

/-- **Theorem W4a**: The Strange state `|S⟩ ~ (0, 1, -1)` has exact Wigner value
    `W_S(0,0) = -1/3 < 0` and unit total Wigner sum `∑ W_S(q,p) = 1`. -/
theorem strange_state_strict_wigner_negativity :
    ERat.exactReal (wignerDensity strangeDensity 0 0) (-1) 3 ∧
    (wignerDensity strangeDensity 0 0).isNeg = true ∧
    (wignerDensity strangeDensity 0 0).isNonneg = false ∧
    ERat.exactReal (wignerDensitySum strangeDensity) 1 1 := by
  have h1 : ERat.exactReal (wignerDensity strangeDensity 0 0) (-1) 3 := by
    simp only [ERat.exactReal]
    decide
  have h2 : (wignerDensity strangeDensity 0 0).isNeg = true := by decide
  have h3 : (wignerDensity strangeDensity 0 0).isNonneg = false := by decide
  have h4 : ERat.exactReal (wignerDensitySum strangeDensity) 1 1 := by
    simp only [ERat.exactReal]
    decide
  exact ⟨h1, h2, h3, h4⟩

/-- **Theorem W4b**: The Norrell state `|N⟩ ~ (-1, 2, -1)` has exact Wigner value
    `W_N(0,0) = -1/6 < 0` and unit total Wigner sum `∑ W_N(q,p) = 1`. -/
theorem norrell_state_strict_wigner_negativity :
    ERat.exactReal (wignerDensity norrellDensity 0 0) (-1) 6 ∧
    (wignerDensity norrellDensity 0 0).isNeg = true ∧
    (wignerDensity norrellDensity 0 0).isNonneg = false ∧
    ERat.exactReal (wignerDensitySum norrellDensity) 1 1 := by
  have h1 : ERat.exactReal (wignerDensity norrellDensity 0 0) (-1) 6 := by
    simp only [ERat.exactReal]
    decide
  have h2 : (wignerDensity norrellDensity 0 0).isNeg = true := by decide
  have h3 : (wignerDensity norrellDensity 0 0).isNonneg = false := by decide
  have h4 : ERat.exactReal (wignerDensitySum norrellDensity) 1 1 := by
    simp only [ERat.exactReal]
    decide
  exact ⟨h1, h2, h3, h4⟩

theorem outside_wigner_nonneg_polytope (ρ : QutritDensity) (hnn : WignerNonneg ρ) :
    ¬ densityMatEq ρ strangeDensity ∧ ¬ densityMatEq ρ norrellDensity := by
  refine ⟨?_, ?_⟩
  · intro heq
    have heqv := wignerDensity_eq_of_densityMatEq heq 0 0
    have hnn0 := (hnn 0 0).2
    have hS_nn := ERat.isNonneg_of_equiv heqv hnn0
    have hS_neg := strange_state_strict_wigner_negativity.2.2.1
    rw [hS_neg] at hS_nn
    cases hS_nn
  · intro heq
    have heqv := wignerDensity_eq_of_densityMatEq heq 0 0
    have hnn0 := (hnn 0 0).2
    have hN_nn := ERat.isNonneg_of_equiv heqv hnn0
    have hN_neg := norrell_state_strict_wigner_negativity.2.2.1
    rw [hN_neg] at hN_nn
    cases hN_nn

/-- **Theorem W4 (Polytope Separation)**: Neither `|S⟩` nor `|N⟩` can be written as any
    non-negative rational convex combination of the 12 qutrit stabilizer states. -/
theorem magic_outside_stabilizer_polytope (weights : List (QRat × Fin 12))
    (hw : ∀ w ∈ weights, 0 ≤ w.1.num) :
    ¬ densityMatEq (mixStabilizers weights) strangeDensity ∧
    ¬ densityMatEq (mixStabilizers weights) norrellDensity :=
  outside_wigner_nonneg_polytope (mixStabilizers weights)
    (stabilizer_convex_mixture_wigner_nonneg weights hw)

/-! ## Section 4: 2-Qubit Peres–Mermin Magic Square Contextuality (`Theorem W5`) -/

structure Vec4Int where
  v0 : Int
  v1 : Int
  v2 : Int
  v3 : Int
  deriving DecidableEq, Repr

structure Mat4Int where
  r0 : Vec4Int
  r1 : Vec4Int
  r2 : Vec4Int
  r3 : Vec4Int
  deriving DecidableEq, Repr

namespace Mat4Int

def identity : Mat4Int :=
  ⟨⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩⟩

def negIdentity : Mat4Int :=
  ⟨⟨-1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, -1⟩⟩

def transpose (m : Mat4Int) : Mat4Int :=
  ⟨⟨m.r0.v0, m.r1.v0, m.r2.v0, m.r3.v0⟩,
   ⟨m.r0.v1, m.r1.v1, m.r2.v1, m.r3.v1⟩,
   ⟨m.r0.v2, m.r1.v2, m.r2.v2, m.r3.v2⟩,
   ⟨m.r0.v3, m.r1.v3, m.r2.v3, m.r3.v3⟩⟩

private def dotRowCol (r : Vec4Int) (m2 : Mat4Int) (col : Nat) : Int :=
  match col with
  | 0 => r.v0 * m2.r0.v0 + r.v1 * m2.r1.v0 + r.v2 * m2.r2.v0 + r.v3 * m2.r3.v0
  | 1 => r.v0 * m2.r0.v1 + r.v1 * m2.r1.v1 + r.v2 * m2.r2.v1 + r.v3 * m2.r3.v1
  | 2 => r.v0 * m2.r0.v2 + r.v1 * m2.r1.v2 + r.v2 * m2.r2.v2 + r.v3 * m2.r3.v2
  | _ => r.v0 * m2.r0.v3 + r.v1 * m2.r1.v3 + r.v2 * m2.r2.v3 + r.v3 * m2.r3.v3

private def mulRow (r : Vec4Int) (m2 : Mat4Int) : Vec4Int :=
  ⟨dotRowCol r m2 0, dotRowCol r m2 1, dotRowCol r m2 2, dotRowCol r m2 3⟩

def mul (m1 m2 : Mat4Int) : Mat4Int :=
  ⟨mulRow m1.r0 m2, mulRow m1.r1 m2, mulRow m1.r2 m2, mulRow m1.r3 m2⟩

end Mat4Int

/-- The 9 integer 2-qubit Pauli observables of the Peres–Mermin Magic Square:
    Row 0: `I⊗Z`, `Z⊗I`, `Z⊗Z`
    Row 1: `X⊗I`, `I⊗X`, `X⊗X`
    Row 2: `X⊗Z`, `Z⊗X`, `Y⊗Y` (note `Y⊗Y = -(XZ ⊗ XZ)` has exact integer entries in `{-1, 0, 1}`). -/
def peresMerminGrid (r c : Fin 3) : Mat4Int :=
  match r.val, c.val with
  | 0, 0 => ⟨⟨1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, -1⟩⟩
  | 0, 1 => ⟨⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, -1⟩⟩
  | 0, 2 => ⟨⟨1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 0, 1⟩⟩
  | 1, 0 => ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩⟩
  | 1, 1 => ⟨⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩⟩
  | 1, 2 => ⟨⟨0, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
  | 2, 0 => ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, -1⟩, ⟨1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩⟩
  | 2, 1 => ⟨⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, -1, 0⟩⟩
  | _, _ => ⟨⟨0, 0, 0, -1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩, ⟨-1, 0, 0, 0⟩⟩

/-- Every observable in the Peres–Mermin Magic Square is symmetric (`Mᵀ = M`), involutory (`M² = I`),
    and pairwise commutes within every row context and every column context. -/
theorem peres_mermin_observables_valid :
    (∀ r c : Fin 3,
      Mat4Int.transpose (peresMerminGrid r c) = peresMerminGrid r c ∧
      Mat4Int.mul (peresMerminGrid r c) (peresMerminGrid r c) = Mat4Int.identity) ∧
    (∀ r c1 c2 : Fin 3,
      Mat4Int.mul (peresMerminGrid r c1) (peresMerminGrid r c2) =
      Mat4Int.mul (peresMerminGrid r c2) (peresMerminGrid r c1)) ∧
    (∀ c r1 r2 : Fin 3,
      Mat4Int.mul (peresMerminGrid r1 c) (peresMerminGrid r2 c) =
      Mat4Int.mul (peresMerminGrid r2 c) (peresMerminGrid r1 c)) := by
  have h1 : allFin3 (fun r => allFin3 (fun c =>
      (Mat4Int.transpose (peresMerminGrid r c) == peresMerminGrid r c) &&
      (Mat4Int.mul (peresMerminGrid r c) (peresMerminGrid r c) == Mat4Int.identity))) = true := by
    decide
  have h2 : allFin3 (fun r => allFin3 (fun c1 => allFin3 (fun c2 =>
      Mat4Int.mul (peresMerminGrid r c1) (peresMerminGrid r c2) ==
      Mat4Int.mul (peresMerminGrid r c2) (peresMerminGrid r c1)))) = true := by
    decide
  have h3 : allFin3 (fun c => allFin3 (fun r1 => allFin3 (fun r2 =>
      Mat4Int.mul (peresMerminGrid r1 c) (peresMerminGrid r2 c) ==
      Mat4Int.mul (peresMerminGrid r2 c) (peresMerminGrid r1 c)))) = true := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · intro r c
    have hrc := allFin3_sound _ (allFin3_sound _ h1 r) c
    simp only [Bool.and_eq_true] at hrc
    exact ⟨eq_of_beq hrc.1, eq_of_beq hrc.2⟩
  · intro r c1 c2
    exact eq_of_beq (allFin3_sound _ (allFin3_sound _ (allFin3_sound _ h2 r) c1) c2)
  · intro c r1 r2
    exact eq_of_beq (allFin3_sound _ (allFin3_sound _ (allFin3_sound _ h3 c) r1) r2)

/-- **Theorem W5a**: Quantum Peres–Mermin row products are `+I, +I, +I` and column products are `+I, +I, -I`. -/
theorem peres_mermin_quantum_products :
    (∀ r : Fin 3,
      Mat4Int.mul (Mat4Int.mul (peresMerminGrid r 0) (peresMerminGrid r 1)) (peresMerminGrid r 2) =
        Mat4Int.identity) ∧
    (Mat4Int.mul (Mat4Int.mul (peresMerminGrid 0 0) (peresMerminGrid 1 0)) (peresMerminGrid 2 0) =
      Mat4Int.identity) ∧
    (Mat4Int.mul (Mat4Int.mul (peresMerminGrid 0 1) (peresMerminGrid 1 1)) (peresMerminGrid 2 1) =
      Mat4Int.identity) ∧
    (Mat4Int.mul (Mat4Int.mul (peresMerminGrid 0 2) (peresMerminGrid 1 2)) (peresMerminGrid 2 2) =
      Mat4Int.negIdentity) := by
  have hr : allFin3 (fun r =>
      Mat4Int.mul (Mat4Int.mul (peresMerminGrid r 0) (peresMerminGrid r 1)) (peresMerminGrid r 2) ==
        Mat4Int.identity) = true := by
    decide
  refine ⟨fun r => eq_of_beq (allFin3_sound _ hr r), ?_, ?_, ?_⟩ <;> decide

/-- **Theorem W5b**: No classical non-contextual assignment `v : Fin 3 → Fin 3 → {-1, +1}` of
    the 9 Peres–Mermin observables can satisfy all 6 row and column parity constraints. -/
theorem peres_mermin_classical_impossible (v : Fin 3 → Fin 3 → Int)
    (_hv : ∀ r c : Fin 3, v r c = 1 ∨ v r c = -1)
    (hr0 : v 0 0 * v 0 1 * v 0 2 = 1)
    (hr1 : v 1 0 * v 1 1 * v 1 2 = 1)
    (hr2 : v 2 0 * v 2 1 * v 2 2 = 1)
    (hc0 : v 0 0 * v 1 0 * v 2 0 = 1)
    (hc1 : v 0 1 * v 1 1 * v 2 1 = 1)
    (hc2 : v 0 2 * v 1 2 * v 2 2 = -1) : False := by
  have hrows : (v 0 0 * v 0 1 * v 0 2) * (v 1 0 * v 1 1 * v 1 2) * (v 2 0 * v 2 1 * v 2 2) = 1 := by
    rw [hr0, hr1, hr2]; decide
  have hcols : (v 0 0 * v 1 0 * v 2 0) * (v 0 1 * v 1 1 * v 2 1) * (v 0 2 * v 1 2 * v 2 2) = -1 := by
    rw [hc0, hc1, hc2]; decide
  have hrearrange :
      (v 0 0 * v 0 1 * v 0 2) * (v 1 0 * v 1 1 * v 1 2) * (v 2 0 * v 2 1 * v 2 2) =
      (v 0 0 * v 1 0 * v 2 0) * (v 0 1 * v 1 1 * v 2 1) * (v 0 2 * v 1 2 * v 2 2) := by
    grind
  rw [hrows, hcols] at hrearrange
  omega

/-! ## Section 5: Strange-State Hesse SIC-POVM over `Z[ω]` (`Theorem W6`) -/

def allFin9 (p : Fin 9 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 && p 8

theorem allFin9_sound (p : Fin 9 → Bool) (h : allFin9 p = true) : ∀ i : Fin 9, p i = true := by
  intro ⟨i, hi⟩
  unfold allFin9 at h
  simp only [Bool.and_eq_true] at h
  match i with
  | 0 => exact h.1.1.1.1.1.1.1.1
  | 1 => exact h.1.1.1.1.1.1.1.2
  | 2 => exact h.1.1.1.1.1.1.2
  | 3 => exact h.1.1.1.1.1.2
  | 4 => exact h.1.1.1.1.2
  | 5 => exact h.1.1.1.2
  | 6 => exact h.1.1.2
  | 7 => exact h.1.2
  | 8 => exact h.2
  | n + 9 => omega

private def existsFin3 (p : Fin 3 → Bool) : Bool :=
  p 0 || p 1 || p 2

private theorem existsFin3_sound (p : Fin 3 → Bool) (h : existsFin3 p = true) :
    ∃ i : Fin 3, p i = true := by
  unfold existsFin3 at h
  simp only [Bool.or_eq_true] at h
  rcases h with (h0 | h1) | h2
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩
  · exact ⟨2, h2⟩

/-- Cyclic shift operator `X |j⟩ = |j + 1 mod 3⟩` on `Vec3`. -/
def weylXVec (v : Vec3) : Vec3 :=
  ⟨v.v2, v.v0, v.v1⟩

/-- Phase clock operator `Z |j⟩ = ω^j |j⟩` on `Vec3` over `Z[ω]`. -/
def weylZVec (v : Vec3) : Vec3 :=
  ⟨v.v0, EInt.mul EInt.omega v.v1, EInt.mul EInt.omega2 v.v2⟩

def applyPow {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (applyPow f n x)

/-- The `9` vectors of the Hesse SIC-POVM generated by the Weyl–Heisenberg orbit of `|S⟩ = (0, 1, -1)`. -/
def hesseSicVec (k : Fin 9) : Vec3 :=
  applyPow weylXVec (k.val / 3) (applyPow weylZVec (k.val % 3) strangeState.vec)

private theorem hesseSicVec_norm_ok :
    ∀ k : Fin 9, Vec3.inner (hesseSicVec k) (hesseSicVec k) = EInt.ofInt 2 := by
  have h : allFin9 (fun k =>
      Vec3.inner (hesseSicVec k) (hesseSicVec k) == EInt.ofInt 2) = true := by
    decide
  intro k
  exact eq_of_beq (allFin9_sound _ h k)

def hesseSicPure (k : Fin 9) : QutritPureState :=
  ⟨hesseSicVec k, 2, by omega, hesseSicVec_norm_ok k⟩

def hesseSicDensity (k : Fin 9) : QutritDensity :=
  pureToDensity (hesseSicPure k)

/-- Sum of the `9` unnormalized rank-1 projectors `∑_{k=0}^8 |v_k⟩⟨v_k|` in `Z[ω]^{3 × 3}`. -/
def hesseProjectorSum : Mat3 :=
  Mat3.add
    (Mat3.add (Mat3.add (hesseSicDensity 0).mat (hesseSicDensity 1).mat)
              (Mat3.add (hesseSicDensity 2).mat (hesseSicDensity 3).mat))
    (Mat3.add (Mat3.add (hesseSicDensity 4).mat (hesseSicDensity 5).mat)
              (Mat3.add (Mat3.add (hesseSicDensity 6).mat (hesseSicDensity 7).mat)
                        (hesseSicDensity 8).mat))

/-- **Theorem W6a (Welch Saturation & Complex-vs-Real Gerzon Separation)**:
    The `9` Hesse SIC-POVM vectors over `Z[ω]` all have squared norm `2`, pairwise inner-product
    squared norm `1`, strictly saturate the `d = 3, M = 9` Welch bound (`3*(9-1)*1 = (9-3)*2²`),
    and exceed the `d = 3` real Gerzon ceiling `6 < 9`. -/
theorem hesse_sic_povm_equiangular_welch :
    (∀ k : Fin 9, Vec3.inner (hesseSicVec k) (hesseSicVec k) = EInt.ofInt 2) ∧
    (∀ i j : Fin 9, i ≠ j → EInt.normSq (Vec3.inner (hesseSicVec i) (hesseSicVec j)) = 1) ∧
    3 * (9 - 1) * 1 = (9 - 3) * (2 * 2) ∧
    3 * (3 + 1) / 2 < 9 := by
  have hPair : allFin9 (fun i => allFin9 (fun j =>
      if i != j then
        EInt.normSq (Vec3.inner (hesseSicVec i) (hesseSicVec j)) == 1
      else true)) = true := by
    decide
  refine ⟨hesseSicVec_norm_ok, ?_, by decide, by decide⟩
  intro i j hij
  have hij_b := allFin9_sound _ (allFin9_sound _ hPair i) j
  have hne_b : (i != j) = true := bne_iff_ne.mpr hij
  rw [hne_b] at hij_b
  exact eq_of_beq hij_b

/-- **Theorem W6b (SIC-POVM Tight Frame Resolution of Identity)**:
    `∑_{k=0}^8 |v_k⟩⟨v_k| = 6 I_3`, i.e., `{(1/6) |v_k⟩⟨v_k|}` forms a complete qutrit POVM. -/
theorem hesse_sic_povm_resolution_of_identity :
    hesseProjectorSum = Mat3.scaleInt 6 Mat3.identity := by
  decide

/-- **Theorem W6c (All 9 Hesse SIC-POVM States Are Strictly Wigner-Negative)**:
    Every state in the `9`-element Hesse SIC-POVM attains Wigner value `-1/3 < 0` on `Z_3 × Z_3`,
    placing the entire complex Gerzon-saturating frame strictly outside the stabilizer polytope. -/
theorem hesse_sic_all_9_wigner_negative :
    ∀ k : Fin 9, ∃ q p : Fin 3,
      ERat.exactReal (wignerDensity (hesseSicDensity k) q p) (-1) 3 ∧
      (wignerDensity (hesseSicDensity k) q p).isNonneg = false := by
  have hCheck : allFin9 (fun k => existsFin3 (fun q => existsFin3 (fun p =>
      let w := wignerDensity (hesseSicDensity k) q p
      (w.num.b == 0) && (w.num.a * 3 == (-1 : Int) * w.den) && !w.isNonneg))) = true := by
    decide
  intro k
  obtain ⟨q, hq⟩ := existsFin3_sound _ (allFin9_sound _ hCheck k)
  obtain ⟨p, hp⟩ := existsFin3_sound _ hq
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
  exact ⟨q, p, ⟨hp.1.1, hp.1.2⟩, hp.2⟩

end Qua.WignerMagicTheory
