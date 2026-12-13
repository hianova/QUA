/-
  QUA Pure-Init Lean 4.36.0 Certificate — Fermionic Magic & Non-Gaussianity Theory
  (`zero Mathlib`, `zero sorry`, `zero axiom`, `zero native_decide`, `zero set_option`)
  =====================================================================================
  Extends `Flow.ParityCAR`, `Qua.WignerMagicTheory`, and `Info.SuperposOrthML` from
  discrete qutrit Wigner / Clifford magic to fermionic Majorana anticommutation algebras:
    1. Exact Gaussian integers `Z[i]` (`GIntF`) and Majorana Clifford operators
       `majEven`, `majOdd`, `majOp` layered on `Flow.ParityCAR.{cAnnih, cCreate}`,
       proving `majorana_even_sq_id`, `majorana_odd_sq_id`, and `majorana_anticomm`
       directly from the CAR anticommutation laws.
    2. Free-fermion Gaussian manifold vs. quartic Hubbard interaction (`U n_↑ n_↓`):
       quadratic parity & particle-number conservation, linear orthogonal additivity
       (`Info.SuperposOrthML.linear_orth_composition_additive`), and 2-mode parity-even
       embedding into the 4-spin-orbital half-filled Hubbard dimer `|ψ(a, b)⟩`.
    3. Exact quartic cumulant `κ4 = (b^2 - a^2) / (4(a^2 + b^2))` (`κ4 < 0` for
       repulsive `U > 0`), non-Gaussianity residual `wick4Sq a b = (a^2 - b^2)^2`,
       `gaussian_stabilizer_wick_zero`, `hubbard_dimer_nongaussian_iff_interacting`,
       exact `(t = 1, U = 3) => (a, b) = (2, 1), E_0 = -1` witness, and universal
       non-Gaussian energy gap `E_0 < E_HF` for all `t > 0, U > 0`.
-/
import Flow.ParityCAR
import Qua.WignerMagicTheory
import Info.SuperposOrthML

namespace Qua.FermionicMagicTheory

open Flow.ParityCAR
open Info.SuperposOrthML
open Qua.WignerMagicTheory

/-! ## Section 1: Exact Gaussian Integers `Z[i]` & Majorana Clifford Algebra on `FockState n` -/

/-- Exact Gaussian integer `re + i * im` in `Z[i]`. -/
structure GIntF where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GIntF

def zero : GIntF := ⟨0, 0⟩
def one : GIntF := ⟨1, 0⟩
def iUnit : GIntF := ⟨0, 1⟩

def ofInt (k : Int) : GIntF := ⟨k, 0⟩
def add (x y : GIntF) : GIntF := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : GIntF) : GIntF := ⟨x.re - y.re, x.im - y.im⟩
def neg (x : GIntF) : GIntF := ⟨-x.re, -x.im⟩
def scale (k : Int) (x : GIntF) : GIntF := ⟨k * x.re, k * x.im⟩
def mulI (x : GIntF) : GIntF := ⟨-x.im, x.re⟩
def conj (x : GIntF) : GIntF := ⟨x.re, -x.im⟩
def mul (x y : GIntF) : GIntF := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def normSq (x : GIntF) : Int := x.re * x.re + x.im * x.im

theorem ext {x y : GIntF} (hr : x.re = y.re) (hi : x.im = y.im) : x = y := by
  rcases x with ⟨xr, xi⟩; rcases y with ⟨yr, yi⟩
  dsimp only at hr hi; subst hr; subst hi; rfl

theorem mulI_mulI (x : GIntF) : mulI (mulI x) = neg x := by
  rcases x with ⟨r, i⟩
  simp only [mulI, neg]

theorem scale_add (k : Int) (x y : GIntF) : scale k (add x y) = add (scale k x) (scale k y) := by
  rcases x with ⟨xr, xi⟩; rcases y with ⟨yr, yi⟩
  simp only [scale, add]; grind

theorem scale_sub (k : Int) (x y : GIntF) : scale k (sub x y) = sub (scale k x) (scale k y) := by
  rcases x with ⟨xr, xi⟩; rcases y with ⟨yr, yi⟩
  simp only [scale, sub]; grind

theorem scale_mulI (k : Int) (x : GIntF) : scale k (mulI x) = mulI (scale k x) := by
  rcases x with ⟨r, i⟩
  simp only [scale, mulI]; grind

theorem scale_zero (k : Int) : scale k zero = zero := by
  simp only [scale, zero, Int.mul_zero]

theorem mulI_zero : mulI zero = zero := by
  simp only [mulI, zero, Int.neg_zero]

end GIntF

instance : Add GIntF := ⟨GIntF.add⟩
instance : Zero GIntF := ⟨GIntF.zero⟩
instance : OfNat GIntF 0 := ⟨GIntF.zero⟩

private theorem gintf_zero_eq : (0 : GIntF) = GIntF.zero := rfl
private theorem gintf_add_eq (x y : GIntF) : x + y = GIntF.add x y := rfl
private theorem gintf_zero_re : (0 : GIntF).re = 0 := rfl
private theorem gintf_zero_im : (0 : GIntF).im = 0 := rfl

/-- Fock-space state vector with exact Gaussian-integer amplitudes `FockState n → Z[i]`. -/
abbrev FockVecG (n : Nat) : Type := FockState n → GIntF

def reVec {n : Nat} (ψ : FockVecG n) : FockVec n := fun s => (ψ s).re
def imVec {n : Nat} (ψ : FockVecG n) : FockVec n := fun s => (ψ s).im

/-- Fermionic annihilation operator lifted to `FockVecG n` via `Flow.ParityCAR.cAnnih`. -/
def cAnnihG {n : Nat} (k : Fin n) (ψ : FockVecG n) : FockVecG n :=
  fun s => ⟨cAnnih k (reVec ψ) s, cAnnih k (imVec ψ) s⟩

/-- Fermionic creation operator lifted to `FockVecG n` via `Flow.ParityCAR.cCreate`. -/
def cCreateG {n : Nat} (k : Fin n) (ψ : FockVecG n) : FockVecG n :=
  fun s => ⟨cCreate k (reVec ψ) s, cCreate k (imVec ψ) s⟩

theorem cAnnihG_eq_if {n : Nat} (k : Fin n) (ψ : FockVecG n) (s : FockState n) :
    cAnnihG k ψ s = if s k = true then 0 else GIntF.scale (jwSign s k) (ψ (toggleBit s k)) := by
  unfold cAnnihG cAnnih reVec imVec GIntF.scale
  cases hsk : s k <;> rfl

theorem cCreateG_eq_if {n : Nat} (k : Fin n) (ψ : FockVecG n) (s : FockState n) :
    cCreateG k ψ s = if s k = false then 0 else GIntF.scale (jwSign s k) (ψ (toggleBit s k)) := by
  unfold cCreateG cCreate reVec imVec GIntF.scale
  cases hsk : s k <;> rfl

theorem pauli_exclusion_annihG {n : Nat} (k : Fin n) (ψ : FockVecG n) (s : FockState n) :
    cAnnihG k (cAnnihG k ψ) s = 0 := by
  apply GIntF.ext
  · exact pauli_exclusion_annih k (reVec ψ) s
  · exact pauli_exclusion_annih k (imVec ψ) s

theorem pauli_exclusion_createG {n : Nat} (k : Fin n) (ψ : FockVecG n) (s : FockState n) :
    cCreateG k (cCreateG k ψ) s = 0 := by
  apply GIntF.ext
  · exact pauli_exclusion_create k (reVec ψ) s
  · exact pauli_exclusion_create k (imVec ψ) s

theorem car_annihG_anticomm {n : Nat} (j k : Fin n) (ψ : FockVecG n) (s : FockState n) :
    cAnnihG j (cAnnihG k ψ) s + cAnnihG k (cAnnihG j ψ) s = 0 := by
  apply GIntF.ext
  · exact car_annih_anticomm j k (reVec ψ) s
  · exact car_annih_anticomm j k (imVec ψ) s

theorem car_createG_anticomm {n : Nat} (j k : Fin n) (ψ : FockVecG n) (s : FockState n) :
    cCreateG j (cCreateG k ψ) s + cCreateG k (cCreateG j ψ) s = 0 := by
  apply GIntF.ext
  · exact car_create_anticomm j k (reVec ψ) s
  · exact car_create_anticomm j k (imVec ψ) s

theorem car_canonicalG_anticomm {n : Nat} (j k : Fin n) (ψ : FockVecG n) (s : FockState n) :
    cAnnihG j (cCreateG k ψ) s + cCreateG k (cAnnihG j ψ) s = if j = k then ψ s else 0 := by
  by_cases hjk : j = k
  · simp only [hjk, ↓reduceIte]
    apply GIntF.ext
    · have hr := car_canonical_anticomm k k (reVec ψ) s
      simp only [↓reduceIte] at hr
      exact hr
    · have hi := car_canonical_anticomm k k (imVec ψ) s
      simp only [↓reduceIte] at hi
      exact hi
  · simp only [hjk, ↓reduceIte]
    apply GIntF.ext
    · have hr := car_canonical_anticomm j k (reVec ψ) s
      simp only [hjk, ↓reduceIte] at hr
      exact hr
    · have hi := car_canonical_anticomm j k (imVec ψ) s
      simp only [hjk, ↓reduceIte] at hi
      exact hi

theorem cAnnihG_add {n : Nat} (k : Fin n) (φ1 φ2 : FockVecG n) (s : FockState n) :
    cAnnihG k (fun t => GIntF.add (φ1 t) (φ2 t)) s = GIntF.add (cAnnihG k φ1 s) (cAnnihG k φ2 s) := by
  simp only [cAnnihG_eq_if]
  cases s k
  · exact GIntF.scale_add _ _ _
  · rfl

theorem cAnnihG_sub {n : Nat} (k : Fin n) (φ1 φ2 : FockVecG n) (s : FockState n) :
    cAnnihG k (fun t => GIntF.sub (φ1 t) (φ2 t)) s = GIntF.sub (cAnnihG k φ1 s) (cAnnihG k φ2 s) := by
  simp only [cAnnihG_eq_if]
  cases s k
  · exact GIntF.scale_sub _ _ _
  · rfl

theorem cAnnihG_mulI {n : Nat} (k : Fin n) (φ : FockVecG n) (s : FockState n) :
    cAnnihG k (fun t => GIntF.mulI (φ t)) s = GIntF.mulI (cAnnihG k φ s) := by
  simp only [cAnnihG_eq_if]
  cases s k
  · exact GIntF.scale_mulI _ _
  · simp [gintf_zero_eq, GIntF.mulI_zero]

theorem cCreateG_add {n : Nat} (k : Fin n) (φ1 φ2 : FockVecG n) (s : FockState n) :
    cCreateG k (fun t => GIntF.add (φ1 t) (φ2 t)) s = GIntF.add (cCreateG k φ1 s) (cCreateG k φ2 s) := by
  simp only [cCreateG_eq_if]
  cases s k
  · rfl
  · exact GIntF.scale_add _ _ _

theorem cCreateG_sub {n : Nat} (k : Fin n) (φ1 φ2 : FockVecG n) (s : FockState n) :
    cCreateG k (fun t => GIntF.sub (φ1 t) (φ2 t)) s = GIntF.sub (cCreateG k φ1 s) (cCreateG k φ2 s) := by
  simp only [cCreateG_eq_if]
  cases s k
  · rfl
  · exact GIntF.scale_sub _ _ _

theorem cCreateG_mulI {n : Nat} (k : Fin n) (φ : FockVecG n) (s : FockState n) :
    cCreateG k (fun t => GIntF.mulI (φ t)) s = GIntF.mulI (cCreateG k φ s) := by
  simp only [cCreateG_eq_if]
  cases s k
  · simp [gintf_zero_eq, GIntF.mulI_zero]
  · exact GIntF.scale_mulI _ _

/-- Even Majorana operator `γ_{2k} = c_k† + c_k`. -/
def majEven {n : Nat} (k : Fin n) (ψ : FockVecG n) : FockVecG n :=
  fun s => GIntF.add (cCreateG k ψ s) (cAnnihG k ψ s)

/-- Odd Majorana operator `γ_{2k+1} = i (c_k† - c_k)`. -/
def majOdd {n : Nat} (k : Fin n) (ψ : FockVecG n) : FockVecG n :=
  fun s => GIntF.mulI (GIntF.sub (cCreateG k ψ s) (cAnnihG k ψ s))

/-- Unified Majorana operator `γ_a` for `a ∈ Fin (2 * n)`. -/
def majOp {n : Nat} (a : Fin (2 * n)) (ψ : FockVecG n) : FockVecG n :=
  if _ : a.val % 2 = 0 then
    majEven ⟨a.val / 2, by omega⟩ ψ
  else
    majOdd ⟨a.val / 2, by omega⟩ ψ

/-- **Theorem F1a**: Even Majorana operator squares to identity (`γ_{2k}^2 = I`). -/
theorem majorana_even_sq_id {n : Nat} (k : Fin n) (ψ : FockVecG n) (s : FockState n) :
    majEven k (majEven k ψ) s = ψ s := by
  unfold majEven
  rw [cCreateG_add, cAnnihG_add]
  have hcc : cCreateG k (cCreateG k ψ) s = 0 := pauli_exclusion_createG k ψ s
  have haa : cAnnihG k (cAnnihG k ψ) s = 0 := pauli_exclusion_annihG k ψ s
  have hcar := car_canonicalG_anticomm k k ψ s
  simp only [↓reduceIte, gintf_add_eq] at hcar
  rcases hcc_eq : cCreateG k (cCreateG k ψ) s with ⟨ccr, cci⟩
  rcases haa_eq : cAnnihG k (cAnnihG k ψ) s with ⟨aar, aai⟩
  rcases hca_eq : cCreateG k (cAnnihG k ψ) s with ⟨car, cai⟩
  rcases hac_eq : cAnnihG k (cCreateG k ψ) s with ⟨acr, aci⟩
  rw [hcc_eq] at hcc; rw [haa_eq] at haa
  rw [hac_eq, hca_eq] at hcar
  have hccr : ccr = 0 := by simpa [gintf_zero_re] using congrArg GIntF.re hcc
  have hcci : cci = 0 := by simpa [gintf_zero_im] using congrArg GIntF.im hcc
  have haar : aar = 0 := by simpa [gintf_zero_re] using congrArg GIntF.re haa
  have haai : aai = 0 := by simpa [gintf_zero_im] using congrArg GIntF.im haa
  have hsumr : acr + car = (ψ s).re := congrArg GIntF.re hcar
  have hsumi : aci + cai = (ψ s).im := congrArg GIntF.im hcar
  apply GIntF.ext <;> simp [GIntF.add] <;> omega

/-- **Theorem F1b**: Odd Majorana operator squares to identity (`γ_{2k+1}^2 = I`). -/
theorem majorana_odd_sq_id {n : Nat} (k : Fin n) (ψ : FockVecG n) (s : FockState n) :
    majOdd k (majOdd k ψ) s = ψ s := by
  unfold majOdd
  rw [cCreateG_mulI, cAnnihG_mulI, cCreateG_sub, cAnnihG_sub]
  have hcc : cCreateG k (cCreateG k ψ) s = 0 := pauli_exclusion_createG k ψ s
  have haa : cAnnihG k (cAnnihG k ψ) s = 0 := pauli_exclusion_annihG k ψ s
  have hcar := car_canonicalG_anticomm k k ψ s
  simp only [↓reduceIte, gintf_add_eq] at hcar
  rcases hcc_eq : cCreateG k (cCreateG k ψ) s with ⟨ccr, cci⟩
  rcases haa_eq : cAnnihG k (cAnnihG k ψ) s with ⟨aar, aai⟩
  rcases hca_eq : cCreateG k (cAnnihG k ψ) s with ⟨car, cai⟩
  rcases hac_eq : cAnnihG k (cCreateG k ψ) s with ⟨acr, aci⟩
  rw [hcc_eq] at hcc; rw [haa_eq] at haa
  rw [hac_eq, hca_eq] at hcar
  have hccr : ccr = 0 := by simpa [gintf_zero_re] using congrArg GIntF.re hcc
  have hcci : cci = 0 := by simpa [gintf_zero_im] using congrArg GIntF.im hcc
  have haar : aar = 0 := by simpa [gintf_zero_re] using congrArg GIntF.re haa
  have haai : aai = 0 := by simpa [gintf_zero_im] using congrArg GIntF.im haa
  have hsumr : acr + car = (ψ s).re := congrArg GIntF.re hcar
  have hsumi : aci + cai = (ψ s).im := congrArg GIntF.im hcar
  apply GIntF.ext <;> simp [GIntF.mulI, GIntF.sub] <;> omega

private theorem majEven_majOdd_same_anticomm {n : Nat} (k : Fin n) (ψ : FockVecG n) (s : FockState n) :
    majEven k (majOdd k ψ) s + majOdd k (majEven k ψ) s = 0 := by
  unfold majEven majOdd
  rw [cCreateG_mulI, cAnnihG_mulI, cCreateG_sub, cAnnihG_sub, cCreateG_add, cAnnihG_add]
  have hcc : cCreateG k (cCreateG k ψ) s = 0 := pauli_exclusion_createG k ψ s
  have haa : cAnnihG k (cAnnihG k ψ) s = 0 := pauli_exclusion_annihG k ψ s
  rcases hcc_eq : cCreateG k (cCreateG k ψ) s with ⟨ccr, cci⟩
  rcases haa_eq : cAnnihG k (cAnnihG k ψ) s with ⟨aar, aai⟩
  rcases hca_eq : cCreateG k (cAnnihG k ψ) s with ⟨car, cai⟩
  rcases hac_eq : cAnnihG k (cCreateG k ψ) s with ⟨acr, aci⟩
  rw [hcc_eq] at hcc; rw [haa_eq] at haa
  have hccr : ccr = 0 := by simpa [gintf_zero_re] using congrArg GIntF.re hcc
  have hcci : cci = 0 := by simpa [gintf_zero_im] using congrArg GIntF.im hcc
  have haar : aar = 0 := by simpa [gintf_zero_re] using congrArg GIntF.re haa
  have haai : aai = 0 := by simpa [gintf_zero_im] using congrArg GIntF.im haa
  rw [gintf_add_eq, gintf_zero_eq]
  apply GIntF.ext <;> simp [GIntF.add, GIntF.sub, GIntF.mulI, GIntF.zero] <;> omega

private theorem majEven_majEven_diff_anticomm {n : Nat} {j k : Fin n} (hjk : j ≠ k)
    (ψ : FockVecG n) (s : FockState n) :
    majEven j (majEven k ψ) s + majEven k (majEven j ψ) s = 0 := by
  unfold majEven
  rw [cCreateG_add, cAnnihG_add, cCreateG_add, cAnnihG_add]
  have hcc := car_createG_anticomm j k ψ s
  have haa := car_annihG_anticomm j k ψ s
  have hca := car_canonicalG_anticomm k j ψ s
  have hac := car_canonicalG_anticomm j k ψ s
  have hkj : k ≠ j := fun h => hjk h.symm
  simp only [hjk, hkj, ↓reduceIte, gintf_add_eq, gintf_zero_eq] at hca hac hcc haa
  rcases hcc1 : cCreateG j (cCreateG k ψ) s with ⟨cc1r, cc1i⟩
  rcases hcc2 : cCreateG k (cCreateG j ψ) s with ⟨cc2r, cc2i⟩
  rcases haa1 : cAnnihG j (cAnnihG k ψ) s with ⟨aa1r, aa1i⟩
  rcases haa2 : cAnnihG k (cAnnihG j ψ) s with ⟨aa2r, aa2i⟩
  rcases hca1 : cCreateG j (cAnnihG k ψ) s with ⟨ca1r, ca1i⟩
  rcases hca2 : cAnnihG k (cCreateG j ψ) s with ⟨ac2r, ac2i⟩
  rcases hac1 : cAnnihG j (cCreateG k ψ) s with ⟨ac1r, ac1i⟩
  rcases hac2 : cCreateG k (cAnnihG j ψ) s with ⟨ca2r, ca2i⟩
  rw [hcc1, hcc2] at hcc; rw [haa1, haa2] at haa
  rw [hca2, hca1] at hca; rw [hac1, hac2] at hac
  have r1 : cc1r + cc2r = 0 := congrArg GIntF.re hcc
  have i1 : cc1i + cc2i = 0 := congrArg GIntF.im hcc
  have r2 : aa1r + aa2r = 0 := congrArg GIntF.re haa
  have i2 : aa1i + aa2i = 0 := congrArg GIntF.im haa
  have r3 : ac2r + ca1r = 0 := congrArg GIntF.re hca
  have i3 : ac2i + ca1i = 0 := congrArg GIntF.im hca
  have r4 : ac1r + ca2r = 0 := congrArg GIntF.re hac
  have i4 : ac1i + ca2i = 0 := congrArg GIntF.im hac
  rw [gintf_add_eq, gintf_zero_eq]
  apply GIntF.ext <;> simp [GIntF.add, GIntF.zero] <;> omega

private theorem majEven_majOdd_diff_anticomm {n : Nat} {j k : Fin n} (hjk : j ≠ k)
    (ψ : FockVecG n) (s : FockState n) :
    majEven j (majOdd k ψ) s + majOdd k (majEven j ψ) s = 0 := by
  unfold majEven majOdd
  rw [cCreateG_mulI, cAnnihG_mulI, cCreateG_sub, cAnnihG_sub, cCreateG_add, cAnnihG_add]
  have hcc := car_createG_anticomm j k ψ s
  have haa := car_annihG_anticomm j k ψ s
  have hca := car_canonicalG_anticomm k j ψ s
  have hac := car_canonicalG_anticomm j k ψ s
  have hkj : k ≠ j := fun h => hjk h.symm
  simp only [hjk, hkj, ↓reduceIte, gintf_add_eq, gintf_zero_eq] at hca hac hcc haa
  rcases hcc1 : cCreateG j (cCreateG k ψ) s with ⟨cc1r, cc1i⟩
  rcases hcc2 : cCreateG k (cCreateG j ψ) s with ⟨cc2r, cc2i⟩
  rcases haa1 : cAnnihG j (cAnnihG k ψ) s with ⟨aa1r, aa1i⟩
  rcases haa2 : cAnnihG k (cAnnihG j ψ) s with ⟨aa2r, aa2i⟩
  rcases hca1 : cCreateG j (cAnnihG k ψ) s with ⟨ca1r, ca1i⟩
  rcases hca2 : cAnnihG k (cCreateG j ψ) s with ⟨ac2r, ac2i⟩
  rcases hac1 : cAnnihG j (cCreateG k ψ) s with ⟨ac1r, ac1i⟩
  rcases hac2 : cCreateG k (cAnnihG j ψ) s with ⟨ca2r, ca2i⟩
  rw [hcc1, hcc2] at hcc; rw [haa1, haa2] at haa
  rw [hca2, hca1] at hca; rw [hac1, hac2] at hac
  have r1 : cc1r + cc2r = 0 := congrArg GIntF.re hcc
  have i1 : cc1i + cc2i = 0 := congrArg GIntF.im hcc
  have r2 : aa1r + aa2r = 0 := congrArg GIntF.re haa
  have i2 : aa1i + aa2i = 0 := congrArg GIntF.im haa
  have r3 : ac2r + ca1r = 0 := congrArg GIntF.re hca
  have i3 : ac2i + ca1i = 0 := congrArg GIntF.im hca
  have r4 : ac1r + ca2r = 0 := congrArg GIntF.re hac
  have i4 : ac1i + ca2i = 0 := congrArg GIntF.im hac
  rw [gintf_add_eq, gintf_zero_eq]
  apply GIntF.ext <;> simp [GIntF.add, GIntF.sub, GIntF.mulI, GIntF.zero] <;> omega

private theorem majOdd_majOdd_diff_anticomm {n : Nat} {j k : Fin n} (hjk : j ≠ k)
    (ψ : FockVecG n) (s : FockState n) :
    majOdd j (majOdd k ψ) s + majOdd k (majOdd j ψ) s = 0 := by
  unfold majOdd
  rw [cCreateG_mulI, cAnnihG_mulI, cCreateG_sub, cAnnihG_sub,
      cCreateG_mulI, cAnnihG_mulI, cCreateG_sub, cAnnihG_sub]
  have hcc := car_createG_anticomm j k ψ s
  have haa := car_annihG_anticomm j k ψ s
  have hca := car_canonicalG_anticomm k j ψ s
  have hac := car_canonicalG_anticomm j k ψ s
  have hkj : k ≠ j := fun h => hjk h.symm
  simp only [hjk, hkj, ↓reduceIte, gintf_add_eq, gintf_zero_eq] at hca hac hcc haa
  rcases hcc1 : cCreateG j (cCreateG k ψ) s with ⟨cc1r, cc1i⟩
  rcases hcc2 : cCreateG k (cCreateG j ψ) s with ⟨cc2r, cc2i⟩
  rcases haa1 : cAnnihG j (cAnnihG k ψ) s with ⟨aa1r, aa1i⟩
  rcases haa2 : cAnnihG k (cAnnihG j ψ) s with ⟨aa2r, aa2i⟩
  rcases hca1 : cCreateG j (cAnnihG k ψ) s with ⟨ca1r, ca1i⟩
  rcases hca2 : cAnnihG k (cCreateG j ψ) s with ⟨ac2r, ac2i⟩
  rcases hac1 : cAnnihG j (cCreateG k ψ) s with ⟨ac1r, ac1i⟩
  rcases hac2 : cCreateG k (cAnnihG j ψ) s with ⟨ca2r, ca2i⟩
  rw [hcc1, hcc2] at hcc; rw [haa1, haa2] at haa
  rw [hca2, hca1] at hca; rw [hac1, hac2] at hac
  have r1 : cc1r + cc2r = 0 := congrArg GIntF.re hcc
  have i1 : cc1i + cc2i = 0 := congrArg GIntF.im hcc
  have r2 : aa1r + aa2r = 0 := congrArg GIntF.re haa
  have i2 : aa1i + aa2i = 0 := congrArg GIntF.im haa
  have r3 : ac2r + ca1r = 0 := congrArg GIntF.re hca
  have i3 : ac2i + ca1i = 0 := congrArg GIntF.im hca
  have r4 : ac1r + ca2r = 0 := congrArg GIntF.re hac
  have i4 : ac1i + ca2i = 0 := congrArg GIntF.im hac
  rw [gintf_add_eq, gintf_zero_eq]
  apply GIntF.ext <;> simp [GIntF.add, GIntF.sub, GIntF.mulI, GIntF.zero] <;> omega

private theorem gintf_add_comm (x y : GIntF) : x + y = y + x := by
  rcases x with ⟨xr, xi⟩; rcases y with ⟨yr, yi⟩
  rw [gintf_add_eq, gintf_add_eq]
  apply GIntF.ext <;> simp [GIntF.add] <;> omega

/-- **Theorem F1c**: Distinct Majorana operators strictly anticommute (`{γ_a, γ_b} = 0` for `a ≠ b`). -/
theorem majorana_anticomm {n : Nat} (a b : Fin (2 * n)) (hab : a ≠ b)
    (ψ : FockVecG n) (s : FockState n) :
    majOp a (majOp b ψ) s + majOp b (majOp a ψ) s = 0 := by
  let j : Fin n := ⟨a.val / 2, by omega⟩
  let k : Fin n := ⟨b.val / 2, by omega⟩
  have hmod : a.val % 2 ≠ b.val % 2 ∨ j ≠ k := by
    by_cases hm : a.val % 2 = b.val % 2
    · right
      intro hjk
      have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val hjk
      have hval : a.val = b.val := by omega
      exact hab (Fin.ext hval)
    · exact Or.inl hm
  unfold majOp
  by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0
  · simp only [ha, hb, ↓reduceDIte]
    have hjk : j ≠ k := by
      rcases hmod with hm | hne
      · omega
      · exact hne
    exact majEven_majEven_diff_anticomm hjk ψ s
  · simp only [ha, hb, ↓reduceDIte]
    by_cases hjk : j = k
    · have h1 := majEven_majOdd_same_anticomm j ψ s
      change majEven j (majOdd k ψ) s + majOdd k (majEven j ψ) s = 0
      rw [← hjk]
      exact h1
    · exact majEven_majOdd_diff_anticomm hjk ψ s
  · simp only [ha, hb, ↓reduceDIte]
    rw [gintf_add_comm]
    by_cases hjk : k = j
    · have h1 := majEven_majOdd_same_anticomm k ψ s
      change majEven k (majOdd j ψ) s + majOdd j (majEven k ψ) s = 0
      rw [← hjk]
      exact h1
    · exact majEven_majOdd_diff_anticomm hjk ψ s
  · simp only [ha, hb, ↓reduceDIte]
    have ha1 : a.val % 2 = 1 := by omega
    have hb1 : b.val % 2 = 1 := by omega
    have hjk : j ≠ k := by
      rcases hmod with hm | hne
      · omega
      · exact hne
    exact majOdd_majOdd_diff_anticomm hjk ψ s

/-! ## Section 2: Fermionic Parity, Gaussian Manifold Additivity & Hubbard Dimer -/

def popcountPrefix {n : Nat} (s : FockState n) : Nat → Nat
  | 0 => 0
  | m + 1 => popcountPrefix s m + if h : m < n then (if s ⟨m, h⟩ then 1 else 0) else 0

def particleCount {n : Nat} (s : FockState n) : Nat :=
  popcountPrefix s n

def fermionParity {n : Nat} (s : FockState n) : Int :=
  if particleCount s % 2 = 0 then 1 else -1

private theorem popcountPrefix_toggle_ge {n : Nat} (s : FockState n) (k : Fin n) (m : Nat)
    (hm : m ≤ k.val) : popcountPrefix (toggleBit s k) m = popcountPrefix s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm1 : m ≤ k.val := by omega
    unfold popcountPrefix
    rw [ih hm1]
    by_cases hmn : m < n
    · have hlt : m < k.val := hm
      have hne : (⟨m, hmn⟩ : Fin n) ≠ k := by
        intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
      simp [hmn, toggleBit_ne s hne]
    · simp [hmn]

private theorem popcountPrefix_toggle_lt {n : Nat} (s : FockState n) (k : Fin n) (m : Nat)
    (hm : k.val < m) :
    (popcountPrefix (toggleBit s k) m : Int) =
      (popcountPrefix s m : Int) + if s k then -1 else 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    unfold popcountPrefix
    by_cases hkm : k.val = m
    · have hklt : m < n := by have := k.isLt; omega
      have hidx : (⟨m, hklt⟩ : Fin n) = k := Fin.ext hkm.symm
      have hpre := popcountPrefix_toggle_ge s k m (by omega)
      simp only [hklt, ↓reduceDIte, hidx, toggleBit_at, hpre]
      cases s k <;> simp <;> omega
    · have hltm : k.val < m := by omega
      have ih_m := ih hltm
      by_cases hmn : m < n
      · have hne : (⟨m, hmn⟩ : Fin n) ≠ k := by
          intro heq; exact hkm (congrArg Fin.val heq).symm
        simp only [hmn, ↓reduceDIte, toggleBit_ne s hne, Int.natCast_add]
        cases s ⟨m, hmn⟩ <;> simp <;> omega
      · simp only [hmn, ↓reduceDIte, Nat.add_zero]
        exact ih_m

theorem particleCount_toggle {n : Nat} (s : FockState n) (k : Fin n) :
    (particleCount (toggleBit s k) : Int) =
      (particleCount s : Int) + if s k then -1 else 1 :=
  popcountPrefix_toggle_lt s k n k.isLt

theorem fermionParity_toggle {n : Nat} (s : FockState n) (k : Fin n) :
    fermionParity (toggleBit s k) = -fermionParity s := by
  unfold fermionParity
  have hpc := particleCount_toggle s k
  cases hsk : s k <;> simp only [hsk, ↓reduceIte] at hpc <;>
    by_cases hev : particleCount s % 2 = 0
  · have hmod : particleCount (toggleBit s k) % 2 = 1 := by omega
    simp [hev, hmod]
  · have hmod : particleCount (toggleBit s k) % 2 = 0 := by omega
    simp [hev, hmod]
  · have hmod : particleCount (toggleBit s k) % 2 = 1 := by omega
    simp [hev, hmod]
  · have hmod : particleCount (toggleBit s k) % 2 = 0 := by omega
    simp [hev, hmod]

/-- Quadratic hopping/number operator `c_j† c_k`. -/
def quadOp {n : Nat} (j k : Fin n) (ψ : FockVecG n) : FockVecG n :=
  cCreateG j (cAnnihG k ψ)

/-- Parity-sector predicate: `ψ` is supported strictly on states with parity `p ∈ {1, -1}`. -/
def InParitySector {n : Nat} (p : Int) (ψ : FockVecG n) : Prop :=
  ∀ s : FockState n, fermionParity s ≠ p → ψ s = 0

/-- Particle-number-sector predicate: `ψ` is supported strictly on `N`-fermion states. -/
def InParticleSector {n : Nat} (N : Nat) (ψ : FockVecG n) : Prop :=
  ∀ s : FockState n, particleCount s ≠ N → ψ s = 0

theorem majOp_flips_parity {n : Nat} (a : Fin (2 * n)) (p : Int) (ψ : FockVecG n)
    (hψ : InParitySector p ψ) : InParitySector (-p) (majOp a ψ) := by
  intro s hs
  let k : Fin n := ⟨a.val / 2, by omega⟩
  have hpar_t : fermionParity (toggleBit s k) = -fermionParity s := fermionParity_toggle s k
  have hne : fermionParity (toggleBit s k) ≠ p := by omega
  have h0 : ψ (toggleBit s k) = 0 := hψ (toggleBit s k) hne
  unfold majOp
  by_cases ha : a.val % 2 = 0
  · simp only [ha, ↓reduceDIte, majEven, cCreateG_eq_if, cAnnihG_eq_if]
    change GIntF.add _ _ = GIntF.zero
    rw [h0, gintf_zero_eq]
    cases s k <;> simp [GIntF.scale, GIntF.add, GIntF.zero]
  · simp only [ha, ↓reduceDIte, majOdd, cCreateG_eq_if, cAnnihG_eq_if]
    change GIntF.mulI (GIntF.sub _ _) = GIntF.zero
    rw [h0, gintf_zero_eq]
    cases s k <;> simp [GIntF.scale, GIntF.sub, GIntF.mulI, GIntF.zero]

theorem quadOp_preserves_particle_and_parity {n : Nat} (j k : Fin n) (N : Nat) (p : Int)
    (ψ : FockVecG n) (hN : InParticleSector N ψ) (hP : InParitySector p ψ) :
    InParticleSector N (quadOp j k ψ) ∧ InParitySector p (quadOp j k ψ) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    unfold quadOp
    rw [cCreateG_eq_if]
    cases hsj : s j
    · rfl
    · rw [cAnnihG_eq_if]
      cases hsk : toggleBit s j k
      · have hpc1 := particleCount_toggle s j
        have hpc2 := particleCount_toggle (toggleBit s j) k
        simp only [hsj, ↓reduceIte] at hpc1
        simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hpc2
        have hne : particleCount (toggleBit (toggleBit s j) k) ≠ N := by omega
        rw [hN _ hne, gintf_zero_eq]
        simp [GIntF.scale_zero]
      · rw [gintf_zero_eq]; simp [GIntF.scale_zero]
  · intro s hs
    unfold quadOp
    rw [cCreateG_eq_if]
    cases hsj : s j
    · rfl
    · rw [cAnnihG_eq_if]
      cases hsk : toggleBit s j k
      · have hp1 := fermionParity_toggle s j
        have hp2 := fermionParity_toggle (toggleBit s j) k
        have hne : fermionParity (toggleBit (toggleBit s j) k) ≠ p := by omega
        rw [hP _ hne, gintf_zero_eq]
        simp [GIntF.scale_zero]
      · rw [gintf_zero_eq]; simp [GIntF.scale_zero]

/-- **Theorem F2**: Quadratic Gaussian operators (Majorana bilinears `γ_a γ_b` and hopping `c_j† c_k`)
    preserve fermion parity sectors, `c_j† c_k` preserves particle number `N`, and any linear
    orthogonal 4-mode single-particle transforms compose additively (`Info.SuperposOrthML`),
    in sharp contrast to nonlinear parity (`xor_not_additive_witness`). -/
theorem gaussian_quad_preserves_parity_and_additivity {n : Nat} (a b : Fin (2 * n)) (j k : Fin n)
    (N : Nat) (p : Int) (ψ : FockVecG n) (hN : InParticleSector N ψ) (hP : InParitySector p ψ)
    (f g : (Fin 4 → Int) → (Fin 4 → Int)) (hf : isAdditive f) (hg : isAdditive g) :
    InParitySector p (fun s => majOp a (majOp b ψ) s) ∧
    InParticleSector N (quadOp j k ψ) ∧
    InParitySector p (quadOp j k ψ) ∧
    isAdditive (fun x => g (f x)) ∧
    bitXor (1 + 0) (0 + 1) ≠ bitXor 1 0 + bitXor 0 1 := by
  have h1 : InParitySector (- -p) (fun s => majOp a (majOp b ψ) s) :=
    majOp_flips_parity a (-p) (majOp b ψ) (majOp_flips_parity b p ψ hP)
  have hpar : InParitySector p (fun s => majOp a (majOp b ψ) s) := by
    intro s hs
    exact h1 s (by omega)
  have hq := quadOp_preserves_particle_and_parity j k N p ψ hN hP
  exact ⟨hpar, hq.1, hq.2, linear_orth_composition_additive f g hf hg, xor_not_additive_witness⟩

/-! ## Section 3: 4-Spin-Orbital Hubbard Dimer, Quartic Cumulant `κ4` & Non-Gaussian Gap -/

/-- Decidable state equality on `FockState 4`. -/
def eqState4 (s t : FockState 4) : Bool :=
  (s 0 == t 0) && (s 1 == t 1) && (s 2 == t 2) && (s 3 == t 3)

theorem eqState4_iff (s t : FockState 4) : eqState4 s t = true ↔ s = t := by
  constructor
  · intro h
    unfold eqState4 at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    funext ⟨i, hi⟩
    match i with
    | 0 => exact h.1.1.1
    | 1 => exact h.1.1.2
    | 2 => exact h.1.2
    | 3 => exact h.2
    | _ + 4 => omega
  · intro h
    subst h
    unfold eqState4
    simp

/-- Spin-orbital basis states for the half-filled Hubbard dimer `(0↑, 0↓, 1↑, 1↓)`:
    covalent `|↑, ↓⟩`, `|↓, ↑⟩`, and ionic `|↑↓, 0⟩`, `|0, ↑↓⟩`. -/
def s_ud : FockState 4 := fun i => match i.val with | 0 => true | 1 => false | 2 => false | _ => true
def s_du : FockState 4 := fun i => match i.val with | 0 => false | 1 => true | 2 => true | _ => false
def s_20 : FockState 4 := fun i => match i.val with | 0 => true | 1 => true | 2 => false | _ => false
def s_02 : FockState 4 := fun i => match i.val with | 0 => false | 1 => false | 2 => true | _ => true

/-- Embedding the 2-mode parity-even subspace (`(F,F)` and `(T,T)` in `FockState 2`) into the
    half-filled singlet dimer states (`s_ud` covalent and `s_20` ionic). -/
def embed2ModeEvenToDimer (s2 : FockState 2) : FockState 4 :=
  if s2 0 == s2 1 then (if s2 0 then s_20 else s_ud) else (if s2 0 then s_du else s_02)

theorem embed2ModeEven_preserves_parity_even (s2 : FockState 2) :
    fermionParity s2 = 1 →
    fermionParity (embed2ModeEvenToDimer s2) = 1 ∧
    particleCount (embed2ModeEvenToDimer s2) = 2 ∧
    (embed2ModeEvenToDimer s2 = s_ud ∨ embed2ModeEvenToDimer s2 = s_20) := by
  intro hp
  have heq : s2 0 = s2 1 := by
    unfold fermionParity particleCount popcountPrefix at hp
    cases h0 : s2 0 <;> cases h1 : s2 1 <;> simp_all [popcountPrefix]
  unfold embed2ModeEvenToDimer
  cases h0 : s2 0
  · have h1 : s2 1 = false := by rw [← heq, h0]
    refine ⟨?_, ?_, ?_⟩ <;> simp [h1] <;> decide
  · have h1 : s2 1 = true := by rw [← heq, h0]
    refine ⟨?_, ?_, ?_⟩ <;> simp [h1] <;> decide

/-- Singlet state `|ψ(a, b)⟩ = a (|↑, ↓⟩ - |↓, ↑⟩) + b (|↑↓, 0⟩ + |0, ↑↓⟩)` on `FockState 4`. -/
def dimerSinglet (a b : Int) : FockVec 4 :=
  fun s =>
    if eqState4 s s_ud then a
    else if eqState4 s s_du then -a
    else if eqState4 s s_20 then b
    else if eqState4 s s_02 then b
    else 0

def dimerHopping (ψ : FockVec 4) : FockVec 4 :=
  fun s =>
    cCreate 0 (cAnnih 2 ψ) s + cCreate 2 (cAnnih 0 ψ) s +
    cCreate 1 (cAnnih 3 ψ) s + cCreate 3 (cAnnih 1 ψ) s

def dimerHubbardU (ψ : FockVec 4) : FockVec 4 :=
  fun s => numOp 0 (numOp 1 ψ) s + numOp 2 (numOp 3 ψ) s

def hubbardDimerHam (t U : Int) (ψ : FockVec 4) : FockVec 4 :=
  fun s => (-t) * dimerHopping ψ s + U * dimerHubbardU ψ s

private def allFock4 (p : FockState 4 → Bool) : Bool :=
  let b := [false, true]
  b.all fun b0 => b.all fun b1 => b.all fun b2 => b.all fun b3 =>
    p (fun i => match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3)

private theorem allFock4_sound (p : FockState 4 → Bool) (h : allFock4 p = true) :
    ∀ s : FockState 4, p s = true := by
  intro s
  have hs : s = (fun i => match i.val with | 0 => s 0 | 1 => s 1 | 2 => s 2 | _ => s 3) := by
    funext ⟨i, hi⟩
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => omega
  rw [hs]
  unfold allFock4 at h
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> cases h3 : s 3 <;>
    simp_all [List.all]

/-- **Theorem F3**: Exact action of the full 16-state Hubbard dimer Hamiltonian `H(t, U)`
    on the singlet family `|ψ(a, b)⟩` reduces identically to the 2×2 matrix `[[0, -2t], [-2t, U]]`. -/
theorem hubbardDimerHam_on_singlet (t U a b : Int) (s : FockState 4) :
    hubbardDimerHam t U (dimerSinglet a b) s = dimerSinglet (-2 * t * b) (-2 * t * a + U * b) s := by
  let e_ud : FockVec 4 := fun x => if eqState4 x s_ud then 1 else 0
  let e_du : FockVec 4 := fun x => if eqState4 x s_du then 1 else 0
  let e_20 : FockVec 4 := fun x => if eqState4 x s_20 then 1 else 0
  let e_02 : FockVec 4 := fun x => if eqState4 x s_02 then 1 else 0
  have hBasis : ∀ x : FockState 4,
      hubbardDimerHam 1 0 e_ud x = -e_20 x - e_02 x ∧
      hubbardDimerHam 1 0 e_du x = e_20 x + e_02 x ∧
      hubbardDimerHam 1 0 e_20 x = -e_ud x + e_du x ∧
      hubbardDimerHam 1 0 e_02 x = -e_ud x + e_du x ∧
      dimerHubbardU e_ud x = 0 ∧ dimerHubbardU e_du x = 0 ∧
      dimerHubbardU e_20 x = e_20 x ∧ dimerHubbardU e_02 x = e_02 x := by
    have hcheck : allFock4 (fun x =>
        (hubbardDimerHam 1 0 e_ud x == -e_20 x - e_02 x) &&
        (hubbardDimerHam 1 0 e_du x == e_20 x + e_02 x) &&
        (hubbardDimerHam 1 0 e_20 x == -e_ud x + e_du x) &&
        (hubbardDimerHam 1 0 e_02 x == -e_ud x + e_du x) &&
        (dimerHubbardU e_ud x == 0) && (dimerHubbardU e_du x == 0) &&
        (dimerHubbardU e_20 x == e_20 x) && (dimerHubbardU e_02 x == e_02 x)) = true := by
      decide
    intro x
    have hx := allFock4_sound _ hcheck x
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    exact ⟨hx.1.1.1.1.1.1.1, hx.1.1.1.1.1.1.2, hx.1.1.1.1.1.2, hx.1.1.1.1.2,
           hx.1.1.1.2, hx.1.1.2, hx.1.2, hx.2⟩
  have hDisj : ∀ x : FockState 4,
      ((eqState4 x s_ud = true → eqState4 x s_du = false ∧ eqState4 x s_20 = false ∧ eqState4 x s_02 = false) ∧
       (eqState4 x s_du = true → eqState4 x s_20 = false ∧ eqState4 x s_02 = false) ∧
       (eqState4 x s_20 = true → eqState4 x s_02 = false)) := by
    have hd : allFock4 (fun x =>
        (!eqState4 x s_ud || (!eqState4 x s_du && !eqState4 x s_20 && !eqState4 x s_02)) &&
        (!eqState4 x s_du || (!eqState4 x s_20 && !eqState4 x s_02)) &&
        (!eqState4 x s_20 || !eqState4 x s_02)) = true := by
      decide
    intro x
    have hx := allFock4_sound _ hd x
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hx
    refine ⟨?_, ?_, ?_⟩
    · intro h1
      rcases hx.1.1 with h1f | hrest
      · rw [h1] at h1f; cases h1f
      · exact ⟨hrest.1.1, hrest.1.2, hrest.2⟩
    · intro h2
      rcases hx.1.2 with h2f | hrest
      · rw [h2] at h2f; cases h2f
      · exact ⟨hrest.1, hrest.2⟩
    · intro h3
      rcases hx.2 with h3f | h4f
      · rw [h3] at h3f; cases h3f
      · exact h4f
  have hDecomp : ∀ x : FockState 4,
      dimerSinglet a b x = a * e_ud x - a * e_du x + b * e_20 x + b * e_02 x := by
    intro x
    unfold dimerSinglet
    dsimp only [e_ud, e_du, e_20, e_02]
    have hd := hDisj x
    cases h1 : eqState4 x s_ud
    · cases h2 : eqState4 x s_du
      · cases h3 : eqState4 x s_20
        · cases h4 : eqState4 x s_02 <;> simp
        · have h34 := hd.2.2 h3
          simp [h34]
      · have h23 := hd.2.1 h2
        simp [h23.1, h23.2]
    · have h12 := hd.1 h1
      simp [h12.1, h12.2.1, h12.2.2]
  have hLinHop : ∀ φ : FockVec 4, ∀ k j : Fin 4, ∀ x : FockState 4,
      (∀ y, φ y = a * e_ud y - a * e_du y + b * e_20 y + b * e_02 y) →
      cCreate j (cAnnih k φ) x =
        a * cCreate j (cAnnih k e_ud) x - a * cCreate j (cAnnih k e_du) x +
        b * cCreate j (cAnnih k e_20) x + b * cCreate j (cAnnih k e_02) x := by
    intro φ k j x hφ
    unfold cCreate cAnnih
    cases hxj : x j <;> simp
    cases hxjk : toggleBit x j k <;> simp
    rw [hφ]; grind
  have hLinNum : ∀ φ : FockVec 4, ∀ j k : Fin 4, ∀ x : FockState 4,
      (∀ y, φ y = a * e_ud y - a * e_du y + b * e_20 y + b * e_02 y) →
      numOp j (numOp k φ) x =
        a * numOp j (numOp k e_ud) x - a * numOp j (numOp k e_du) x +
        b * numOp j (numOp k e_20) x + b * numOp j (numOp k e_02) x := by
    intro φ j k x hφ
    unfold numOp cCreate cAnnih
    cases hxj : x j <;> simp
    cases hxk : x k <;> simp [hxj, hxk, toggleBit_at, toggleBit_self]
    rw [hφ]; grind
  have hHopExp : dimerHopping (dimerSinglet a b) s =
      a * dimerHopping e_ud s - a * dimerHopping e_du s +
      b * dimerHopping e_20 s + b * dimerHopping e_02 s := by
    unfold dimerHopping
    rw [hLinHop _ 2 0 s hDecomp, hLinHop _ 0 2 s hDecomp,
        hLinHop _ 3 1 s hDecomp, hLinHop _ 1 3 s hDecomp]
    grind
  have hUExp : dimerHubbardU (dimerSinglet a b) s =
      a * dimerHubbardU e_ud s - a * dimerHubbardU e_du s +
      b * dimerHubbardU e_20 s + b * dimerHubbardU e_02 s := by
    unfold dimerHubbardU
    rw [hLinNum _ 0 1 s hDecomp, hLinNum _ 2 3 s hDecomp]
    grind
  have hb := hBasis s
  have hHop_of_ham : ∀ v : FockVec 4, dimerHopping v s = -(hubbardDimerHam 1 0 v s) := by
    intro v; unfold hubbardDimerHam; grind
  have hud_hop : dimerHopping e_ud s = e_20 s + e_02 s := by
    rw [hHop_of_ham, hb.1]; omega
  have hdu_hop : dimerHopping e_du s = -(e_20 s + e_02 s) := by
    rw [hHop_of_ham, hb.2.1]
  have h20_hop : dimerHopping e_20 s = e_ud s - e_du s := by
    rw [hHop_of_ham, hb.2.2.1]; omega
  have h02_hop : dimerHopping e_02 s = e_ud s - e_du s := by
    rw [hHop_of_ham, hb.2.2.2.1]; omega
  unfold hubbardDimerHam
  rw [hHopExp, hUExp, hud_hop, hdu_hop, h20_hop, h02_hop,
      hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2]
  unfold dimerSinglet
  dsimp only [e_ud, e_du, e_20, e_02]
  have hd := hDisj s
  cases h1 : eqState4 s s_ud
  · cases h2 : eqState4 s s_du
    · cases h3 : eqState4 s s_20
      · cases h4 : eqState4 s s_02 <;> simp <;> grind
      · have h34 := hd.2.2 h3; simp [h34]; grind
    · have h23 := hd.2.1 h2; simp [h23.1, h23.2]; grind
  · have h12 := hd.1 h1; simp [h12.1, h12.2.1, h12.2.2]; grind

/-- Exact squared norm `⟨ψ(a,b)|ψ(a,b)⟩ = 2(a^2 + b^2)`. -/
def dimerNormSq (a b : Int) : Int := 2 * (a * a + b * b)

/-- Exact double-occupancy numerator `⟨n_{0↑} n_{0↓}⟩_unnorm = b^2`. -/
def dimerDoubleOccNum (b : Int) : Int := b * b

/-- Exact quartic Wick cumulant numerator `b^2 - a^2` (`κ4 = (b^2 - a^2) / (4(a^2 + b^2))`). -/
def dimerKappa4Num (a b : Int) : Int := b * b - a * a

/-- Exact quartic Wick cumulant denominator `4(a^2 + b^2)`. -/
def dimerKappa4Den (a b : Int) : Int := 4 * (a * a + b * b)

/-- Non-negative fermionic non-Gaussianity residual `(a^2 - b^2)^2`. -/
def wick4Sq (a b : Int) : Int := (a * a - b * b) * (a * a - b * b)

theorem dimer_double_occ_cumulant_exact (a b : Int) :
    4 * dimerDoubleOccNum b - dimerNormSq a b = 2 * dimerKappa4Num a b := by
  unfold dimerDoubleOccNum dimerNormSq dimerKappa4Num
  omega

/-- **Theorem F4**: Gaussian stabilizer manifold characterization (`wick4Sq = 0 ↔ a² = b²`),
    matching `Info.SuperposOrthML.magic_resid_zero_iff_eq`. -/
theorem gaussian_stabilizer_wick_zero (a b : Int) :
    (wick4Sq a b = 0 ↔ a * a = b * b) ∧ (a * a = b * b → dimerKappa4Num a b = 0) := by
  have hmr := magic_resid_zero_iff_eq (a * a) (b * b)
  constructor
  · exact hmr
  · intro heq; unfold dimerKappa4Num; omega

/-- **Theorem F5**: In the half-filled Hubbard dimer (`t > 0, U ≥ 0`), any ground-state
    singlet eigenvector `(a, b)` with `a^2 + b^2 > 0` and `E_num / E_den < 0` is strictly
    non-Gaussian (`0 < wick4Sq a b`, `κ4 < 0`) if and only if the interaction is nonzero (`0 < U`). -/
theorem hubbard_dimer_nongaussian_iff_interacting
    (t U a b E_num E_den : Int)
    (ht : 0 < t) (hU : 0 ≤ U) (hNz : 0 < a * a + b * b)
    (hDen : 0 < E_den) (hENeg : E_num < 0)
    (hEig1 : E_num * a = -2 * t * E_den * b)
    (hEig2 : E_num * b = -2 * t * E_den * a + U * E_den * b) :
    (0 < wick4Sq a b ↔ 0 < U) ∧ (0 < U → dimerKappa4Num a b < 0) := by
  have hb_nz : b ≠ 0 := by
    intro hb0
    subst hb0
    have h2 : (2 * t * E_den) * a = 0 := by
      have hz : E_num * 0 = -2 * t * E_den * a + U * E_den * 0 := hEig2
      grind
    have ht_den : 0 < 2 * t * E_den := Int.mul_pos (by omega) hDen
    have ha0 : a = 0 := by
      rcases Int.mul_eq_zero.mp h2 with h0 | h0
      · omega
      · exact h0
    subst ha0
    omega
  have hb_sq_pos : 0 < b * b := by
    by_cases hbp : 0 < b
    · exact Int.mul_pos hbp hbp
    · have hbn : 0 < -b := by omega
      have hneg := Int.mul_pos hbn hbn
      have hsq : (-b) * (-b) = b * b := Int.neg_mul_neg b b
      omega
  have hDiffId :
      (4 * (t * t) * (E_den * E_den) + E_num * E_num) * (a * a - b * b) =
        U * E_den * (U * E_den - 2 * E_num) * (b * b) := by
    have hE1sq : (E_num * a) * (E_num * a) = (-2 * t * E_den * b) * (-2 * t * E_den * b) :=
      congrArg (fun z => z * z) hEig1
    have hTa : 2 * t * E_den * a = (U * E_den - E_num) * b := by
      grind
    have hE2sq : (2 * t * E_den * a) * (2 * t * E_den * a) =
        ((U * E_den - E_num) * b) * ((U * E_den - E_num) * b) :=
      congrArg (fun z => z * z) hTa
    have h1 : (E_num * E_num) * (a * a) = 4 * (t * t) * (E_den * E_den) * (b * b) := by
      have hL : (E_num * a) * (E_num * a) = (E_num * E_num) * (a * a) := by grind
      have hR : (-2 * t * E_den * b) * (-2 * t * E_den * b) = 4 * (t * t) * (E_den * E_den) * (b * b) := by grind
      rw [← hL, hE1sq, hR]
    have h2 : 4 * (t * t) * (E_den * E_den) * (a * a) =
        ((U * E_den - E_num) * (U * E_den - E_num)) * (b * b) := by
      have hL : (2 * t * E_den * a) * (2 * t * E_den * a) = 4 * (t * t) * (E_den * E_den) * (a * a) := by grind
      have hR : ((U * E_den - E_num) * b) * ((U * E_den - E_num) * b) =
          ((U * E_den - E_num) * (U * E_den - E_num)) * (b * b) := by grind
      rw [← hL, hE2sq, hR]
    have h3 : ((U * E_den - E_num) * (U * E_den - E_num) - E_num * E_num) =
        U * E_den * (U * E_den - 2 * E_num) := by grind
    calc (4 * (t * t) * (E_den * E_den) + E_num * E_num) * (a * a - b * b)
        = (4 * (t * t) * (E_den * E_den) * (a * a) + (E_num * E_num) * (a * a)) -
          (4 * (t * t) * (E_den * E_den) * (b * b) + (E_num * E_num) * (b * b)) := by grind
      _ = (((U * E_den - E_num) * (U * E_den - E_num)) * (b * b) +
            4 * (t * t) * (E_den * E_den) * (b * b)) -
          (4 * (t * t) * (E_den * E_den) * (b * b) + (E_num * E_num) * (b * b)) := by rw [h1, h2]
      _ = ((U * E_den - E_num) * (U * E_den - E_num) - E_num * E_num) * (b * b) := by grind
      _ = U * E_den * (U * E_den - 2 * E_num) * (b * b) := by rw [h3]
  have hCoeffPos : 0 < 4 * (t * t) * (E_den * E_den) + E_num * E_num := by
    have htp : 0 < t * t := Int.mul_pos ht ht
    have hdp : 0 < E_den * E_den := Int.mul_pos hDen hDen
    have h1 : 0 < 4 * (t * t) * (E_den * E_den) := Int.mul_pos (by omega) hdp
    have h2 : 0 < (-E_num) * (-E_num) := Int.mul_pos (by omega) (by omega)
    have hsq : (-E_num) * (-E_num) = E_num * E_num := Int.neg_mul_neg E_num E_num
    omega
  have hGT_imp : 0 < U → b * b < a * a := by
    intro hUpos
    have hUE : 0 < U * E_den := Int.mul_pos hUpos hDen
    have hF2 : 0 < U * E_den - 2 * E_num := by omega
    have hRhsPos : 0 < U * E_den * (U * E_den - 2 * E_num) * (b * b) :=
      Int.mul_pos (Int.mul_pos hUE hF2) hb_sq_pos
    have hDiffPos : 0 < a * a - b * b := by
      by_cases hle : a * a - b * b ≤ 0
      · have hprod : (4 * (t * t) * (E_den * E_den) + E_num * E_num) * (a * a - b * b) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
        omega
      · omega
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hWPos
    by_cases hUpos : 0 < U
    · exact hUpos
    · have hU0 : U = 0 := by omega
      subst hU0
      simp only [Int.zero_mul] at hDiffId
      have hZero : a * a - b * b = 0 := by
        rcases Int.mul_eq_zero.mp hDiffId with h0 | h0
        · omega
        · exact h0
      unfold wick4Sq at hWPos
      rw [hZero] at hWPos
      omega
  · intro hUpos
    have hlt := hGT_imp hUpos
    have hdiff : 0 < a * a - b * b := by omega
    exact Int.mul_pos hdiff hdiff
  · intro hUpos
    have hlt := hGT_imp hUpos
    unfold dimerKappa4Num
    omega

/-- **Theorem F6**: Concrete exact integer Hubbard dimer witness at `t = 1, U = 3`:
    `dimerSinglet 2 1` is an exact eigenvector of the full 16-state `hubbardDimerHam 1 3`
    with eigenvalue `E_0 = -1`, strictly negative quartic cumulant `κ4 = -3/20`,
    strictly positive non-Gaussianity `wick4Sq 2 1 = 9 > 0`, and strictly lower energy
    than the Gaussian Hartree-Fock energy (`2 * (-1) < -4 * 1 + 3`). -/
theorem hubbard_dimer_u3_exact_witness :
    (∀ s : FockState 4, hubbardDimerHam 1 3 (dimerSinglet 2 1) s = (-1) * dimerSinglet 2 1 s) ∧
    wick4Sq 2 1 = 9 ∧
    0 < wick4Sq 2 1 ∧
    dimerKappa4Num 2 1 = -3 ∧
    dimerKappa4Den 2 1 = 20 ∧
    dimerKappa4Num 2 1 < 0 ∧
    (2 : Int) * (-1) < -4 * 1 + 3 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro s
  rw [hubbardDimerHam_on_singlet 1 3 2 1 s]
  unfold dimerSinglet
  cases h1 : eqState4 s s_ud
  · cases h2 : eqState4 s s_du
    · cases h3 : eqState4 s s_20
      · cases h4 : eqState4 s s_02 <;> simp
      · simp
    · simp
  · simp

/-- **Theorem F7 (Universal Fermionic Non-Gaussian Energy Gap)**:
    For every `t > 0, U > 0`:
    (1) the explicit non-Gaussian witness `(a, b) = (4t + U, 4t)` has `wick4Sq a b > 0`,
        `κ4 < 0`, and strictly lower Rayleigh energy than the Gaussian Hartree-Fock
        manifold (`2 * (-4*t*a*b + U*b*b) < (-4*t + U) * (a*a + b*b)`), and
    (2) any exact bound eigenstate `(a, b)` with `E_num / E_den < 0` satisfies `2 * E_0 < -4*t + U`. -/
theorem fermionic_non_gaussian_energy_gap_witness (t U : Int) (ht : 0 < t) (hU : 0 < U) :
    (let a := 4 * t + U
     let b := 4 * t
     0 < wick4Sq a b ∧
     dimerKappa4Num a b < 0 ∧
     2 * (-4 * t * a * b + U * b * b) < (-4 * t + U) * (a * a + b * b)) ∧
    (∀ a b E_num E_den : Int,
      0 < a * a + b * b → 0 < E_den → E_num < 0 →
      E_num * a = -2 * t * E_den * b →
      E_num * b = -2 * t * E_den * a + U * E_den * b →
      2 * E_num < (-4 * t + U) * E_den) := by
  refine ⟨?_, ?_⟩
  · intro a b
    have hDiff : a * a - b * b = U * (8 * t + U) := by
      dsimp only [a, b]; grind
    have hDiffPos : 0 < a * a - b * b := by
      rw [hDiff]
      exact Int.mul_pos hU (by omega)
    have hWPos : 0 < wick4Sq a b := Int.mul_pos hDiffPos hDiffPos
    have hKapNeg : dimerKappa4Num a b < 0 := by
      unfold dimerKappa4Num; omega
    have hGapId :
        (-4 * t + U) * (a * a + b * b) - 2 * (-4 * t * a * b + U * b * b) =
          U * (U * (4 * t + U)) := by
      dsimp only [a, b]; grind
    have hGapPos : 0 < U * (U * (4 * t + U)) :=
      Int.mul_pos hU (Int.mul_pos hU (by omega))
    exact ⟨hWPos, hKapNeg, by omega⟩
  · intro a b E_num E_den hNz hDen hENeg hEig1 hEig2
    have hb_nz : b ≠ 0 := by
      intro hb0; subst hb0
      have h2 : (2 * t * E_den) * a = 0 := by
        have hz : E_num * 0 = -2 * t * E_den * a + U * E_den * 0 := hEig2
        grind
      have htd : 0 < 2 * t * E_den := Int.mul_pos (by omega) hDen
      have ha0 : a = 0 := by rcases Int.mul_eq_zero.mp h2 with h0 | h0 <;> omega
      subst ha0; omega
    have hPoly : (E_num * E_num - U * E_den * E_num - 4 * (t * t) * (E_den * E_den)) * b = 0 := by
      have hE1 : -2 * t * E_den * (E_num * a) = -2 * t * E_den * (-2 * t * E_den * b) :=
        congrArg (fun z => -2 * t * E_den * z) hEig1
      have hE2 : E_num * (E_num * b) = E_num * (-2 * t * E_den * a + U * E_den * b) :=
        congrArg (fun z => E_num * z) hEig2
      have hSwap : E_num * (-2 * t * E_den * a) = -2 * t * E_den * (E_num * a) := by grind
      have hExpand :
          (E_num * E_num - U * E_den * E_num - 4 * (t * t) * (E_den * E_den)) * b =
          E_num * (E_num * b) - E_num * (U * E_den * b) -
            (-2 * t * E_den * (-2 * t * E_den * b)) := by grind
      rw [hExpand, hE2, ← hE1, ← hSwap]
      grind
    have hQuad0 : E_num * E_num - U * E_den * E_num - 4 * (t * t) * (E_den * E_den) = 0 := by
      rcases Int.mul_eq_zero.mp hPoly with h0 | h0
      · exact h0
      · exact absurd h0 hb_nz
    have hSqId : (2 * E_num - U * E_den) * (2 * E_num - U * E_den) =
        (4 * t * E_den) * (4 * t * E_den) + (U * E_den) * (U * E_den) := by
      have hmul : 4 * (E_num * E_num - U * E_den * E_num - 4 * (t * t) * (E_den * E_den)) = 0 := by
        rw [hQuad0]; simp
      grind
    have hUE : 0 < U * E_den := Int.mul_pos hU hDen
    have hUE2 : 0 < (U * E_den) * (U * E_den) := Int.mul_pos hUE hUE
    let lhs := 2 * E_num - U * E_den
    let rhs := -4 * t * E_den
    have hlhsNeg : lhs < 0 := by dsimp [lhs]; omega
    have hrhsNeg : rhs < 0 := by
      have htd : 0 < 4 * t * E_den := Int.mul_pos (by omega) hDen
      have hneg : rhs = -(4 * t * E_den) := by dsimp [rhs]; grind
      omega
    have hLtSq : rhs * rhs < lhs * lhs := by
      have hrr : rhs * rhs = (4 * t * E_den) * (4 * t * E_den) := by dsimp [rhs]; grind
      change rhs * rhs < (2 * E_num - U * E_den) * (2 * E_num - U * E_den)
      rw [hSqId, hrr]
      omega
    by_cases hle : rhs ≤ lhs
    · have h1 : (-lhs) ≤ (-rhs) := by omega
      have h2 : 0 ≤ (-lhs) := by omega
      have hmul := Int.mul_le_mul h1 h1 h2 (by omega)
      have hl : (-lhs) * (-lhs) = lhs * lhs := Int.neg_mul_neg lhs lhs
      have hr : (-rhs) * (-rhs) = rhs * rhs := Int.neg_mul_neg rhs rhs
      omega
    · have hlt : lhs < rhs := by omega
      have hexp : (-4 * t + U) * E_den = -4 * t * E_den + U * E_den := by
        rw [Int.add_mul]
      dsimp [lhs, rhs] at hlt
      omega

/-- **Theorem F8**: Unified polytope separation bridging discrete qutrit Wigner negativity
    (`Qua.WignerMagicTheory`) and fermionic quartic non-Gaussianity (`wick4Sq > 0` for `U > 0`). -/
theorem fermionic_vs_wigner_magic_polytope_analogy
    (weights : List (QRat × Fin 12)) (hw : ∀ w ∈ weights, 0 ≤ w.1.num) :
    ¬ densityMatEq (mixStabilizers weights) strangeDensity ∧
    (wick4Sq 1 1 = 0 ∧ 0 < wick4Sq 2 1) ∧
    ((wignerDensity strangeDensity 0 0).isNonneg = false ∧ dimerKappa4Num 2 1 < 0) :=
  ⟨(magic_outside_stabilizer_polytope weights hw).1,
   ⟨by decide, by decide⟩,
   ⟨strange_state_strict_wigner_negativity.2.2.1, by decide⟩⟩

end Qua.FermionicMagicTheory
