/-!
  QUA Pure-Init Lean 4 Certificate — Quantum LDPC (qLDPC) Codes:
  Hypergraph Product (HGP) & Bivariate Bicycle (BB) CSS Code Theory
  (`zero import`, `zero Mathlib`, `zero sorry`, `zero axiom`, `zero native_decide`, `zero set_option`)
  ==================================================================================================
  Extends QUA beyond 2D surface codes (`[[d^2, 1, d]]`, vanishing rate `k / n -> 0`) into
  constant-rate, bounded-weight quantum LDPC CSS codes:

  1. Exact `GF(2)` Matrix & Kronecker Algebra (`F2Mat r c`):
     - `f2Sum`, `f2Weight`, explicit `Fin (a * b) <-> Fin a × Fin b` bijection (`idxPair` / `pairIdx`),
       `matAdd`, `matTranspose`, `matMul`, `matHcat`, `matKron`.
     - Core algebraic identities: `matAdd_self`, `matTranspose_transpose`, `matMul_id_left`,
       `matMul_id_right`, `matMul_add_left`, `matMul_add_right`, `matMul_assoc`,
       `matHcat_mul_transpose`, `matTranspose_kron`, and mixed-product property `matKron_mul_mixed`.
     - CSS orthogonality predicate `cssCommutes HX HZ := matMul HX (matTranspose HZ) = matZero rX rZ`
       and X/Z symmetry `cssCommutes_symm`.

  2. Hypergraph Product (HGP) CSS Codes (Tillich–Zémor):
     - Given ANY classical parity-check matrices `H1 : F2Mat r1 n1` and `H2 : F2Mat r2 n2`:
         `H_X = [H1 ⊗ I_{n2} | I_{r1} ⊗ H2^T]`   (`r1 * n2` checks on `n1 * n2 + r1 * r2` qubits)
         `H_Z = [I_{n1} ⊗ H2 | H1^T ⊗ I_{r2}]`   (`n1 * r2` checks on `n1 * n2 + r1 * r2` qubits)
     - Universal theorem `hgp_css_commute`: `cssCommutes (hgpHX H1 H2) (hgpHZ H1 H2)` for ALL
       `r1, n1, r2, n2, H1, H2`.
     - CSS dimension identity `hgp_css_k_identity`:
       `(n1 * n2 + r1 * r2) - r1 * n2 - n1 * r2 = (n1 - r1) * (n2 - r2)` (exact in `Int`).
     - LDPC check-weight bound `hgp_hx_rowWeight`:
       row weight of `H_X` at check `(c1, v2)` is `rowWeight H1 c1 + colWeight H2 v2`.

  3. Bivariate Bicycle (BB) CSS Codes (Bravyi et al.):
     - For ANY commuting square `GF(2)` matrices `A, B : F2Mat N N` with `A * B = B * A`:
         `H_X = [A | B]`,   `H_Z = [B^T | A^T]`
       satisfies `bb_css_commute : cssCommutes (bbHX A B) (bbHZ A B)`.
     - Exact bivariate cyclic shift algebra over `Z_l × Z_m` (`N = l * m`):
       `shiftPowMat`, `bbMonomial l m a b = shiftPowMat l a ⊗ shiftPowMat m b`, `bbPolyMat l m terms`.
     - Universal theorems `bbMonomial_mul`, `bbMonomial_comm`, `bbPolyMat_comm`, and
       `bb_poly_css_commute` proving CSS commutation for ALL `l, m` and ALL bivariate
       polynomial pairs `p, q : List (Nat × Nat)`.
     - LDPC weight bound `bb_hx_rowWeight` & `bb_poly_hx_rowWeight_le`: any `p, q` polynomials
       yield check weight at most `p.length + q.length` independent of blocklength `2 * l * m`.

  4. Strict Constant-Rate Encoding Advantage over Surface Codes:
     - Rotated surface code family `[[d^2, 1, d]]` (`surfaceCodeN d = d * d`, `surfaceCodeK = 1`).
     - Cross-multiplied exact rate comparison `strictlyHigherRate k1 n1 k2 n2 := k1 * n2 > k2 * n1`.
     - Universal theorems `const_rate_beats_surface` and `hgp_const_rate_beats_surface`.
     - Concrete matched-distance / equal-qubit separations against `[[d^2, 1, d]]`.

  5. Concrete Verified HGP & BB Code Instances:
     - `hgp18` (`[[18, 2, 3]]`, `HGP(rep3, rep3)`): CSS commutation, exact `n = 18`, check weight `4`,
       row dependency forcing `rank <= 8`, and canonical symplectic logical operators
       `(XL0, ZL0), (XL1, ZL1)` proving independence (`k >= 2`, hence exact `k = 2`).
     - `hgp45` (`[[45, 9, 3]]`, `HGP(ham6, ham6)`): CSS commutation, `n = 45`, `k_lb = 9`.
     - `hgp58` (`[[58, 16, 3]]`, `HGP(ham7, ham7)`): CSS commutation, `n = 58`, `k_lb = 16`.
     - `bb18` (`[[18, 4, 4]]`, `l=3, m=3, A = 1+x+y, B = 1+x^2+y^2`): CSS commutation via
       `bb_poly_css_commute`, exact `n = 18`, uniform check weight `6`, two independent row
       dependencies forcing `rank <= 7`, and 4 canonical symplectic logical pairs forcing `k >= 4`
       (hence exact `k = 4`).
     - `bb72` (`[[72, 12, 6]]`, `l=6, m=6, A = x^3+y+y^2, B = y^3+x+x^2`): CSS commutation via
       `bb_poly_css_commute`, `n = 72`, check weight bound `<= 6`.
     - `bb144` (`[[144, 12, 12]]`, `l=12, m=6, A = x^3+y+y^2, B = y^3+x+x^2`): CSS commutation via
       `bb_poly_css_commute`, `n = 144`, check weight bound `<= 6`.
-/

namespace Qua.QldpcCodeTheory

/-! ## Section 1: Exact `GF(2)` Vector, Sum, and Matrix Algebra -/

/-- `GF(2)` element represented by `Bool` (`false = 0`, `true = 1`, `xor = +`, `and = *`). -/
abbrev F2 := Bool

/-- Parity sum `∑_{i : Fin n} f i` over `GF(2)`. -/
def f2Sum : (n : Nat) → (Fin n → F2) → F2
  | 0, _ => false
  | n + 1, f => xor (f ⟨0, Nat.zero_lt_succ n⟩) (f2Sum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-- Natural-number Hamming weight `∑_{i : Fin n} (if f i then 1 else 0)`. -/
def f2Weight : (n : Nat) → (Fin n → F2) → Nat
  | 0, _ => 0
  | n + 1, f =>
    (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
      f2Weight n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Row-sum helper used to fold `f2Weight` over product indices `a * b`. -/
def sumNatFin : (m : Nat) → (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => f ⟨0, Nat.zero_lt_succ m⟩ + sumNatFin m (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_comm' (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem xor_self' (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem false_xor' (a : Bool) : xor false a = a := by
  cases a <;> rfl

theorem and_xor_distrib_left (a b c : Bool) :
    (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem and_xor_distrib_right (a b c : Bool) :
    (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem f2Sum_cast {m n : Nat} (h : m = n) (f : Fin m → F2) :
    f2Sum m f = f2Sum n (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem f2Weight_cast {m n : Nat} (h : m = n) (f : Fin m → F2) :
    f2Weight m f = f2Weight n (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem f2Sum_false (n : Nat) : f2Sum n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [f2Sum, ih]

theorem f2Weight_false (n : Nat) : f2Weight n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [f2Weight, ih]

theorem sumNatFin_zero (m : Nat) : sumNatFin m (fun _ => 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [sumNatFin, ih]

theorem sumNatFin_congr {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i = g i) :
    sumNatFin m f = sumNatFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumNatFin]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

theorem sumNatFin_single {m : Nat} (q : Fin m) (f : Fin m → Nat)
    (hzero : ∀ x : Fin m, x ≠ q → f x = 0) :
    sumNatFin m f = f q := by
  induction m with
  | zero => exact Fin.elim0 q
  | succ m ih =>
    simp only [sumNatFin]
    cases hq : q.val with
    | zero =>
      have hq0 : q = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hq
      subst hq0
      have hrest : sumNatFin m (fun x => f ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩) = 0 := by
        rw [sumNatFin_congr (g := fun _ => 0)]
        · exact sumNatFin_zero m
        · intro x
          apply hzero
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          omega
      rw [hrest, Nat.add_zero]
    | succ r =>
      have hr : r < m := by have := q.isLt; omega
      let q' : Fin m := ⟨r, hr⟩
      have h0 : f ⟨0, Nat.zero_lt_succ m⟩ = 0 := by
        apply hzero
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      rw [h0, Nat.zero_add]
      have hih := ih q' (fun x => f ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩)
        (fun x hx => hzero _ (by
          intro h; apply hx; apply Fin.ext
          have hv := congrArg Fin.val h; dsimp [q'] at hv ⊢; omega))
      rw [hih]
      have hqeq : (⟨q'.val + 1, Nat.succ_lt_succ q'.isLt⟩ : Fin (m + 1)) = q := by
        apply Fin.ext; dsimp [q']; omega
      rw [hqeq]

theorem f2Sum_congr {n : Nat} {f g : Fin n → F2} (h : ∀ i, f i = g i) :
    f2Sum n f = f2Sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [f2Sum]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

theorem f2Weight_congr {n : Nat} {f g : Fin n → F2} (h : ∀ i, f i = g i) :
    f2Weight n f = f2Weight n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [f2Weight]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

theorem f2Sum_xor (n : Nat) (f g : Fin n → F2) :
    f2Sum n (fun i => xor (f i) (g i)) = xor (f2Sum n f) (f2Sum n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [f2Sum]
    rw [ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
           (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    cases f ⟨0, Nat.zero_lt_succ n⟩ <;> cases g ⟨0, Nat.zero_lt_succ n⟩ <;>
      cases f2Sum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;>
      cases f2Sum n (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;> rfl

theorem f2Sum_and_const_left (a : F2) (n : Nat) (f : Fin n → F2) :
    f2Sum n (fun i => a && f i) = (a && f2Sum n f) := by
  induction n with
  | zero => simp [f2Sum]
  | succ n ih =>
    simp only [f2Sum]
    rw [ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), ← and_xor_distrib_left]

theorem f2Sum_and_const_right (n : Nat) (f : Fin n → F2) (a : F2) :
    f2Sum n (fun i => f i && a) = (f2Sum n f && a) := by
  induction n with
  | zero => simp [f2Sum]
  | succ n ih =>
    simp only [f2Sum]
    rw [ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), ← and_xor_distrib_right]

theorem f2Weight_and_const_left (x : F2) (n : Nat) (f : Fin n → F2) :
    f2Weight n (fun j => x && f j) = if x then f2Weight n f else 0 := by
  cases x with
  | false =>
    change f2Weight n (fun _ => false) = 0
    exact f2Weight_false n
  | true =>
    rw [f2Weight_congr (g := f) (fun j => Bool.true_and (f j))]
    rfl

theorem f2Weight_xor_le (n : Nat) (f g : Fin n → F2) :
    f2Weight n (fun j => xor (f j) (g j)) ≤ f2Weight n f + f2Weight n g := by
  induction n with
  | zero => simp [f2Weight]
  | succ n ih =>
    simp only [f2Weight]
    have hstep := ih (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
                     (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    have hhead : (if xor (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩) then 1 else 0) ≤
        (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
        (if g ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) := by
      cases f ⟨0, Nat.zero_lt_succ n⟩ <;> cases g ⟨0, Nat.zero_lt_succ n⟩ <;> decide
    omega

theorem f2Sum_delta_left {n : Nat} (i : Fin n) (f : Fin n → F2) :
    f2Sum n (fun j => decide (i = j) && f j) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [f2Sum]
    cases hi : i.val with
    | zero =>
      have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
      subst hi0
      have hrest : f2Sum n (fun j => decide ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) =
          ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) && f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = false := by
        rw [f2Sum_congr (g := fun _ => false)]
        · exact f2Sum_false n
        · intro j
          have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠
              ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
            intro h
            have hv := congrArg Fin.val h
            dsimp at hv
            omega
          simp only [hne, decide_false, Bool.false_and]
      rw [hrest]
      simp
    | succ k =>
      have hk : k < n := by have := i.isLt; omega
      let i' : Fin n := ⟨k, hk⟩
      have h0 : i ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp at hv
        omega
      rw [decide_eq_false h0]
      simp only [Bool.false_and, false_xor']
      have hstep : f2Sum n (fun j => decide (i = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) &&
          f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
        f2Sum n (fun j => decide (i' = j) && f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
        apply f2Sum_congr
        intro j
        have heq : (i = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ↔ (i' = j) := by
          constructor
          · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp [i'] at hv ⊢; omega
          · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp [i'] at hv ⊢; omega
        by_cases hj : i' = j
        · simp [hj, heq.mpr hj]
        · have hnj : i ≠ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := fun h => hj (heq.mp h)
          simp [hj, hnj]
      rw [hstep, ih i' (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]
      have hi_eq : (⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ : Fin (n + 1)) = i := by
        apply Fin.ext; dsimp [i']; omega
      rw [hi_eq]

theorem f2Sum_delta_right {n : Nat} (i : Fin n) (f : Fin n → F2) :
    f2Sum n (fun j => f j && decide (j = i)) = f i := by
  rw [f2Sum_congr (g := fun j => decide (i = j) && f j)]
  · exact f2Sum_delta_left i f
  · intro j
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun e => h e.symm
      simp [h, h']

theorem f2Weight_delta_left {n : Nat} (i : Fin n) (f : Fin n → F2) :
    f2Weight n (fun j => decide (i = j) && f j) = if f i then 1 else 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [f2Weight]
    cases hi : i.val with
    | zero =>
      have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
      subst hi0
      have hrest : f2Weight n (fun j => decide ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) =
          ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) && f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = 0 := by
        rw [f2Weight_congr (g := fun _ => false)]
        · exact f2Weight_false n
        · intro j
          have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠
              ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          simp only [hne, decide_false, Bool.false_and]
      rw [hrest, Nat.add_zero]
      simp only [decide_true, Bool.true_and]
    | succ k =>
      have hk : k < n := by have := i.isLt; omega
      let i' : Fin n := ⟨k, hk⟩
      have h0 : i ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      have hite : (if (decide (i = ⟨0, Nat.zero_lt_succ n⟩) && f ⟨0, Nat.zero_lt_succ n⟩) = true then 1 else 0) = 0 := by
        simp only [decide_eq_false h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hstep : f2Weight n (fun j => decide (i = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) &&
          f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
        f2Weight n (fun j => decide (i' = j) && f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
        apply f2Weight_congr
        intro j
        have heq : (i = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ↔ (i' = j) := by
          constructor
          · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp [i'] at hv ⊢; omega
          · intro h; apply Fin.ext; have hv := congrArg Fin.val h; dsimp [i'] at hv ⊢; omega
        by_cases hj : i' = j
        · simp [hj, heq.mpr hj]
        · have hnj : i ≠ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := fun h => hj (heq.mp h)
          simp [hj, hnj]
      rw [hite, Nat.zero_add, hstep, ih i' (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]
      have hi_eq : (⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ : Fin (n + 1)) = i := by
        apply Fin.ext; dsimp [i']; omega
      rw [hi_eq]

theorem f2Sum_swap (m n : Nat) (f : Fin m → Fin n → F2) :
    f2Sum m (fun i => f2Sum n (fun j => f i j)) =
      f2Sum n (fun j => f2Sum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [f2Sum]
    exact (f2Sum_false n).symm
  | succ m ih =>
    simp only [f2Sum]
    rw [ih (fun i j => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j)]
    rw [← f2Sum_xor]

theorem f2Sum_add (m n : Nat) (f : Fin (m + n) → F2) :
    f2Sum (m + n) f =
      xor (f2Sum m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩))
          (f2Sum n (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)) := by
  induction m with
  | zero =>
    rw [f2Sum_cast (Nat.zero_add n)]
    simp only [f2Sum, false_xor']
    apply f2Sum_congr
    intro j
    congr 1
    apply Fin.ext
    dsimp
    omega
  | succ m ih =>
    have heq : m + 1 + n = (m + n) + 1 := by omega
    rw [f2Sum_cast heq]
    simp only [f2Sum]
    have hih := ih (fun k => f ⟨k.val + 1, by omega⟩)
    rw [hih, ← xor_assoc']
    congr 1
    apply f2Sum_congr
    intro j
    congr 1
    apply Fin.ext
    dsimp
    omega

theorem f2Weight_add (m n : Nat) (f : Fin (m + n) → F2) :
    f2Weight (m + n) f =
      f2Weight m (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩) +
      f2Weight n (fun j => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) := by
  induction m with
  | zero =>
    rw [f2Weight_cast (Nat.zero_add n)]
    simp only [f2Weight, Nat.zero_add]
  | succ m ih =>
    have heq : m + 1 + n = (m + n) + 1 := by omega
    rw [f2Weight_cast heq]
    simp only [f2Weight]
    have hih := ih (fun k => f ⟨k.val + 1, by omega⟩)
    rw [hih, ← Nat.add_assoc]
    congr 1
    apply f2Weight_congr
    intro j
    congr 1
    apply Fin.ext
    dsimp
    omega

/-- Explicit index packing `(i, j) ↦ i * b + j` for `Fin a × Fin b → Fin (a * b)`. -/
def pairIdx (a b : Nat) (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.val * b + j.val, by
    calc i.val * b + j.val
        < i.val * b + b := Nat.add_lt_add_left j.isLt (i.val * b)
      _ = (i.val + 1) * b := by rw [Nat.succ_mul]
      _ ≤ a * b := Nat.mul_le_mul_right b i.isLt⟩

/-- Explicit index unpacking `k ↦ (k / b, k % b)` for `Fin (a * b) → Fin a × Fin b`. -/
def idxPair (a b : Nat) (k : Fin (a * b)) : Fin a × Fin b :=
  have hb : 0 < b := by
    cases b with
    | zero =>
      have hk := k.isLt
      simp at hk
    | succ b' => exact Nat.zero_lt_succ b'
  (⟨k.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm a b))⟩,
   ⟨k.val % b, Nat.mod_lt k.val hb⟩)

theorem idxPair_pairIdx_fst (a b : Nat) (i : Fin a) (j : Fin b) :
    (idxPair a b (pairIdx a b i j)).1 = i := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  apply Fin.ext
  dsimp [idxPair, pairIdx]
  rw [Nat.mul_comm i.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem idxPair_pairIdx_snd (a b : Nat) (i : Fin a) (j : Fin b) :
    (idxPair a b (pairIdx a b i j)).2 = j := by
  apply Fin.ext
  dsimp [idxPair, pairIdx]
  rw [Nat.mul_comm i.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

theorem f2Sum_mul (a b : Nat) (f : Fin (a * b) → F2) :
    f2Sum (a * b) f =
      f2Sum a (fun i => f2Sum b (fun j => f (pairIdx a b i j))) := by
  induction a with
  | zero =>
    rw [f2Sum_cast (Nat.zero_mul b)]
    rfl
  | succ a ih =>
    have heq : (a + 1) * b = b + a * b := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [f2Sum_cast heq, f2Sum_add]
    simp only [f2Sum]
    congr 1
    · apply f2Sum_congr
      intro j
      congr 1
      apply Fin.ext
      dsimp [pairIdx]
      rw [Nat.zero_mul, Nat.zero_add]
    · rw [ih (fun k => f ⟨b + k.val, by omega⟩)]
      apply f2Sum_congr
      intro i
      apply f2Sum_congr
      intro j
      congr 1
      apply Fin.ext
      dsimp [pairIdx]
      rw [Nat.succ_mul]
      omega

theorem f2Weight_mul_prod (a b : Nat) (f : Fin a → Fin b → F2) :
    f2Weight (a * b) (fun k => f (idxPair a b k).1 (idxPair a b k).2) =
      sumNatFin a (fun i => f2Weight b (f i)) := by
  induction a with
  | zero =>
    rw [f2Weight_cast (Nat.zero_mul b)]
    rfl
  | succ a ih =>
    have heq : (a + 1) * b = b + a * b := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [f2Weight_cast heq, f2Weight_add]
    simp only [sumNatFin]
    congr 1
    · apply f2Weight_congr
      intro j
      have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
      have h1 : (idxPair (a + 1) b ⟨j.val, by omega⟩).1 = ⟨0, Nat.zero_lt_succ a⟩ := by
        apply Fin.ext; dsimp [idxPair]; exact Nat.div_eq_of_lt j.isLt
      have h2 : (idxPair (a + 1) b ⟨j.val, by omega⟩).2 = j := by
        apply Fin.ext; dsimp [idxPair]; exact Nat.mod_eq_of_lt j.isLt
      rw [h1, h2]
    · have hstep : f2Weight (a * b) (fun k =>
          f (idxPair (a + 1) b ⟨b + k.val, by omega⟩).1
            (idxPair (a + 1) b ⟨b + k.val, by omega⟩).2) =
          f2Weight (a * b) (fun k =>
            f ⟨(idxPair a b k).1.val + 1, Nat.succ_lt_succ (idxPair a b k).1.isLt⟩
              (idxPair a b k).2) := by
        apply f2Weight_congr
        intro k
        have hb : 0 < b := by
          cases b with
          | zero => have hk := k.isLt; simp at hk
          | succ b' => exact Nat.zero_lt_succ b'
        have h1 : (idxPair (a + 1) b ⟨b + k.val, by omega⟩).1 =
            ⟨(idxPair a b k).1.val + 1, Nat.succ_lt_succ (idxPair a b k).1.isLt⟩ := by
          apply Fin.ext; dsimp [idxPair]
          rw [Nat.add_div_left k.val hb, Nat.add_comm]
        have h2 : (idxPair (a + 1) b ⟨b + k.val, by omega⟩).2 = (idxPair a b k).2 := by
          apply Fin.ext; dsimp [idxPair]
          exact Nat.add_mod_left b k.val
        rw [h1, h2]
      rw [hstep, ih (fun i j => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j)]

/-- Exact `GF(2)` matrix of dimension `r × c`. -/
abbrev F2Mat (r c : Nat) : Type := Fin r → Fin c → F2

def matZero (r c : Nat) : F2Mat r c := fun _ _ => false

def matId (n : Nat) : F2Mat n n := fun i j => decide (i = j)

def matAdd {r c : Nat} (A B : F2Mat r c) : F2Mat r c :=
  fun i j => xor (A i j) (B i j)

def matTranspose {r c : Nat} (A : F2Mat r c) : F2Mat c r :=
  fun j i => A i j

def matMul {r m c : Nat} (A : F2Mat r m) (B : F2Mat m c) : F2Mat r c :=
  fun i j => f2Sum m (fun k => A i k && B k j)

/-- Horizontal block concatenation `[A | B]` of shape `r × (c1 + c2)`. -/
def matHcat {r c1 c2 : Nat} (A : F2Mat r c1) (B : F2Mat r c2) : F2Mat r (c1 + c2) :=
  fun i j =>
    if h : j.val < c1 then
      A i ⟨j.val, h⟩
    else
      B i ⟨j.val - c1, by omega⟩

/-- Kronecker product `A ⊗ B` of shape `(r1 * r2) × (c1 * c2)`. -/
def matKron {r1 c1 r2 c2 : Nat} (A : F2Mat r1 c1) (B : F2Mat r2 c2) :
    F2Mat (r1 * r2) (c1 * c2) :=
  fun i j =>
    let ip := idxPair r1 r2 i
    let jp := idxPair c1 c2 j
    A ip.1 jp.1 && B ip.2 jp.2

def rowWeight {r c : Nat} (A : F2Mat r c) (i : Fin r) : Nat :=
  f2Weight c (fun j => A i j)

def colWeight {r c : Nat} (A : F2Mat r c) (j : Fin c) : Nat :=
  f2Weight r (fun i => A i j)

/-- CSS orthogonality / stabilizer commutation condition `H_X * H_Z^T = 0` over `GF(2)`. -/
def cssCommutes {rX rZ n : Nat} (HX : F2Mat rX n) (HZ : F2Mat rZ n) : Prop :=
  matMul HX (matTranspose HZ) = matZero rX rZ

theorem matExt {r c : Nat} {A B : F2Mat r c} (h : ∀ i j, A i j = B i j) : A = B := by
  funext i j; exact h i j

theorem matAdd_self {r c : Nat} (A : F2Mat r c) : matAdd A A = matZero r c := by
  apply matExt; intro i j; exact xor_self' (A i j)

theorem matTranspose_transpose {r c : Nat} (A : F2Mat r c) :
    matTranspose (matTranspose A) = A := rfl

theorem matMul_zero_left {r m c : Nat} (B : F2Mat m c) :
    matMul (matZero r m) B = matZero r c := by
  apply matExt; intro i j
  dsimp [matMul, matZero]
  exact f2Sum_false m

theorem matMul_zero_right {r m c : Nat} (A : F2Mat r m) :
    matMul A (matZero m c) = matZero r c := by
  apply matExt; intro i j
  dsimp [matMul, matZero]
  rw [f2Sum_congr (g := fun _ => false) (fun k => Bool.and_false (A i k))]
  exact f2Sum_false m

theorem matMul_id_left {r c : Nat} (A : F2Mat r c) :
    matMul (matId r) A = A := by
  apply matExt; intro i j
  exact f2Sum_delta_left i (fun k => A k j)

theorem matMul_id_right {r c : Nat} (A : F2Mat r c) :
    matMul A (matId c) = A := by
  apply matExt; intro i j
  exact f2Sum_delta_right j (fun k => A i k)

theorem matMul_add_left {r m c : Nat} (A B : F2Mat r m) (C : F2Mat m c) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  apply matExt; intro i j
  dsimp [matMul, matAdd]
  rw [f2Sum_congr (g := fun k => xor (A i k && C k j) (B i k && C k j))
        (fun k => and_xor_distrib_right (A i k) (B i k) (C k j))]
  exact f2Sum_xor m (fun k => A i k && C k j) (fun k => B i k && C k j)

theorem matMul_add_right {r m c : Nat} (A : F2Mat r m) (B C : F2Mat m c) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  apply matExt; intro i j
  dsimp [matMul, matAdd]
  rw [f2Sum_congr (g := fun k => xor (A i k && B k j) (A i k && C k j))
        (fun k => and_xor_distrib_left (A i k) (B k j) (C k j))]
  exact f2Sum_xor m (fun k => A i k && B k j) (fun k => A i k && C k j)

theorem matMul_assoc {r m1 m2 c : Nat}
    (A : F2Mat r m1) (B : F2Mat m1 m2) (C : F2Mat m2 c) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  apply matExt; intro i j
  dsimp [matMul]
  have h1 : f2Sum m2 (fun k2 => f2Sum m1 (fun k1 => A i k1 && B k1 k2) && C k2 j) =
      f2Sum m2 (fun k2 => f2Sum m1 (fun k1 => (A i k1 && B k1 k2) && C k2 j)) := by
    apply f2Sum_congr; intro k2
    exact (f2Sum_and_const_right m1 (fun k1 => A i k1 && B k1 k2) (C k2 j)).symm
  rw [h1, f2Sum_swap]
  apply f2Sum_congr; intro k1
  rw [f2Sum_congr (g := fun k2 => A i k1 && (B k1 k2 && C k2 j))]
  · exact f2Sum_and_const_left (A i k1) m2 (fun k2 => B k1 k2 && C k2 j)
  · intro k2
    exact Bool.and_assoc (A i k1) (B k1 k2) (C k2 j)

theorem matTranspose_mul {r m c : Nat} (A : F2Mat r m) (B : F2Mat m c) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  apply matExt; intro j i
  dsimp [matTranspose, matMul]
  apply f2Sum_congr; intro k
  exact Bool.and_comm (A i k) (B k j)

theorem cssCommutes_symm {rX rZ n : Nat} {HX : F2Mat rX n} {HZ : F2Mat rZ n}
    (h : cssCommutes HX HZ) : cssCommutes HZ HX := by
  unfold cssCommutes at h ⊢
  calc matMul HZ (matTranspose HX)
      = matTranspose (matMul HX (matTranspose HZ)) := by
          rw [matTranspose_mul, matTranspose_transpose]
    _ = matTranspose (matZero rX rZ) := by rw [h]
    _ = matZero rZ rX := rfl

theorem matHcat_mul_transpose {rX rZ c1 c2 : Nat}
    (A : F2Mat rX c1) (B : F2Mat rX c2) (C : F2Mat rZ c1) (D : F2Mat rZ c2) :
    matMul (matHcat A B) (matTranspose (matHcat C D)) =
      matAdd (matMul A (matTranspose C)) (matMul B (matTranspose D)) := by
  apply matExt; intro i j
  dsimp [matMul, matAdd]
  rw [f2Sum_add]
  congr 1
  · apply f2Sum_congr; intro k
    have hk : k.val < c1 := k.isLt
    simp [matHcat, matTranspose, hk]
  · apply f2Sum_congr; intro k
    have hnot : ¬ (c1 + k.val < c1) := by omega
    have hsub : c1 + k.val - c1 = k.val := by omega
    simp [matHcat, matTranspose, hnot, hsub]

theorem matTranspose_kron {r1 c1 r2 c2 : Nat}
    (A : F2Mat r1 c1) (B : F2Mat r2 c2) :
    matTranspose (matKron A B) = matKron (matTranspose A) (matTranspose B) := rfl

/-- Mixed-product property of Kronecker product over `GF(2)`:
    `(A ⊗ B) * (C ⊗ D) = (A * C) ⊗ (B * D)`. -/
theorem matKron_mul_mixed {r1 m1 c1 r2 m2 c2 : Nat}
    (A : F2Mat r1 m1) (B : F2Mat r2 m2) (C : F2Mat m1 c1) (D : F2Mat m2 c2) :
    matMul (matKron A B) (matKron C D) = matKron (matMul A C) (matMul B D) := by
  apply matExt; intro i j
  dsimp [matMul, matKron]
  rw [f2Sum_mul]
  let i1 := (idxPair r1 r2 i).1
  let i2 := (idxPair r1 r2 i).2
  let j1 := (idxPair c1 c2 j).1
  let j2 := (idxPair c1 c2 j).2
  have h1 : f2Sum m1 (fun k1 => f2Sum m2 (fun k2 =>
        (A i1 (idxPair m1 m2 (pairIdx m1 m2 k1 k2)).1 &&
         B i2 (idxPair m1 m2 (pairIdx m1 m2 k1 k2)).2) &&
        (C (idxPair m1 m2 (pairIdx m1 m2 k1 k2)).1 j1 &&
         D (idxPair m1 m2 (pairIdx m1 m2 k1 k2)).2 j2))) =
      f2Sum m1 (fun k1 => f2Sum m2 (fun k2 =>
        (A i1 k1 && C k1 j1) && (B i2 k2 && D k2 j2))) := by
    apply f2Sum_congr; intro k1
    apply f2Sum_congr; intro k2
    rw [idxPair_pairIdx_fst, idxPair_pairIdx_snd]
    cases A i1 k1 <;> cases B i2 k2 <;> cases C k1 j1 <;> cases D k2 j2 <;> rfl
  rw [h1]
  have h2 : f2Sum m1 (fun k1 => f2Sum m2 (fun k2 =>
        (A i1 k1 && C k1 j1) && (B i2 k2 && D k2 j2))) =
      f2Sum m1 (fun k1 =>
        (A i1 k1 && C k1 j1) && f2Sum m2 (fun k2 => B i2 k2 && D k2 j2)) := by
    apply f2Sum_congr; intro k1
    exact f2Sum_and_const_left (A i1 k1 && C k1 j1) m2 (fun k2 => B i2 k2 && D k2 j2)
  rw [h2]
  exact f2Sum_and_const_right m1 (fun k1 => A i1 k1 && C k1 j1) _

/-! ## Section 2: Hypergraph Product (HGP) CSS Codes -/

/-- Number of physical qubits in `HGP(H1, H2)` for `H1 ∈ F_2^{r1 × n1}`, `H2 ∈ F_2^{r2 × n2}`. -/
def hgpQubits (r1 n1 r2 n2 : Nat) : Nat := n1 * n2 + r1 * r2

/-- X parity-check matrix `H_X = [H1 ⊗ I_{n2} | I_{r1} ⊗ H2^T]` of shape `(r1 * n2) × (n1 * n2 + r1 * r2)`. -/
def hgpHX {r1 n1 r2 n2 : Nat} (H1 : F2Mat r1 n1) (H2 : F2Mat r2 n2) :
    F2Mat (r1 * n2) (n1 * n2 + r1 * r2) :=
  matHcat (matKron H1 (matId n2)) (matKron (matId r1) (matTranspose H2))

/-- Z parity-check matrix `H_Z = [I_{n1} ⊗ H2 | H1^T ⊗ I_{r2}]` of shape `(n1 * r2) × (n1 * n2 + r1 * r2)`. -/
def hgpHZ {r1 n1 r2 n2 : Nat} (H1 : F2Mat r1 n1) (H2 : F2Mat r2 n2) :
    F2Mat (n1 * r2) (n1 * n2 + r1 * r2) :=
  matHcat (matKron (matId n1) H2) (matKron (matTranspose H1) (matId r2))

theorem matTranspose_id (n : Nat) : matTranspose (matId n) = matId n := by
  apply matExt; intro i j
  dsimp [matTranspose, matId]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := fun e => h e.symm
    simp [h, h']

/-- **Universal Hypergraph Product CSS Commutation Theorem (Tillich–Zémor)**:
    For ALL dimensions `r1, n1, r2, n2` and ALL binary parity-check matrices
    `H1 : F2Mat r1 n1` and `H2 : F2Mat r2 n2`, `H_X * H_Z^T = 0` over `GF(2)`. -/
theorem hgp_css_commute {r1 n1 r2 n2 : Nat} (H1 : F2Mat r1 n1) (H2 : F2Mat r2 n2) :
    cssCommutes (hgpHX H1 H2) (hgpHZ H1 H2) := by
  unfold cssCommutes hgpHX hgpHZ
  rw [matHcat_mul_transpose]
  rw [matTranspose_kron, matTranspose_kron, matTranspose_transpose, matTranspose_id, matTranspose_id]
  rw [matKron_mul_mixed, matKron_mul_mixed]
  rw [matMul_id_right, matMul_id_left, matMul_id_left, matMul_id_right]
  exact matAdd_self (matKron H1 (matTranspose H2))

/-- Dual symmetry: `H_Z * H_X^T = 0` holds for every HGP code as well. -/
theorem hgp_css_commute_symm {r1 n1 r2 n2 : Nat} (H1 : F2Mat r1 n1) (H2 : F2Mat r2 n2) :
    cssCommutes (hgpHZ H1 H2) (hgpHX H1 H2) :=
  cssCommutes_symm (hgp_css_commute H1 H2)

/-- Exact integer CSS dimension lower-bound identity for HGP codes:
    `(n1 * n2 + r1 * r2) - r1 * n2 - n1 * r2 = (n1 - r1) * (n2 - r2)`. -/
theorem hgp_css_k_identity (r1 n1 r2 n2 : Nat) :
    ((hgpQubits r1 n1 r2 n2 : Int) - (r1 * n2 : Int) - (n1 * r2 : Int)) =
      ((n1 : Int) - (r1 : Int)) * ((n2 : Int) - (r2 : Int)) := by
  unfold hgpQubits
  grind

/-- Exact row weight of `H_X = [H1 ⊗ I_{n2} | I_{r1} ⊗ H2^T]` at check `(c1, v2)`:
    equals `rowWeight H1 c1 + colWeight H2 v2`, preserving LDPC sparsity. -/
theorem hgp_hx_rowWeight {r1 n1 r2 n2 : Nat} (H1 : F2Mat r1 n1) (H2 : F2Mat r2 n2)
    (i : Fin (r1 * n2)) :
    rowWeight (hgpHX H1 H2) i =
      rowWeight H1 (idxPair r1 n2 i).1 + colWeight H2 (idxPair r1 n2 i).2 := by
  unfold rowWeight colWeight hgpHX
  rw [f2Weight_add]
  let c1 := (idxPair r1 n2 i).1
  let v2 := (idxPair r1 n2 i).2
  have hL : f2Weight (n1 * n2) (fun j => matHcat (matKron H1 (matId n2))
        (matKron (matId r1) (matTranspose H2)) i
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
      f2Weight n1 (fun u1 => H1 c1 u1) := by
    have hfun : f2Weight (n1 * n2) (fun j => matHcat (matKron H1 (matId n2))
          (matKron (matId r1) (matTranspose H2)) i
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩) =
        f2Weight (n1 * n2) (fun j =>
          H1 c1 (idxPair n1 n2 j).1 && decide (v2 = (idxPair n1 n2 j).2)) := by
      apply f2Weight_congr; intro j
      simp [matHcat, matKron, matId, j.isLt, c1, v2]
    rw [hfun, f2Weight_mul_prod n1 n2 (fun u1 u2 => H1 c1 u1 && decide (v2 = u2))]
    have hsum : ∀ (m : Nat) (g : Fin m → F2),
        sumNatFin m (fun u1 => f2Weight n2 (fun u2 => g u1 && decide (v2 = u2))) =
        f2Weight m g := by
      intro m g
      induction m with
      | zero => rfl
      | succ m ihm =>
        simp only [sumNatFin, f2Weight]
        have hhd : f2Weight n2 (fun u2 => g ⟨0, Nat.zero_lt_succ m⟩ && decide (v2 = u2)) =
            if g ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0 := by
          rw [f2Weight_and_const_left]
          have hd : f2Weight n2 (fun u2 => decide (v2 = u2)) = 1 := by
            simpa using f2Weight_delta_left v2 (fun _ => true)
          rw [hd]
        rw [hhd, ihm (fun u1 => g ⟨u1.val + 1, Nat.succ_lt_succ u1.isLt⟩)]
    exact hsum n1 (H1 c1)
  have hR : f2Weight (r1 * r2) (fun j => matHcat (matKron H1 (matId n2))
        (matKron (matId r1) (matTranspose H2)) i
        ⟨n1 * n2 + j.val, Nat.add_lt_add_left j.isLt _⟩) =
      f2Weight r2 (fun d2 => H2 d2 v2) := by
    have hfun : f2Weight (r1 * r2) (fun j => matHcat (matKron H1 (matId n2))
          (matKron (matId r1) (matTranspose H2)) i
          ⟨n1 * n2 + j.val, Nat.add_lt_add_left j.isLt _⟩) =
        f2Weight (r1 * r2) (fun j =>
          decide (c1 = (idxPair r1 r2 j).1) && H2 (idxPair r1 r2 j).2 v2) := by
      apply f2Weight_congr; intro j
      have hnot : ¬ (n1 * n2 + j.val < n1 * n2) := by omega
      have hsub : n1 * n2 + j.val - n1 * n2 = j.val := by omega
      simp [matHcat, matKron, matId, matTranspose, hnot, hsub, c1, v2]
    rw [hfun, f2Weight_mul_prod r1 r2 (fun d1 d2 => decide (c1 = d1) && H2 d2 v2)]
    rw [sumNatFin_single c1]
    · simp
    · intro d1 hd1
      rw [decide_eq_false (fun e => hd1 e.symm)]
      change f2Weight r2 (fun _ => false) = 0
      exact f2Weight_false r2
  rw [hL, hR]

/-! ## Section 3: Bivariate Bicycle (BB) CSS Codes -/

/-- X parity-check matrix `H_X = [A | B]` of shape `N × (N + N)`. -/
def bbHX {N : Nat} (A B : F2Mat N N) : F2Mat N (N + N) :=
  matHcat A B

/-- Z parity-check matrix `H_Z = [B^T | A^T]` of shape `N × (N + N)`. -/
def bbHZ {N : Nat} (A B : F2Mat N N) : F2Mat N (N + N) :=
  matHcat (matTranspose B) (matTranspose A)

/-- **Universal Bivariate Bicycle CSS Commutation Theorem**:
    For ANY square `GF(2)` matrices `A, B : F2Mat N N` with `A * B = B * A`,
    `H_X = [A | B]` and `H_Z = [B^T | A^T]` satisfy `H_X * H_Z^T = 0`. -/
theorem bb_css_commute {N : Nat} (A B : F2Mat N N) (hcomm : matMul A B = matMul B A) :
    cssCommutes (bbHX A B) (bbHZ A B) := by
  unfold cssCommutes bbHX bbHZ
  rw [matHcat_mul_transpose, matTranspose_transpose, matTranspose_transpose, hcomm]
  exact matAdd_self (matMul B A)

/-- Cyclic shift power `S_k^s` on `Z_k`: entry `(i, j)` is `1` iff `(i + s) mod k = j`. -/
def shiftPowMat (k s : Nat) : F2Mat k k :=
  fun i j => decide ((i.val + s) % k = j.val)

theorem shiftPowMat_zero (k : Nat) : shiftPowMat k 0 = matId k := by
  apply matExt; intro i j
  dsimp [shiftPowMat, matId]
  have hmod : i.val % k = i.val := Nat.mod_eq_of_lt i.isLt
  by_cases h : i = j
  · subst h
    simp [Nat.mod_eq_of_lt i.isLt]
  · have h' : i.val % k ≠ j.val := by
      rw [hmod]
      exact fun e => h (Fin.ext e)
    rw [decide_eq_false h', decide_eq_false h]

theorem shiftPowMat_mul {k : Nat} (a b : Nat) :
    matMul (shiftPowMat k a) (shiftPowMat k b) = shiftPowMat k (a + b) := by
  apply matExt; intro i j
  cases k with
  | zero => exact Fin.elim0 i
  | succ k' =>
    let p : Fin (k' + 1) := ⟨(i.val + a) % (k' + 1), Nat.mod_lt _ (Nat.zero_lt_succ k')⟩
    have hrewrite : (fun t : Fin (k' + 1) => shiftPowMat (k' + 1) a i t && shiftPowMat (k' + 1) b t j) =
        (fun t : Fin (k' + 1) => decide (p = t) && shiftPowMat (k' + 1) b t j) := by
      funext t
      dsimp [shiftPowMat, p]
      by_cases h : (i.val + a) % (k' + 1) = t.val
      · simp [h]
      · have hp : p ≠ t := fun e => h (congrArg Fin.val e)
        have : ¬ ((⟨(i.val + a) % (k' + 1), Nat.mod_lt _ (Nat.zero_lt_succ k')⟩ : Fin (k' + 1)) = t) := hp
        simp [h, this]
    dsimp [matMul]
    rw [hrewrite, f2Sum_delta_left]
    dsimp [shiftPowMat, p]
    have hmod : ((i.val + a) % (k' + 1) + b) % (k' + 1) = (i.val + (a + b)) % (k' + 1) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    exact congrArg (fun x => decide (x = j.val)) hmod

/-- Bivariate cyclic monomial `x^a y^b = S_l^a ⊗ S_m^b` on `Z_l × Z_m`. -/
def bbMonomial (l m a b : Nat) : F2Mat (l * m) (l * m) :=
  matKron (shiftPowMat l a) (shiftPowMat m b)

theorem bbMonomial_mul (l m a b c d : Nat) :
    matMul (bbMonomial l m a b) (bbMonomial l m c d) =
      bbMonomial l m (a + c) (b + d) := by
  unfold bbMonomial
  rw [matKron_mul_mixed, shiftPowMat_mul, shiftPowMat_mul]

theorem bbMonomial_comm (l m a b c d : Nat) :
    matMul (bbMonomial l m a b) (bbMonomial l m c d) =
      matMul (bbMonomial l m c d) (bbMonomial l m a b) := by
  rw [bbMonomial_mul, bbMonomial_mul, Nat.add_comm a c, Nat.add_comm b d]

/-- Bivariate polynomial matrix `∑_{(a,b) ∈ terms} x^a y^b` over `GF(2)[x,y]/(x^l-1, y^m-1)`. -/
def bbPolyMat (l m : Nat) : List (Nat × Nat) → F2Mat (l * m) (l * m)
  | [] => matZero (l * m) (l * m)
  | (a, b) :: rest => matAdd (bbMonomial l m a b) (bbPolyMat l m rest)

theorem bbMonomial_comm_poly (l m a b : Nat) (q : List (Nat × Nat)) :
    matMul (bbMonomial l m a b) (bbPolyMat l m q) =
      matMul (bbPolyMat l m q) (bbMonomial l m a b) := by
  induction q with
  | nil =>
    simp only [bbPolyMat]
    rw [matMul_zero_right, matMul_zero_left]
  | cons hd tl ih =>
    rcases hd with ⟨c, d⟩
    simp only [bbPolyMat]
    rw [matMul_add_right, matMul_add_left, bbMonomial_comm, ih]

/-- **Universal Bivariate Polynomial Commutativity Theorem**:
    Every pair of bivariate polynomials `p, q` over `GF(2)[x, y]/(x^l - 1, y^m - 1)` commutes. -/
theorem bbPolyMat_comm (l m : Nat) (p q : List (Nat × Nat)) :
    matMul (bbPolyMat l m p) (bbPolyMat l m q) =
      matMul (bbPolyMat l m q) (bbPolyMat l m p) := by
  induction p with
  | nil =>
    simp only [bbPolyMat]
    rw [matMul_zero_left, matMul_zero_right]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [bbPolyMat]
    rw [matMul_add_left, matMul_add_right, bbMonomial_comm_poly, ih]

/-- **Universal Bivariate Bicycle Polynomial CSS Commutation Theorem**:
    For ALL torus dimensions `l, m` and ALL polynomials `A, B ∈ GF(2)[x,y]/(x^l-1, y^m-1)`,
    `H_X = [A | B]` and `H_Z = [B^T | A^T]` strictly commute (`H_X * H_Z^T = 0`). -/
theorem bb_poly_css_commute (l m : Nat) (p q : List (Nat × Nat)) :
    cssCommutes (bbHX (bbPolyMat l m p) (bbPolyMat l m q))
                (bbHZ (bbPolyMat l m p) (bbPolyMat l m q)) :=
  bb_css_commute (bbPolyMat l m p) (bbPolyMat l m q) (bbPolyMat_comm l m p q)

theorem bb_hx_rowWeight {N : Nat} (A B : F2Mat N N) (i : Fin N) :
    rowWeight (bbHX A B) i = rowWeight A i + rowWeight B i := by
  unfold rowWeight bbHX
  rw [f2Weight_add]
  congr 1
  · apply f2Weight_congr; intro j; simp [matHcat, j.isLt]
  · apply f2Weight_congr; intro j
    have hnot : ¬ (N + j.val < N) := by omega
    have hsub : N + j.val - N = j.val := by omega
    simp [matHcat, hnot, hsub]

theorem bbMonomial_rowWeight_le (l m a b : Nat) (i : Fin (l * m)) :
    rowWeight (bbMonomial l m a b) i ≤ 1 := by
  unfold rowWeight bbMonomial matKron
  dsimp only
  rw [f2Weight_mul_prod l m (fun j1 j2 =>
    shiftPowMat l a (idxPair l m i).1 j1 && shiftPowMat m b (idxPair l m i).2 j2)]
  cases l with
  | zero => exact Fin.elim0 (idxPair 0 m i).1
  | succ l' =>
    cases m with
    | zero => exact Fin.elim0 (idxPair (l' + 1) 0 i).2
    | succ m' =>
      let i1 := (idxPair (l' + 1) (m' + 1) i).1
      let i2 := (idxPair (l' + 1) (m' + 1) i).2
      let q1 : Fin (l' + 1) := ⟨(i1.val + a) % (l' + 1), Nat.mod_lt _ (Nat.zero_lt_succ l')⟩
      let q2 : Fin (m' + 1) := ⟨(i2.val + b) % (m' + 1), Nat.mod_lt _ (Nat.zero_lt_succ m')⟩
      rw [sumNatFin_single q1]
      · have hq1 : shiftPowMat (l' + 1) a i1 q1 = true := by
          dsimp [shiftPowMat, q1]; exact decide_eq_true rfl
        rw [f2Weight_congr (g := fun j2 => decide (q2 = j2) && true)]
        · rw [f2Weight_delta_left]
          exact Nat.le_refl 1
        · intro j2
          rw [hq1, Bool.true_and, Bool.and_true]
          dsimp [shiftPowMat, q2, i2]
          by_cases h : (i2.val + b) % (m' + 1) = j2.val
          · have heq : q2 = j2 := Fin.ext h
            rw [decide_eq_true h, decide_eq_true heq]
          · have hne : q2 ≠ j2 := fun e => h (congrArg Fin.val e)
            rw [decide_eq_false h, decide_eq_false hne]
      · intro j1 hj1
        have hne : (i1.val + a) % (l' + 1) ≠ j1.val := fun e => hj1 (Fin.ext e.symm)
        have hfalse : shiftPowMat (l' + 1) a i1 j1 = false := by
          dsimp [shiftPowMat]; exact decide_eq_false hne
        rw [hfalse]
        change f2Weight (m' + 1) (fun _ => false) = 0
        exact f2Weight_false (m' + 1)

theorem bbPolyMat_rowWeight_le (l m : Nat) (terms : List (Nat × Nat)) (i : Fin (l * m)) :
    rowWeight (bbPolyMat l m terms) i ≤ terms.length := by
  induction terms with
  | nil =>
    simp only [bbPolyMat, List.length_nil, rowWeight, matZero]
    rw [f2Weight_false]
    exact Nat.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [bbPolyMat, List.length_cons]
    have hxor := f2Weight_xor_le (l * m) (fun j => bbMonomial l m a b i j) (fun j => bbPolyMat l m tl i j)
    have hmon := bbMonomial_rowWeight_le l m a b i
    unfold rowWeight matAdd at *
    omega

/-- Any pair of polynomials `p, q` produces BB parity checks of weight `≤ p.length + q.length`
    regardless of blocklength `2 * l * m`. -/
theorem bb_poly_hx_rowWeight_le (l m : Nat) (p q : List (Nat × Nat)) (i : Fin (l * m)) :
    rowWeight (bbHX (bbPolyMat l m p) (bbPolyMat l m q)) i ≤ p.length + q.length := by
  rw [bb_hx_rowWeight]
  exact Nat.add_le_add (bbPolyMat_rowWeight_le l m p i) (bbPolyMat_rowWeight_le l m q i)

/-! ## Section 4: Strict Constant-Rate Encoding Advantage over Surface Codes -/

/-- Rotated 2D surface code `[[d^2, 1, d]]` physical qubit count (`k / n = 1 / d^2 -> 0`). -/
def surfaceCodeN (d : Nat) : Nat := d * d

/-- Rotated 2D surface code logical qubit count (`k = 1`). -/
def surfaceCodeK : Nat := 1

/-- Exact division-free rate comparison: `k1 / n1 > k2 / n2` iff `k1 * n2 > k2 * n1`. -/
def strictlyHigherRate (k1 n1 k2 n2 : Nat) : Prop := k1 * n2 > k2 * n1

/-- Any constant-rate code family (`cDen * k ≥ cNum * n`) strictly outperforms
    the 2D surface code `[[d^2, 1, d]]` for all distances `d` with `cNum * d^2 > cDen`. -/
theorem const_rate_beats_surface {k n cNum cDen d : Nat}
    (hn : 0 < n) (hrate : cDen * k ≥ cNum * n) (hd : cNum * surfaceCodeN d > cDen) :
    strictlyHigherRate k n surfaceCodeK (surfaceCodeN d) := by
  unfold strictlyHigherRate surfaceCodeK
  have h1 : cNum * (n * surfaceCodeN d) ≤ cDen * (k * surfaceCodeN d) := by
    calc cNum * (n * surfaceCodeN d)
        = (cNum * n) * surfaceCodeN d := (Nat.mul_assoc _ _ _).symm
      _ ≤ (cDen * k) * surfaceCodeN d := Nat.mul_le_mul_right _ hrate
      _ = cDen * (k * surfaceCodeN d) := Nat.mul_assoc _ _ _
  have h2 : cDen * n < cNum * (n * surfaceCodeN d) := by
    calc cDen * n
        < (cNum * surfaceCodeN d) * n := Nat.mul_lt_mul_of_pos_right hd hn
      _ = cNum * (n * surfaceCodeN d) := by rw [Nat.mul_comm n (surfaceCodeN d), Nat.mul_assoc]
  have h3 : cDen * n < cDen * (k * surfaceCodeN d) := Nat.lt_of_lt_of_le h2 h1
  have h4 : n < k * surfaceCodeN d := Nat.lt_of_mul_lt_mul_left h3
  simpa [Nat.one_mul] using h4

/-- Constant-rate HGP codes (`k_c / n_c ≥ cNum / cDen`, `r_c ≤ n_c`) maintain a strictly positive
    asymptotic quantum rate `k_hgp / n_hgp ≥ cNum^2 / (2 * cDen^2)` and beat surface codes for all
    `d` with `cNum^2 * d^2 > 2 * cDen^2`. -/
theorem hgp_const_rate_beats_surface {r1 n1 k1 r2 n2 k2 kHgp cNum cDen d : Nat}
    (hn1 : 0 < n1) (hn2 : 0 < n2)
    (hr1 : r1 ≤ n1) (hr2 : r2 ≤ n2)
    (hk1 : cDen * k1 ≥ cNum * n1) (hk2 : cDen * k2 ≥ cNum * n2)
    (hkHgp : kHgp ≥ k1 * k2)
    (hd : (cNum * cNum) * surfaceCodeN d > 2 * cDen * cDen) :
    strictlyHigherRate kHgp (hgpQubits r1 n1 r2 n2) surfaceCodeK (surfaceCodeN d) := by
  have hnHgpPos : 0 < hgpQubits r1 n1 r2 n2 := by
    unfold hgpQubits
    exact Nat.lt_of_lt_of_le (Nat.mul_pos hn1 hn2) (Nat.le_add_right _ _)
  have hnLe : hgpQubits r1 n1 r2 n2 ≤ 2 * (n1 * n2) := by
    unfold hgpQubits
    have hrr : r1 * r2 ≤ n1 * n2 := Nat.mul_le_mul hr1 hr2
    omega
  have hrate : (cNum * cNum) * hgpQubits r1 n1 r2 n2 ≤ (2 * cDen * cDen) * kHgp := by
    calc (cNum * cNum) * hgpQubits r1 n1 r2 n2
        ≤ (cNum * cNum) * (2 * (n1 * n2)) := Nat.mul_le_mul_left _ hnLe
      _ = 2 * ((cNum * n1) * (cNum * n2)) := by grind
      _ ≤ 2 * ((cDen * k1) * (cDen * k2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk1 hk2)
      _ = (2 * cDen * cDen) * (k1 * k2) := by grind
      _ ≤ (2 * cDen * cDen) * kHgp := Nat.mul_le_mul_left _ hkHgp
  exact const_rate_beats_surface hnHgpPos hrate hd

theorem hgp_45_9_3_beats_surface_9_1_3 :
    strictlyHigherRate 9 45 surfaceCodeK (surfaceCodeN 3) := by
  unfold strictlyHigherRate surfaceCodeK surfaceCodeN; decide

theorem hgp_58_16_3_beats_surface_9_1_3 :
    strictlyHigherRate 16 58 surfaceCodeK (surfaceCodeN 3) := by
  unfold strictlyHigherRate surfaceCodeK surfaceCodeN; decide

theorem bb_18_4_4_beats_surface_16_1_4 :
    strictlyHigherRate 4 18 surfaceCodeK (surfaceCodeN 4) := by
  unfold strictlyHigherRate surfaceCodeK surfaceCodeN; decide

theorem bb_18_4_4_beats_surface_9_1_3 :
    strictlyHigherRate 4 18 surfaceCodeK (surfaceCodeN 3) := by
  unfold strictlyHigherRate surfaceCodeK surfaceCodeN; decide

theorem bb_72_12_6_beats_surface_36_1_6 :
    strictlyHigherRate 12 72 surfaceCodeK (surfaceCodeN 6) := by
  unfold strictlyHigherRate surfaceCodeK surfaceCodeN; decide

theorem bb_72_12_6_beats_surface_25_1_5 :
    strictlyHigherRate 12 72 surfaceCodeK (surfaceCodeN 5) := by
  unfold strictlyHigherRate surfaceCodeK surfaceCodeN; decide

theorem bb_144_12_12_beats_surface_144_1_12 :
    strictlyHigherRate 12 144 surfaceCodeK (surfaceCodeN 12) := by
  unfold strictlyHigherRate surfaceCodeK surfaceCodeN; decide

/-! ## Section 5: Concrete Verified HGP & BB Code Instances -/

/-- Exact vector dot product over `GF(2)`. -/
def f2Dot (n : Nat) (u v : Fin n → F2) : F2 :=
  f2Sum n (fun j => u j && v j)

/-- Helper: build an `F2` indicator vector from a list of qubit indices. -/
def vecOfIndices (n : Nat) (idxs : List Nat) : Fin n → F2 :=
  fun j => decide (j.val ∈ idxs)

/-- Check that `v` commutes with every row of parity-check matrix `H` (`H * v = 0`). -/
def inKernelBool {r n : Nat} (H : F2Mat r n) (v : Fin n → F2) : Bool :=
  (List.finRange r).all (fun i => !f2Dot n (H i) v)

theorem inKernelBool_sound {r n : Nat} (H : F2Mat r n) (v : Fin n → F2)
    (h : inKernelBool H v = true) : ∀ i : Fin r, f2Dot n (H i) v = false := by
  intro i
  unfold inKernelBool at h
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  cases hx : f2Dot n (H i) v
  · rfl
  · simp [hx] at hi

/-- Check exact row dependency `∑_{i ∈ rows} H[i] = 0`. -/
def isRowDepBool {r n : Nat} (H : F2Mat r n) (rows : List Nat) : Bool :=
  (List.finRange n).all (fun j => !f2Sum r (fun i => decide (i.val ∈ rows) && H i j))

theorem isRowDepBool_sound {r n : Nat} (H : F2Mat r n) (rows : List Nat)
    (h : isRowDepBool H rows = true) :
    ∀ j : Fin n, f2Sum r (fun i => decide (i.val ∈ rows) && H i j) = false := by
  intro j
  unfold isRowDepBool at h
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  cases hx : f2Sum r (fun i => decide (i.val ∈ rows) && H i j)
  · rfl
  · simp [hx] at hj

/-- Canonical symplectic pairs `(LX_a, LZ_b)` with `⟨LX_a, LZ_b⟩ = δ_{ab}` are guaranteed
    `GF(2)`-linearly independent (forcing `k ≥ num_pairs`). -/
theorem canonicalPairs_imply_independent {n k : Nat}
    (lx lz : Fin k → Fin n → F2)
    (hpair : ∀ a b : Fin k, f2Dot n (lx a) (lz b) = decide (a = b))
    (c : Fin k → F2)
    (hsum : ∀ j : Fin n, f2Sum k (fun a => c a && lx a j) = false) :
    ∀ b : Fin k, c b = false := by
  intro b
  have hzero : f2Sum n (fun j => f2Sum k (fun a => c a && lx a j) && lz b j) = false := by
    rw [f2Sum_congr (g := fun _ => false) (fun j => by rw [hsum j]; rfl)]
    exact f2Sum_false n
  have hswap : f2Sum n (fun j => f2Sum k (fun a => c a && lx a j) && lz b j) = c b := by
    calc f2Sum n (fun j => f2Sum k (fun a => c a && lx a j) && lz b j)
        = f2Sum n (fun j => f2Sum k (fun a => (c a && lx a j) && lz b j)) := by
            apply f2Sum_congr; intro j
            exact (f2Sum_and_const_right k (fun a => c a && lx a j) (lz b j)).symm
      _ = f2Sum k (fun a => f2Sum n (fun j => (c a && lx a j) && lz b j)) := f2Sum_swap n k _
      _ = f2Sum k (fun a => c a && f2Dot n (lx a) (lz b)) := by
            apply f2Sum_congr; intro a
            unfold f2Dot
            have : (fun j => (c a && lx a j) && lz b j) = (fun j => c a && (lx a j && lz b j)) := by
              funext j; exact Bool.and_assoc (c a) (lx a j) (lz b j)
            rw [this]
            exact f2Sum_and_const_left (c a) n (fun j => lx a j && lz b j)
      _ = f2Sum k (fun a => c a && decide (a = b)) := by
            apply f2Sum_congr; intro a; rw [hpair a b]
      _ = c b := f2Sum_delta_right b c
  rw [hswap] at hzero
  exact hzero

/-! ### Instance 1: `HGP(rep3, rep3)` = `[[18, 2, 3]]` (3×3 Toric Code) -/

/-- Cyclic `[3, 1, 3]` repetition code parity-check matrix. -/
def rep3Mat : F2Mat 3 3
  | 0, 0 => true  | 0, 1 => true  | 0, 2 => false
  | 1, 0 => false | 1, 1 => true  | 1, 2 => true
  | 2, 0 => true  | 2, 1 => false | 2, 2 => true

def hgp18HX : F2Mat 9 18 := hgpHX rep3Mat rep3Mat
def hgp18HZ : F2Mat 9 18 := hgpHZ rep3Mat rep3Mat

theorem hgp18_n : hgpQubits 3 3 3 3 = 18 := rfl

/-- Exact CSS commutation for `HGP(rep3, rep3)` (`[[18, 2, 3]]`), instantiated directly from
    the universal theorem `hgp_css_commute`. -/
theorem hgp18_css_commute : cssCommutes hgp18HX hgp18HZ :=
  hgp_css_commute rep3Mat rep3Mat

/-- Every row of `rep3Mat` has weight `2`, and every column of `rep3Mat` has weight `2`. -/
theorem rep3_rowWeight_2 : ∀ i : Fin 3, rowWeight rep3Mat i = 2 := by decide
theorem rep3_colWeight_2 : ∀ j : Fin 3, colWeight rep3Mat j = 2 := by decide

/-- Every X check of `[[18, 2, 3]]` has exact weight `4` (directly from `hgp_hx_rowWeight`). -/
theorem hgp18_hx_weight_4 : ∀ i : Fin 9, rowWeight hgp18HX i = 4 := by
  intro i
  unfold hgp18HX
  rw [hgp_hx_rowWeight rep3Mat rep3Mat i, rep3_rowWeight_2, rep3_colWeight_2]

/-- Both `H_X` and `H_Z` satisfy the full-row-sum dependency `∑_{i=0..8} H[i] = 0`,
    proving `rank(H_X) ≤ 8` and `rank(H_Z) ≤ 8`. -/
theorem hgp18_hx_row_dep :
    ∀ j : Fin 18, f2Sum 9 (fun i => decide (i.val ∈ [0,1,2,3,4,5,6,7,8]) && hgp18HX i j) = false :=
  isRowDepBool_sound hgp18HX [0,1,2,3,4,5,6,7,8] (by decide)

theorem hgp18_hz_row_dep :
    ∀ j : Fin 18, f2Sum 9 (fun i => decide (i.val ∈ [0,1,2,3,4,5,6,7,8]) && hgp18HZ i j) = false :=
  isRowDepBool_sound hgp18HZ [0,1,2,3,4,5,6,7,8] (by decide)

/-- Canonical logical operators for `[[18, 2, 3]]` (`weight = 3`). -/
def hgp18LX : Fin 2 → Fin 18 → F2
  | 0 => vecOfIndices 18 [0, 1, 2]
  | 1 => vecOfIndices 18 [9, 12, 15]

def hgp18LZ : Fin 2 → Fin 18 → F2
  | 0 => vecOfIndices 18 [0, 3, 6]
  | 1 => vecOfIndices 18 [9, 10, 11]

theorem hgp18_LX_commute_HZ : ∀ a : Fin 2, ∀ i : Fin 9, f2Dot 18 (hgp18HZ i) (hgp18LX a) = false := by
  intro ⟨a, ha⟩
  match a with
  | 0 => exact inKernelBool_sound hgp18HZ (hgp18LX 0) (by decide)
  | 1 => exact inKernelBool_sound hgp18HZ (hgp18LX 1) (by decide)
  | k + 2 => omega

theorem hgp18_LZ_commute_HX : ∀ a : Fin 2, ∀ i : Fin 9, f2Dot 18 (hgp18HX i) (hgp18LZ a) = false := by
  intro ⟨a, ha⟩
  match a with
  | 0 => exact inKernelBool_sound hgp18HX (hgp18LZ 0) (by decide)
  | 1 => exact inKernelBool_sound hgp18HX (hgp18LZ 1) (by decide)
  | k + 2 => omega

theorem hgp18_symplectic_pairs :
    ∀ a b : Fin 2, f2Dot 18 (hgp18LX a) (hgp18LZ b) = decide (a = b) := by
  decide

/-! ### Instance 2: `HGP(ham6, ham6)` = `[[45, 9, 3]]` and `HGP(ham7, ham7)` = `[[58, 16, 3]]` -/

/-- Shortened Hamming `[6, 3, 3]` parity-check matrix. -/
def ham6Mat : F2Mat 3 6
  | 0, 0 => true  | 0, 1 => false | 0, 2 => false | 0, 3 => true  | 0, 4 => true  | 0, 5 => false
  | 1, 0 => false | 1, 1 => true  | 1, 2 => false | 1, 3 => true  | 1, 4 => false | 1, 5 => true
  | 2, 0 => false | 2, 1 => false | 2, 2 => true  | 2, 3 => false | 2, 4 => true  | 2, 5 => true

/-- Hamming `[7, 4, 3]` parity-check matrix. -/
def ham7Mat : F2Mat 3 7
  | 0, 0 => true  | 0, 1 => false | 0, 2 => false | 0, 3 => true  | 0, 4 => true  | 0, 5 => false | 0, 6 => true
  | 1, 0 => false | 1, 1 => true  | 1, 2 => false | 1, 3 => true  | 1, 4 => false | 1, 5 => true  | 1, 6 => true
  | 2, 0 => false | 2, 1 => false | 2, 2 => true  | 2, 3 => false | 2, 4 => true  | 2, 5 => true  | 2, 6 => true

theorem hgp45_n : hgpQubits 3 6 3 6 = 45 := rfl
theorem hgp45_k_lb : (6 - 3) * (6 - 3) = 9 := rfl
theorem hgp45_css_commute : cssCommutes (hgpHX ham6Mat ham6Mat) (hgpHZ ham6Mat ham6Mat) :=
  hgp_css_commute ham6Mat ham6Mat

theorem hgp58_n : hgpQubits 3 7 3 7 = 58 := rfl
theorem hgp58_k_lb : (7 - 3) * (7 - 3) = 16 := rfl
theorem hgp58_css_commute : cssCommutes (hgpHX ham7Mat ham7Mat) (hgpHZ ham7Mat ham7Mat) :=
  hgp_css_commute ham7Mat ham7Mat

/-! ### Instance 3: Connected Bivariate Bicycle `BB-18` = `[[18, 4, 4]]` -/

/-- `A = 1 + x + y` over `GF(2)[x, y]/(x^3 - 1, y^3 - 1)`. -/
def bb18A : List (Nat × Nat) := [(0, 0), (1, 0), (0, 1)]
/-- `B = 1 + x^2 + y^2` over `GF(2)[x, y]/(x^3 - 1, y^3 - 1)`. -/
def bb18B : List (Nat × Nat) := [(0, 0), (2, 0), (0, 2)]

def bb18HX : F2Mat 9 18 := bbHX (bbPolyMat 3 3 bb18A) (bbPolyMat 3 3 bb18B)
def bb18HZ : F2Mat 9 18 := bbHZ (bbPolyMat 3 3 bb18A) (bbPolyMat 3 3 bb18B)

theorem bb18_n : 3 * 3 + 3 * 3 = 18 := rfl

/-- Exact CSS commutation for `[[18, 4, 4]]` BB code via `bb_poly_css_commute`. -/
theorem bb18_css_commute : cssCommutes bb18HX bb18HZ :=
  bb_poly_css_commute 3 3 bb18A bb18B

/-- Check weight bound `≤ 6` directly from the universal polynomial bound. -/
theorem bb18_hx_weight_le_6 : ∀ i : Fin 9, rowWeight bb18HX i ≤ 6 :=
  bb_poly_hx_rowWeight_le 3 3 bb18A bb18B

/-- Fast exact `O(1)`-entry form of `bb18HX` verified entry-for-entry against `bbPolyMat`. -/
def bb18HXFast (i : Fin 9) (j : Fin 18) : F2 :=
  let r1 := i.val / 3
  let r2 := i.val % 3
  if j.val < 9 then
    let c1 := j.val / 3
    let c2 := j.val % 3
    xor (decide (r1 = c1 && r2 = c2))
        (xor (decide ((r1 + 1) % 3 = c1 && r2 = c2))
             (decide (r1 = c1 && (r2 + 1) % 3 = c2)))
  else
    let jj := j.val - 9
    let c1 := jj / 3
    let c2 := jj % 3
    xor (decide (r1 = c1 && r2 = c2))
        (xor (decide ((r1 + 2) % 3 = c1 && r2 = c2))
             (decide (r1 = c1 && (r2 + 2) % 3 = c2)))

theorem bb18HX_eq_fast : ∀ i : Fin 9, ∀ j : Fin 18, bb18HX i j = bb18HXFast i j := by
  decide

/-- Fast exact `O(1)`-entry form of `bb18HZ` verified entry-for-entry against `bbHZ`. -/
def bb18HZFast (i : Fin 9) (j : Fin 18) : F2 :=
  let r1 := i.val / 3
  let r2 := i.val % 3
  if j.val < 9 then
    let c1 := j.val / 3
    let c2 := j.val % 3
    xor (decide (c1 = r1 && c2 = r2))
        (xor (decide ((c1 + 2) % 3 = r1 && c2 = r2))
             (decide (c1 = r1 && (c2 + 2) % 3 = r2)))
  else
    let jj := j.val - 9
    let c1 := jj / 3
    let c2 := jj % 3
    xor (decide (c1 = r1 && c2 = r2))
        (xor (decide ((c1 + 1) % 3 = r1 && c2 = r2))
             (decide (c1 = r1 && (c2 + 1) % 3 = r2)))

theorem bb18HZ_eq_fast : ∀ i : Fin 9, ∀ j : Fin 18, bb18HZ i j = bb18HZFast i j := by
  decide

/-- Exact uniform weight `6` on every X parity check of `[[18, 4, 4]]`. -/
theorem bb18_hx_weight_eq_6 : ∀ i : Fin 9, rowWeight bb18HX i = 6 := by
  intro i
  unfold rowWeight
  rw [f2Weight_congr (g := bb18HXFast i) (fun j => bb18HX_eq_fast i j)]
  revert i
  decide

/-- Two independent row dependencies of `bb18HX` and `bb18HZ`:
    `row 3` is in `span{1,2,5,6,7}` and `row 8` is in `span{0,1,4,5,6}`,
    proving `rank(H_X) ≤ 7` and `rank(H_Z) ≤ 7` (hence `k ≥ 18 - 14 = 4`). -/
theorem bb18_hx_dep0 :
    ∀ j : Fin 18, f2Sum 9 (fun i => decide (i.val ∈ [1,2,3,5,6,7]) && bb18HX i j) = false := by
  intro j
  rw [f2Sum_congr (g := fun i => decide (i.val ∈ [1,2,3,5,6,7]) && bb18HXFast i j)
        (fun i => by rw [bb18HX_eq_fast i j])]
  exact isRowDepBool_sound bb18HXFast [1,2,3,5,6,7] (by decide) j

theorem bb18_hx_dep1 :
    ∀ j : Fin 18, f2Sum 9 (fun i => decide (i.val ∈ [0,1,4,5,6,8]) && bb18HX i j) = false := by
  intro j
  rw [f2Sum_congr (g := fun i => decide (i.val ∈ [0,1,4,5,6,8]) && bb18HXFast i j)
        (fun i => by rw [bb18HX_eq_fast i j])]
  exact isRowDepBool_sound bb18HXFast [0,1,4,5,6,8] (by decide) j

theorem bb18_hz_dep0 :
    ∀ j : Fin 18, f2Sum 9 (fun i => decide (i.val ∈ [1,2,3,5,6,7]) && bb18HZ i j) = false := by
  intro j
  rw [f2Sum_congr (g := fun i => decide (i.val ∈ [1,2,3,5,6,7]) && bb18HZFast i j)
        (fun i => by rw [bb18HZ_eq_fast i j])]
  exact isRowDepBool_sound bb18HZFast [1,2,3,5,6,7] (by decide) j

theorem bb18_hz_dep1 :
    ∀ j : Fin 18, f2Sum 9 (fun i => decide (i.val ∈ [0,1,4,5,6,8]) && bb18HZ i j) = false := by
  intro j
  rw [f2Sum_congr (g := fun i => decide (i.val ∈ [0,1,4,5,6,8]) && bb18HZFast i j)
        (fun i => by rw [bb18HZ_eq_fast i j])]
  exact isRowDepBool_sound bb18HZFast [0,1,4,5,6,8] (by decide) j

/-- Canonical 4-pair symplectic logical basis for `BB-18` `[[18, 4, 4]]`. -/
def bb18LX : Fin 4 → Fin 18 → F2
  | 0 => vecOfIndices 18 [1, 2, 3, 5, 6, 7]
  | 1 => vecOfIndices 18 [0, 1, 4, 5, 6, 8]
  | 2 => vecOfIndices 18 [0, 2, 6, 9]
  | 3 => vecOfIndices 18 [0, 1, 7, 10]

def bb18LZ : Fin 4 → Fin 18 → F2
  | 0 => vecOfIndices 18 [0, 1, 4, 5, 6, 8]
  | 1 => vecOfIndices 18 [1, 2, 3, 5, 6, 7]
  | 2 => vecOfIndices 18 [0, 1, 7, 10]
  | 3 => vecOfIndices 18 [0, 2, 6, 9]

theorem bb18_LX_commute_HZ : ∀ a : Fin 4, ∀ i : Fin 9, f2Dot 18 (bb18HZ i) (bb18LX a) = false := by
  intro a i
  unfold f2Dot
  rw [f2Sum_congr (g := fun j => bb18HZFast i j && bb18LX a j) (fun j => by rw [bb18HZ_eq_fast i j])]
  match a with
  | ⟨0, _⟩ => exact inKernelBool_sound bb18HZFast (bb18LX 0) (by decide) i
  | ⟨1, _⟩ => exact inKernelBool_sound bb18HZFast (bb18LX 1) (by decide) i
  | ⟨2, _⟩ => exact inKernelBool_sound bb18HZFast (bb18LX 2) (by decide) i
  | ⟨3, _⟩ => exact inKernelBool_sound bb18HZFast (bb18LX 3) (by decide) i
  | ⟨k + 4, hk⟩ => omega

theorem bb18_LZ_commute_HX : ∀ a : Fin 4, ∀ i : Fin 9, f2Dot 18 (bb18HX i) (bb18LZ a) = false := by
  intro a i
  unfold f2Dot
  rw [f2Sum_congr (g := fun j => bb18HXFast i j && bb18LZ a j) (fun j => by rw [bb18HX_eq_fast i j])]
  match a with
  | ⟨0, _⟩ => exact inKernelBool_sound bb18HXFast (bb18LZ 0) (by decide) i
  | ⟨1, _⟩ => exact inKernelBool_sound bb18HXFast (bb18LZ 1) (by decide) i
  | ⟨2, _⟩ => exact inKernelBool_sound bb18HXFast (bb18LZ 2) (by decide) i
  | ⟨3, _⟩ => exact inKernelBool_sound bb18HXFast (bb18LZ 3) (by decide) i
  | ⟨k + 4, hk⟩ => omega

theorem bb18_symplectic_pairs :
    ∀ a b : Fin 4, f2Dot 18 (bb18LX a) (bb18LZ b) = decide (a = b) := by
  decide

/-! ### Instance 4: Bravyi et al. `[[72, 12, 6]]` & Gross `[[144, 12, 12]]` BB Codes -/

/-- `A = x^3 + y + y^2` and `B = y^3 + x + x^2` (weight-6 checks across all `(l, m)`). -/
def bravyiA : List (Nat × Nat) := [(3, 0), (0, 1), (0, 2)]
def bravyiB : List (Nat × Nat) := [(0, 3), (1, 0), (2, 0)]

theorem bb72_n : 6 * 6 + 6 * 6 = 72 := rfl
theorem bb72_css_commute :
    cssCommutes (bbHX (bbPolyMat 6 6 bravyiA) (bbPolyMat 6 6 bravyiB))
                (bbHZ (bbPolyMat 6 6 bravyiA) (bbPolyMat 6 6 bravyiB)) :=
  bb_poly_css_commute 6 6 bravyiA bravyiB

theorem bb72_hx_weight_le_6 :
    ∀ i : Fin (6 * 6), rowWeight (bbHX (bbPolyMat 6 6 bravyiA) (bbPolyMat 6 6 bravyiB)) i ≤ 6 :=
  bb_poly_hx_rowWeight_le 6 6 bravyiA bravyiB

theorem bb144_n : 12 * 6 + 12 * 6 = 144 := rfl
theorem bb144_css_commute :
    cssCommutes (bbHX (bbPolyMat 12 6 bravyiA) (bbPolyMat 12 6 bravyiB))
                (bbHZ (bbPolyMat 12 6 bravyiA) (bbPolyMat 12 6 bravyiB)) :=
  bb_poly_css_commute 12 6 bravyiA bravyiB

theorem bb144_hx_weight_le_6 :
    ∀ i : Fin (12 * 6), rowWeight (bbHX (bbPolyMat 12 6 bravyiA) (bbPolyMat 12 6 bravyiB)) i ≤ 6 :=
  bb_poly_hx_rowWeight_le 12 6 bravyiA bravyiB

end Qua.QldpcCodeTheory
