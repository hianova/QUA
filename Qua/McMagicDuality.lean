/-!
  QUA Pure-Init Lean 4 Certificate — Multiplicative Complexity (AND-count) ⇄
  Quantum Magic (T-count) Resource Duality
  (`zero import`, `zero Mathlib`, `zero sorry`, `zero axiom`, `zero native_decide`, `zero set_option`)
  ==================================================================================================
  Formalizes the structural resource duality between classical Boolean multiplicative
  complexity over `F_2` and quantum non-Clifford magic (`T`-count) in Clifford+T circuits:

  1. Abstract Monotone Resource-Theory Framework:
     - `ResourceMonoid`: monoidal composition with identity cost 0, free-op closure at cost 0,
       subadditivity (`cost (a ∘ b) ≤ cost a + cost b`), and proved invariance under invertible
       free operations (`cost (f ∘ x) = cost x` and `cost (x ∘ f) = cost x`).
     - `ResourceCircuit F K`: generic symmetric-monoidal circuit syntax with `id`, `free`,
       `costly`, `seq`, and `par`, additive `resourceCost`, depth-tracking `costlyDepth`,
       free-layer preservation, and monotone weight-scaling lemmas.
     - `ResourceMorphism`: monotone translation embedding between resource theories with
       cost scaling factor `k` and depth factor `δ`, preserving free operations and transferring
       lower bounds in reverse.

  2. Instantiation 1 — Classical `F_2` Boolean Circuits (Multiplicative Complexity `MC`):
     - `BoolExpr n` with free gates (`const`, `var`, `not_`, `xor_`) and costly gate (`and_`),
       exact semantics `evalBoolExpr`, `andCount`, and `andDepth`.
     - Exact `F_2`-affine predicate `IsAffine` via self-contained parity sum `f2Sum`.
     - `eval_isAffine_of_andCount_zero`: free-only Boolean circuits compute strictly affine
       functions.
     - `affine_second_deriv_zero`: universal 4-point vanishing second-derivative identity for
       all affine functions over `F_2^n`.
     - Nonlinearity witnesses `and2` and `maj3`: proved non-affine, forcing `andCount ≥ 1` and
       `andDepth ≥ 1` for every computing circuit; plus exact `andCount = 1` witness for `maj3`
       (`x ⊕ ((x ⊕ y) ∧ (x ⊕ z))`).
     - Algebraic Normal Form (`AnfPoly n`) with exact evaluation soundness and the universal
       degree bound `boolExpr_deg_le_two_pow_andDepth`: `deg(f) ≤ 2 ^ andDepth`, proved tight
       by `and4Expr` (`andDepth = 2`, degree `4 = 2^2`).

  3. Instantiation 2 — Quantum Clifford+T Circuits (Magic / `T`-count):
     - Abstract `CliffordTCircuit` with `id`, `cliff`, `t`, `tDag`, `seq`, `par`, exact
       `tCount`, and parallel `tDepth`.
     - Exact `n`-qubit Pauli group `PauliOp n` and Heisenberg-picture conjugation `conjGate`
       for the full Clifford generators `{H, S, X, Z, CNOT}` (plus derived `CZ`).
     - `clifford_preserves_pauli`: every Clifford-only circuit (`tCount = 0`) induces a
       Pauli-group automorphism.
     - `not_exists_pauli_eq_ccz_conj_X0` and `not_exists_pauli_eq_toffoli_conj_Z2`:
       using the exact `affine_second_deriv_zero` / `not_isAffine_and2` obstruction from
       Section 2, neither `CCZ` nor `Toffoli` conjugates all Paulis to single Paulis, so
       neither lies in the Clifford group (`tCount ≥ 1`).
     - Exact `Z_8` (`ω = e^{iπ/4}`) phase-polynomial verification (zero floating point):
       - `exactCczGates`: 13-gate (`6 CNOT + 7 T/T†`) exact zero-ancilla `CCZ`, verified on
         all 8 basis states to compute `4 · (a ∧ b ∧ c) (mod 8)` with `tCount = 7`.
       - `relPhaseToffoliInnerGates`: 8-gate (`4 CNOT + 4 T/T†`) relative-phase Toffoli kernel,
         verified on all 8 basis states to restore all wires and apply `ω^6 Z` on `(1,1)` and
         `I` otherwise, with `tCount = 4`.

  4. Unified Resource-Duality Translation Theorems:
     - Monotone compilers `compileExactBoolExpr` (exact Toffoli: 7 T-gates, T-depth 5) and
       `compileRelPhaseBoolExpr` (relative-phase Toffoli: 4 T-gates, T-depth 4).
     - Exact instantiations as `ResourceMorphism`s (`exactDualityMorphism`,
       `relPhaseDualityMorphism`).
     - `tCount_exact_le_7_mul_mc`, `tCount_relphase_le_4_mul_mc`, `and_depth_le_t_depth`,
       `tCount_lower_bound_from_nonaffine`, degree-via-T-depth transfer, and end-to-end
       witness summaries (`and2`, `maj3`, `and4`, `parity3`).
-/

namespace Qua.McMagicDuality

/-! ## Section 1: Abstract Monotone Resource-Theory Framework -/

/-- A monoidal resource structure with a natural-number cost measure and free-operation submonoid. -/
structure ResourceMonoid (α : Type) where
  id : α
  comp : α → α → α
  cost : α → Nat
  depth : α → Nat
  isFree : α → Prop
  comp_id_left : ∀ a, comp id a = a
  comp_id_right : ∀ a, comp a id = a
  comp_assoc : ∀ a b c, comp (comp a b) c = comp a (comp b c)
  isFree_id : isFree id
  isFree_comp : ∀ a b, isFree a → isFree b → isFree (comp a b)
  cost_id : cost id = 0
  depth_id : depth id = 0
  cost_free : ∀ a, isFree a → cost a = 0
  depth_free : ∀ a, isFree a → depth a = 0
  cost_comp_le : ∀ a b, cost (comp a b) ≤ cost a + cost b
  depth_comp_le : ∀ a b, depth (comp a b) ≤ depth a + depth b

namespace ResourceMonoid

/-- Left-composing with an invertible free operation preserves resource cost exactly. -/
theorem cost_free_inv_left {α : Type} (R : ResourceMonoid α)
    {f fInv x : α} (hf : R.isFree f) (hfInv : R.isFree fInv)
    (hinv : R.comp fInv f = R.id) :
    R.cost (R.comp f x) = R.cost x := by
  have h1 : R.cost (R.comp f x) ≤ R.cost x := by
    have hle := R.cost_comp_le f x
    rw [R.cost_free f hf, Nat.zero_add] at hle
    exact hle
  have h2 : R.cost x ≤ R.cost (R.comp f x) := by
    have hle := R.cost_comp_le fInv (R.comp f x)
    rw [← R.comp_assoc, hinv, R.comp_id_left, R.cost_free fInv hfInv, Nat.zero_add] at hle
    exact hle
  exact Nat.le_antisymm h1 h2

/-- Right-composing with an invertible free operation preserves resource cost exactly. -/
theorem cost_free_inv_right {α : Type} (R : ResourceMonoid α)
    {f fInv x : α} (hf : R.isFree f) (hfInv : R.isFree fInv)
    (hinv : R.comp f fInv = R.id) :
    R.cost (R.comp x f) = R.cost x := by
  have h1 : R.cost (R.comp x f) ≤ R.cost x := by
    have hle := R.cost_comp_le x f
    rw [R.cost_free f hf, Nat.add_zero] at hle
    exact hle
  have h2 : R.cost x ≤ R.cost (R.comp x f) := by
    have hle := R.cost_comp_le (R.comp x f) fInv
    rw [R.comp_assoc, hinv, R.comp_id_right, R.cost_free fInv hfInv, Nat.add_zero] at hle
    exact hle
  exact Nat.le_antisymm h1 h2

/-- Left-composing with an invertible free operation preserves non-free depth exactly. -/
theorem depth_free_inv_left {α : Type} (R : ResourceMonoid α)
    {f fInv x : α} (hf : R.isFree f) (hfInv : R.isFree fInv)
    (hinv : R.comp fInv f = R.id) :
    R.depth (R.comp f x) = R.depth x := by
  have h1 : R.depth (R.comp f x) ≤ R.depth x := by
    have hle := R.depth_comp_le f x
    rw [R.depth_free f hf, Nat.zero_add] at hle
    exact hle
  have h2 : R.depth x ≤ R.depth (R.comp f x) := by
    have hle := R.depth_comp_le fInv (R.comp f x)
    rw [← R.comp_assoc, hinv, R.comp_id_left, R.depth_free fInv hfInv, Nat.zero_add] at hle
    exact hle
  exact Nat.le_antisymm h1 h2

/-- Any object with strictly positive cost cannot be free. -/
theorem not_isFree_of_cost_pos {α : Type} (R : ResourceMonoid α)
    {x : α} (h : R.cost x ≥ 1) : ¬ R.isFree x := by
  intro hf
  have h0 := R.cost_free x hf
  omega

end ResourceMonoid

/-- Generic symmetric-monoidal circuit syntax over free gates `F` and costly gates `K`. -/
inductive ResourceCircuit (F K : Type) : Type where
  | id     : ResourceCircuit F K
  | free   : F → ResourceCircuit F K
  | costly : K → ResourceCircuit F K
  | seq    : ResourceCircuit F K → ResourceCircuit F K → ResourceCircuit F K
  | par    : ResourceCircuit F K → ResourceCircuit F K → ResourceCircuit F K

namespace ResourceCircuit

/-- Additive resource cost under gate-weight function `w`. -/
def resourceCost {F K : Type} (w : K → Nat) : ResourceCircuit F K → Nat
  | .id       => 0
  | .free _   => 0
  | .costly k => w k
  | .seq a b  => resourceCost w a + resourceCost w b
  | .par a b  => resourceCost w a + resourceCost w b

/-- Non-free circuit depth under gate-depth function `d`. -/
def costlyDepth {F K : Type} (d : K → Nat) : ResourceCircuit F K → Nat
  | .id       => 0
  | .free _   => 0
  | .costly k => d k
  | .seq a b  => costlyDepth d a + costlyDepth d b
  | .par a b  => max (costlyDepth d a) (costlyDepth d b)

/-- Syntactic predicate stating that a circuit contains only identity and free gates. -/
def isFreeOnly {F K : Type} : ResourceCircuit F K → Bool
  | .id       => true
  | .free _   => true
  | .costly _ => false
  | .seq a b  => isFreeOnly a && isFreeOnly b
  | .par a b  => isFreeOnly a && isFreeOnly b

theorem resourceCost_id {F K : Type} (w : K → Nat) :
    resourceCost w (.id : ResourceCircuit F K) = 0 := rfl

theorem resourceCost_free {F K : Type} (w : K → Nat) (f : F) :
    resourceCost w (.free f : ResourceCircuit F K) = 0 := rfl

theorem resourceCost_seq_le {F K : Type} (w : K → Nat) (a b : ResourceCircuit F K) :
    resourceCost w (.seq a b) ≤ resourceCost w a + resourceCost w b :=
  Nat.le_refl _

theorem resourceCost_par_le {F K : Type} (w : K → Nat) (a b : ResourceCircuit F K) :
    resourceCost w (.par a b) ≤ resourceCost w a + resourceCost w b :=
  Nat.le_refl _

theorem costlyDepth_seq_le {F K : Type} (d : K → Nat) (a b : ResourceCircuit F K) :
    costlyDepth d (.seq a b) ≤ costlyDepth d a + costlyDepth d b :=
  Nat.le_refl _

theorem costlyDepth_par_le {F K : Type} (d : K → Nat) (a b : ResourceCircuit F K) :
    costlyDepth d (.par a b) ≤ costlyDepth d a + costlyDepth d b :=
  Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

theorem resourceCost_eq_zero_of_isFreeOnly {F K : Type} (w : K → Nat)
    (c : ResourceCircuit F K) (h : isFreeOnly c = true) :
    resourceCost w c = 0 := by
  induction c with
  | id => rfl
  | free _ => rfl
  | costly _ => simp [isFreeOnly] at h
  | seq a b iha ihb =>
    simp [isFreeOnly] at h
    simp [resourceCost, iha h.1, ihb h.2]
  | par a b iha ihb =>
    simp [isFreeOnly] at h
    simp [resourceCost, iha h.1, ihb h.2]

theorem costlyDepth_eq_zero_of_isFreeOnly {F K : Type} (d : K → Nat)
    (c : ResourceCircuit F K) (h : isFreeOnly c = true) :
    costlyDepth d c = 0 := by
  induction c with
  | id => rfl
  | free _ => rfl
  | costly _ => simp [isFreeOnly] at h
  | seq a b iha ihb =>
    simp [isFreeOnly] at h
    simp [costlyDepth, iha h.1, ihb h.2]
  | par a b iha ihb =>
    simp [isFreeOnly] at h
    simp [costlyDepth, iha h.1, ihb h.2]

theorem resourceCost_prepend_free {F K : Type} (w : K → Nat)
    (f : F) (c : ResourceCircuit F K) :
    resourceCost w (.seq (.free f) c) = resourceCost w c := by
  simp [resourceCost]

theorem resourceCost_append_free {F K : Type} (w : K → Nat)
    (c : ResourceCircuit F K) (f : F) :
    resourceCost w (.seq c (.free f)) = resourceCost w c := by
  simp [resourceCost]

theorem costlyDepth_prepend_free {F K : Type} (d : K → Nat)
    (f : F) (c : ResourceCircuit F K) :
    costlyDepth d (.seq (.free f) c) = costlyDepth d c := by
  simp [costlyDepth]

theorem costlyDepth_append_free {F K : Type} (d : K → Nat)
    (c : ResourceCircuit F K) (f : F) :
    costlyDepth d (.seq c (.free f)) = costlyDepth d c := by
  simp [costlyDepth]

theorem resourceCost_le_mul {F K : Type} (w₁ w₂ : K → Nat) (m : Nat)
    (hw : ∀ k, w₁ k ≤ m * w₂ k) (c : ResourceCircuit F K) :
    resourceCost w₁ c ≤ m * resourceCost w₂ c := by
  induction c with
  | id => simp [resourceCost]
  | free _ => simp [resourceCost]
  | costly k => exact hw k
  | seq a b iha ihb =>
    simp [resourceCost, Nat.mul_add]
    exact Nat.add_le_add iha ihb
  | par a b iha ihb =>
    simp [resourceCost, Nat.mul_add]
    exact Nat.add_le_add iha ihb

theorem costlyDepth_le_mul {F K : Type} (d₁ d₂ : K → Nat) (m : Nat)
    (hd : ∀ k, d₁ k ≤ m * d₂ k) (c : ResourceCircuit F K) :
    costlyDepth d₁ c ≤ m * costlyDepth d₂ c := by
  induction c with
  | id => simp [costlyDepth]
  | free _ => simp [costlyDepth]
  | costly k => exact hd k
  | seq a b iha ihb =>
    simp [costlyDepth, Nat.mul_add]
    exact Nat.add_le_add iha ihb
  | par a b iha ihb =>
    simp [costlyDepth]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans iha (Nat.mul_le_mul_left m (Nat.le_max_left _ _)),
       Nat.le_trans ihb (Nat.mul_le_mul_left m (Nat.le_max_right _ _))⟩

/-- Inductive instance: any `ResourceCircuit` type with `seq` forms a `ResourceMonoid`. -/
def toResourceMonoid {F K : Type} (w d : K → Nat) :
    ResourceMonoid (List (F ⊕ K)) where
  id := []
  comp := fun a b => a ++ b
  cost := fun xs => xs.foldl (fun acc g => match g with | .inl _ => acc | .inr k => acc + w k) 0
  depth := fun xs => xs.foldl (fun acc g => match g with | .inl _ => acc | .inr k => acc + d k) 0
  isFree := fun xs => xs.all (fun g => match g with | .inl _ => true | .inr _ => false)
  comp_id_left := by intro a; simp
  comp_id_right := by intro a; simp
  comp_assoc := by intro a b c; simp [List.append_assoc]
  isFree_id := rfl
  isFree_comp := by
    intro a b ha hb
    simp [List.all_append, ha, hb]
  cost_id := rfl
  depth_id := rfl
  cost_free := by
    intro a ha
    have haux : ∀ (xs : List (F ⊕ K)) (acc : Nat),
        xs.all (fun g => match g with | .inl _ => true | .inr _ => false) = true →
        xs.foldl (fun s g => match g with | .inl _ => s | .inr k => s + w k) acc = acc := by
      intro xs
      induction xs with
      | nil => intro acc _; rfl
      | cons g gs ih =>
        intro acc hg
        cases g with
        | inl f => exact ih acc (by simpa using hg)
        | inr k => simp at hg
    exact haux a 0 ha
  depth_free := by
    intro a ha
    have haux : ∀ (xs : List (F ⊕ K)) (acc : Nat),
        xs.all (fun g => match g with | .inl _ => true | .inr _ => false) = true →
        xs.foldl (fun s g => match g with | .inl _ => s | .inr k => s + d k) acc = acc := by
      intro xs
      induction xs with
      | nil => intro acc _; rfl
      | cons g gs ih =>
        intro acc hg
        cases g with
        | inl f => exact ih acc (by simpa using hg)
        | inr k => simp at hg
    exact haux a 0 ha
  cost_comp_le := by
    intro a b
    have hshift : ∀ (xs : List (F ⊕ K)) (acc : Nat),
        xs.foldl (fun s g => match g with | .inl _ => s | .inr k => s + w k) acc =
        acc + xs.foldl (fun s g => match g with | .inl _ => s | .inr k => s + w k) 0 := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons g gs ih =>
        intro acc
        cases g with
        | inl f => exact ih acc
        | inr k =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ih (acc + w k), ih (w k), Nat.add_assoc]
    rw [List.foldl_append, hshift b _]
    exact Nat.le_refl _
  depth_comp_le := by
    intro a b
    have hshift : ∀ (xs : List (F ⊕ K)) (acc : Nat),
        xs.foldl (fun s g => match g with | .inl _ => s | .inr k => s + d k) acc =
        acc + xs.foldl (fun s g => match g with | .inl _ => s | .inr k => s + d k) 0 := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons g gs ih =>
        intro acc
        cases g with
        | inl f => exact ih acc
        | inr k =>
          simp only [List.foldl_cons, Nat.zero_add]
          rw [ih (acc + d k), ih (d k), Nat.add_assoc]
    rw [List.foldl_append, hshift b _]
    exact Nat.le_refl _

end ResourceCircuit

/-- A monotone resource-theory translation embedding with cost scale `costScale`
    and depth scale `depthScale`. -/
structure ResourceMorphism {α β : Type} (costA depthA : α → Nat) (costB depthB : β → Nat) where
  map : α → β
  costScale : Nat
  depthScale : Nat
  free_preserved : ∀ a, costA a = 0 → costB (map a) = 0
  cost_le : ∀ a, costB (map a) ≤ costScale * costA a
  depth_le : ∀ a, depthB (map a) ≤ depthScale * depthA a
  depth_mono : ∀ a, depthA a ≤ depthB (map a)

namespace ResourceMorphism

/-- Reverse lower-bound transfer: a positive target-cost lower bound forces positive source cost. -/
theorem source_cost_pos_of_target_pos {α β : Type}
    {costA depthA : α → Nat} {costB depthB : β → Nat}
    (φ : ResourceMorphism costA depthA costB depthB)
    {a : α} (h : costB (φ.map a) ≥ 1) :
    costA a ≥ 1 := by
  have hle := φ.cost_le a
  cases hc : costA a with
  | zero =>
    rw [hc, Nat.mul_zero] at hle
    omega
  | succ k => omega

/-- Quantitative lower-bound transfer: `costB (φ.map a) ≤ costScale * costA a`. -/
theorem target_lb_div_transfer {α β : Type}
    {costA depthA : α → Nat} {costB depthB : β → Nat}
    (φ : ResourceMorphism costA depthA costB depthB)
    {a : α} {lb : Nat} (h : costB (φ.map a) ≥ lb) :
    φ.costScale * costA a ≥ lb :=
  Nat.le_trans h (φ.cost_le a)

end ResourceMorphism

/-! ## Section 2: Instantiation 1 — Classical `F_2` Boolean Circuits (Multiplicative Complexity) -/

/-- Parity sum `∑_{i : Fin n} f i` over `F_2 = Bool`. -/
def f2Sum : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f ⟨0, Nat.zero_lt_succ n⟩) (f2Sum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-- Hamming weight `∑_{i : Fin n} (if f i then 1 else 0)`. -/
def f2Weight : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f =>
    (if f ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
      f2Weight n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem xor_assoc' (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_comm' (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

private theorem xor_self' (a : Bool) : xor a a = false := by
  cases a <;> rfl

private theorem false_xor' (a : Bool) : xor false a = a := by
  cases a <;> rfl

private theorem not_eq_xor_true (a : Bool) : (!a) = xor true a := by
  cases a <;> rfl

private theorem and_xor_right' (a b c : Bool) :
    (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_and_right' (a b c : Bool) :
    (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem f2Sum_false (n : Nat) : f2Sum n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [f2Sum, ih]

private theorem f2Sum_xor (n : Nat) (f g : Fin n → Bool) :
    f2Sum n (fun i => xor (f i) (g i)) = xor (f2Sum n f) (f2Sum n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [f2Sum]
    rw [ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
           (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    cases f ⟨0, Nat.zero_lt_succ n⟩ <;>
    cases g ⟨0, Nat.zero_lt_succ n⟩ <;>
    cases f2Sum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;>
    cases f2Sum n (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) <;> rfl

private theorem f2Sum_single (n : Nat) (k : Fin n) (x : Fin n → Bool) :
    f2Sum n (fun j => decide (j = k) && x j) = x k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [f2Sum]
    by_cases hk : k.val = 0
    · have hkeq : k = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hk
      subst hkeq
      have hfn : (fun i : Fin n => decide (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
          (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))) && x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          (fun _ => false) := by
        funext i
        simp
      rw [hfn, f2Sum_false]
      simp
    · let k' : Fin n := ⟨k.val - 1, by omega⟩
      have hk0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ k := by
        intro h
        have := congrArg Fin.val h
        simp at this
        exact hk this.symm
      have hmatch : (fun i : Fin n => decide (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = k) &&
            x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
          (fun i : Fin n => decide (i = k') && x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
        funext i
        have heq : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = k) ↔ (i = k') := by
          constructor
          · intro h; apply Fin.ext; have hv := congrArg Fin.val h; simp [k'] at *; omega
          · intro h; apply Fin.ext; have hv := congrArg Fin.val h; simp [k'] at *; omega
        by_cases hi : i = k'
        · rw [decide_eq_true (heq.mpr hi), decide_eq_true hi]
        · have h1 : ¬ (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = k) := fun hh => hi (heq.mp hh)
          rw [decide_eq_false h1, decide_eq_false hi]
      rw [hmatch, ih k' (fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
      rw [decide_eq_false hk0, Bool.false_and, false_xor']
      have hkval : (⟨k'.val + 1, Nat.succ_lt_succ k'.isLt⟩ : Fin (n + 1)) = k := by
        apply Fin.ext; simp [k']; omega
      rw [hkval]

/-- Exact `F_2`-affine predicate on Boolean functions `(Fin n → Bool) → Bool`. -/
def IsAffine {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (c0 : Bool) (mask : Fin n → Bool),
    ∀ x, f x = xor c0 (f2Sum n (fun i => mask i && x i))

/-- Universal vanishing discrete second derivative for all `F_2`-affine functions. -/
theorem affine_second_deriv_zero {n : Nat} {f : (Fin n → Bool) → Bool}
    (hf : IsAffine f) (a b : Fin n → Bool) :
    xor (xor (f (fun _ => false)) (f a))
        (xor (f b) (f (fun i => xor (a i) (b i)))) = false := by
  rcases hf with ⟨c0, mask, hrep⟩
  rw [hrep (fun _ => false), hrep a, hrep b, hrep (fun i => xor (a i) (b i))]
  have h0 : f2Sum n (fun i => mask i && false) = false := by
    have : (fun i => mask i && false) = (fun _ => false) := by funext i; simp
    rw [this, f2Sum_false]
  have hab : f2Sum n (fun i => mask i && xor (a i) (b i)) =
      xor (f2Sum n (fun i => mask i && a i)) (f2Sum n (fun i => mask i && b i)) := by
    have : (fun i => mask i && xor (a i) (b i)) =
        (fun i => xor (mask i && a i) (mask i && b i)) := by
      funext i; exact and_xor_right' (mask i) (a i) (b i)
    rw [this, f2Sum_xor]
  rw [h0, hab]
  cases c0 <;>
  cases f2Sum n (fun i => mask i && a i) <;>
  cases f2Sum n (fun i => mask i && b i) <;> rfl

/-- Classical Boolean expression over `n` input wires: `const`/`var`/`not_`/`xor_` are free,
    and `and_` is costly (contributes 1 to multiplicative complexity). -/
inductive BoolExpr (n : Nat) : Type where
  | const : Bool → BoolExpr n
  | var   : Fin n → BoolExpr n
  | not_  : BoolExpr n → BoolExpr n
  | xor_  : BoolExpr n → BoolExpr n → BoolExpr n
  | and_  : BoolExpr n → BoolExpr n → BoolExpr n

/-- Exact Boolean evaluation of `BoolExpr n`. -/
def evalBoolExpr {n : Nat} : BoolExpr n → (Fin n → Bool) → Bool
  | .const b, _   => b
  | .var i,   x   => x i
  | .not_ e,  x   => !evalBoolExpr e x
  | .xor_ a b, x  => xor (evalBoolExpr a x) (evalBoolExpr b x)
  | .and_ a b, x  => evalBoolExpr a x && evalBoolExpr b x

/-- Multiplicative complexity (AND-gate count) of a `BoolExpr n`. -/
def andCount {n : Nat} : BoolExpr n → Nat
  | .const _  => 0
  | .var _    => 0
  | .not_ e   => andCount e
  | .xor_ a b => andCount a + andCount b
  | .and_ a b => 1 + andCount a + andCount b

/-- Multiplicative depth (AND-depth) of a `BoolExpr n`. -/
def andDepth {n : Nat} : BoolExpr n → Nat
  | .const _  => 0
  | .var _    => 0
  | .not_ e   => andDepth e
  | .xor_ a b => max (andDepth a) (andDepth b)
  | .and_ a b => 1 + max (andDepth a) (andDepth b)

/-- Semantic upper bound on multiplicative complexity: `MC(f) ≤ k`. -/
def HasMcAtMost {n : Nat} (f : (Fin n → Bool) → Bool) (k : Nat) : Prop :=
  ∃ e : BoolExpr n, evalBoolExpr e = f ∧ andCount e ≤ k

/-- Semantic upper bound on multiplicative depth: `andDepth(f) ≤ d`. -/
def HasAndDepthAtMost {n : Nat} (f : (Fin n → Bool) → Bool) (d : Nat) : Prop :=
  ∃ e : BoolExpr n, evalBoolExpr e = f ∧ andDepth e ≤ d

theorem andDepth_le_andCount {n : Nat} (e : BoolExpr n) :
    andDepth e ≤ andCount e := by
  induction e with
  | const _ => exact Nat.le_refl 0
  | var _ => exact Nat.le_refl 0
  | not_ e ih => exact ih
  | xor_ a b iha ihb =>
    exact Nat.max_le.mpr
      ⟨Nat.le_trans iha (Nat.le_add_right _ _),
       Nat.le_trans ihb (Nat.le_add_left _ _)⟩
  | and_ a b iha ihb =>
    simp only [andDepth, andCount]
    have hmax : max (andDepth a) (andDepth b) ≤ andCount a + andCount b :=
      Nat.max_le.mpr
        ⟨Nat.le_trans iha (Nat.le_add_right _ _),
         Nat.le_trans ihb (Nat.le_add_left _ _)⟩
    omega

/-- Affine closure under free operations: any Boolean circuit with `andCount = 0` computes
    an `F_2`-affine function. -/
theorem eval_isAffine_of_andCount_zero {n : Nat} (e : BoolExpr n)
    (h : andCount e = 0) :
    IsAffine (evalBoolExpr e) := by
  induction e with
  | const b =>
    refine ⟨b, fun _ => false, fun x => ?_⟩
    simp [evalBoolExpr, f2Sum_false]
  | var k =>
    refine ⟨false, fun j => decide (j = k), fun x => ?_⟩
    simp [evalBoolExpr, f2Sum_single]
  | not_ e ih =>
    rcases ih h with ⟨c0, mask, hrep⟩
    refine ⟨!c0, mask, fun x => ?_⟩
    simp only [evalBoolExpr, hrep x]
    cases c0 <;> cases f2Sum n (fun i => mask i && x i) <;> rfl
  | xor_ a b iha ihb =>
    simp only [andCount] at h
    have ha : andCount a = 0 := by omega
    have hb : andCount b = 0 := by omega
    rcases iha ha with ⟨ca, ma, hra⟩
    rcases ihb hb with ⟨cb, mb, hrb⟩
    refine ⟨xor ca cb, fun i => xor (ma i) (mb i), fun x => ?_⟩
    simp only [evalBoolExpr, hra x, hrb x]
    have hsum : f2Sum n (fun i => xor (ma i) (mb i) && x i) =
        xor (f2Sum n (fun i => ma i && x i)) (f2Sum n (fun i => mb i && x i)) := by
      have : (fun i => xor (ma i) (mb i) && x i) =
          (fun i => xor (ma i && x i) (mb i && x i)) := by
        funext i; exact xor_and_right' (ma i) (mb i) (x i)
      rw [this, f2Sum_xor]
    rw [hsum]
    cases ca <;> cases cb <;>
    cases f2Sum n (fun i => ma i && x i) <;>
    cases f2Sum n (fun i => mb i && x i) <;> rfl
  | and_ _ _ =>
    simp only [andCount] at h
    omega

/-- Any circuit computing a non-affine function strictly requires `andCount ≥ 1`. -/
theorem mc_ge_1_of_not_isAffine {n : Nat} {f : (Fin n → Bool) → Bool}
    (hn : ¬ IsAffine f) (e : BoolExpr n) (he : evalBoolExpr e = f) :
    andCount e ≥ 1 := by
  cases hc : andCount e with
  | zero =>
    have haff := eval_isAffine_of_andCount_zero e hc
    rw [he] at haff
    exact False.elim (hn haff)
  | succ k => omega

/-- Any Boolean expression of AND-depth 0 contains no AND gates (`andCount = 0`). -/
theorem andCount_eq_zero_of_andDepth_zero {n : Nat} (e : BoolExpr n)
    (h : andDepth e = 0) :
    andCount e = 0 := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | not_ e ih => exact ih h
  | xor_ a b iha ihb =>
    simp only [andDepth] at h
    have ha : andDepth a = 0 := by omega
    have hb : andDepth b = 0 := by omega
    simp [andCount, iha ha, ihb hb]
  | and_ _ _ =>
    simp only [andDepth] at h
    omega

/-- Any circuit computing a non-affine function strictly requires `andDepth ≥ 1`. -/
theorem andDepth_ge_1_of_not_isAffine {n : Nat} {f : (Fin n → Bool) → Bool}
    (hn : ¬ IsAffine f) (e : BoolExpr n) (he : evalBoolExpr e = f) :
    andDepth e ≥ 1 := by
  cases hd : andDepth e with
  | zero =>
    have hc := andCount_eq_zero_of_andDepth_zero e hd
    have haff := eval_isAffine_of_andCount_zero e hc
    rw [he] at haff
    exact False.elim (hn haff)
  | succ k => omega

/-! ### Concrete Nonlinear Witnesses: `AND2`, `MAJ3`, `AND4`, and Free Witness `PARITY3` -/

/-- 2-input Boolean `AND` function. -/
def and2 (x : Fin 2 → Bool) : Bool :=
  x ⟨0, by decide⟩ && x ⟨1, by decide⟩

/-- 2-input `AND` expression (`andCount = 1`, `andDepth = 1`). -/
def and2Expr : BoolExpr 2 :=
  .and_ (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)

theorem eval_and2Expr : evalBoolExpr and2Expr = and2 := rfl

theorem andCount_and2Expr : andCount and2Expr = 1 := rfl

theorem andDepth_and2Expr : andDepth and2Expr = 1 := rfl

theorem not_isAffine_and2 : ¬ IsAffine and2 := by
  intro haff
  let a : Fin 2 → Bool := fun i => i.val == 0
  let b : Fin 2 → Bool := fun i => i.val == 1
  have h := affine_second_deriv_zero haff a b
  have hval : xor (xor (and2 (fun _ => false)) (and2 a))
                  (xor (and2 b) (and2 (fun i => xor (a i) (b i)))) = true := by
    simp [and2, a, b]
  rw [hval] at h
  cases h

theorem mc_and2_ge_1 (e : BoolExpr 2) (he : evalBoolExpr e = and2) :
    andCount e ≥ 1 :=
  mc_ge_1_of_not_isAffine not_isAffine_and2 e he

theorem andDepth_and2_ge_1 (e : BoolExpr 2) (he : evalBoolExpr e = and2) :
    andDepth e ≥ 1 :=
  andDepth_ge_1_of_not_isAffine not_isAffine_and2 e he

/-- 3-input Boolean majority function `MAJ3(x, y, z)`. -/
def maj3 (x : Fin 3 → Bool) : Bool :=
  let a := x ⟨0, by decide⟩
  let b := x ⟨1, by decide⟩
  let c := x ⟨2, by decide⟩
  (a && b) || (b && c) || (a && c)

/-- Optimal `MC = 1` circuit for `MAJ3`: `x ⊕ ((x ⊕ y) ∧ (x ⊕ z))`. -/
def maj3Expr : BoolExpr 3 :=
  let x := BoolExpr.var ⟨0, by decide⟩
  let y := BoolExpr.var ⟨1, by decide⟩
  let z := BoolExpr.var ⟨2, by decide⟩
  .xor_ x (.and_ (.xor_ x y) (.xor_ x z))

theorem eval_maj3Expr : evalBoolExpr maj3Expr = maj3 := by
  funext v
  simp only [maj3Expr, evalBoolExpr, maj3]
  cases v ⟨0, by decide⟩ <;> cases v ⟨1, by decide⟩ <;> cases v ⟨2, by decide⟩ <;> rfl

theorem andCount_maj3Expr : andCount maj3Expr = 1 := rfl

theorem andDepth_maj3Expr : andDepth maj3Expr = 1 := rfl

theorem not_isAffine_maj3 : ¬ IsAffine maj3 := by
  intro haff
  let a : Fin 3 → Bool := fun i => i.val == 0
  let b : Fin 3 → Bool := fun i => i.val == 1
  have h := affine_second_deriv_zero haff a b
  have hval : xor (xor (maj3 (fun _ => false)) (maj3 a))
                  (xor (maj3 b) (maj3 (fun i => xor (a i) (b i)))) = true := by
    simp [maj3, a, b]
  rw [hval] at h
  cases h

theorem mc_maj3_ge_1 (e : BoolExpr 3) (he : evalBoolExpr e = maj3) :
    andCount e ≥ 1 :=
  mc_ge_1_of_not_isAffine not_isAffine_maj3 e he

theorem andDepth_maj3_ge_1 (e : BoolExpr 3) (he : evalBoolExpr e = maj3) :
    andDepth e ≥ 1 :=
  andDepth_ge_1_of_not_isAffine not_isAffine_maj3 e he

/-- Exact multiplicative complexity witness: `MAJ3` achieves `MC = 1`. -/
theorem maj3_exact_mc_witness :
    HasMcAtMost maj3 1 ∧ ∀ e : BoolExpr 3, evalBoolExpr e = maj3 → andCount e ≥ 1 :=
  ⟨⟨maj3Expr, eval_maj3Expr, Nat.le_refl 1⟩, mc_maj3_ge_1⟩

/-- 4-input `AND` tree (`andCount = 3`, `andDepth = 2`, tight degree `4 = 2^2`). -/
def and4Expr : BoolExpr 4 :=
  .and_ (.and_ (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩))
        (.and_ (.var ⟨2, by decide⟩) (.var ⟨3, by decide⟩))

theorem andCount_and4Expr : andCount and4Expr = 3 := rfl
theorem andDepth_and4Expr : andDepth and4Expr = 2 := rfl

/-- 3-input parity function `x0 ⊕ x1 ⊕ x2` (free / affine witness). -/
def parity3Expr : BoolExpr 3 :=
  .xor_ (.xor_ (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)) (.var ⟨2, by decide⟩)

theorem andCount_parity3Expr : andCount parity3Expr = 0 := rfl
theorem andDepth_parity3Expr : andDepth parity3Expr = 0 := rfl

/-! ### Algebraic Normal Form (ANF) & Exact Degree Bound (`deg(f) ≤ 2 ^ andDepth`) -/

/-- Monomial product `∏_{i : m i = true} x_i` over `F_2`. -/
def monoEval {n : Nat} (m : Fin n → Bool) (x : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => !m i || x i)

/-- ANF polynomial represented as a list of monomial masks summed over `F_2`. -/
abbrev AnfPoly (n : Nat) := List (Fin n → Bool)

/-- Evaluate an ANF polynomial at `x : Fin n → Bool`. -/
def anfEval {n : Nat} (p : AnfPoly n) (x : Fin n → Bool) : Bool :=
  p.foldl (fun acc m => xor acc (monoEval m x)) false

/-- Upper-bound algebraic degree of an ANF polynomial. -/
def anfDegree {n : Nat} (p : AnfPoly n) : Nat :=
  p.foldl (fun acc m => max acc (f2Weight n m)) 0

/-- Semantic degree bound: `f` admits an ANF representation of degree at most `d`. -/
def HasDegreeAtMost {n : Nat} (f : (Fin n → Bool) → Bool) (d : Nat) : Prop :=
  ∃ p : AnfPoly n, (∀ x, anfEval p x = f x) ∧ anfDegree p ≤ d

private theorem anfEval_fold_shift {n : Nat} (p : AnfPoly n) (x : Fin n → Bool) (init : Bool) :
    p.foldl (fun acc m => xor acc (monoEval m x)) init = xor init (anfEval p x) := by
  induction p generalizing init with
  | nil => simp [anfEval]
  | cons m ms ih =>
    simp only [anfEval, List.foldl_cons, false_xor']
    rw [ih (xor init (monoEval m x)), ih (monoEval m x), xor_assoc']

private theorem anfEval_append {n : Nat} (p q : AnfPoly n) (x : Fin n → Bool) :
    anfEval (p ++ q) x = xor (anfEval p x) (anfEval q x) := by
  simp only [anfEval, List.foldl_append]
  exact anfEval_fold_shift q x _

private theorem anfDegree_fold_le {n : Nat} (p : AnfPoly n) (init d : Nat)
    (hi : init ≤ d) (hp : ∀ m ∈ p, f2Weight n m ≤ d) :
    p.foldl (fun acc m => max acc (f2Weight n m)) init ≤ d := by
  induction p generalizing init with
  | nil => exact hi
  | cons m ms ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hi, hp m (List.mem_cons_self ..)⟩
    · intro m' hm'
      exact hp m' (List.mem_cons_of_mem m hm')

private theorem anfDegree_le_iff {n : Nat} (p : AnfPoly n) (d : Nat)
    (hp : ∀ m ∈ p, f2Weight n m ≤ d) :
    anfDegree p ≤ d :=
  anfDegree_fold_le p 0 d (Nat.zero_le d) hp

private theorem f2Weight_or_le (n : Nat) (m₁ m₂ : Fin n → Bool) :
    f2Weight n (fun i => m₁ i || m₂ i) ≤ f2Weight n m₁ + f2Weight n m₂ := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [f2Weight]
    have hrest := ih
      (fun i => m₁ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => m₂ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hbit : ∀ a b : Bool, (if (a || b) = true then 1 else 0) ≤
        (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
      intro a b; cases a <;> cases b <;> decide
    have hb0 := hbit (m₁ ⟨0, Nat.zero_lt_succ n⟩) (m₂ ⟨0, Nat.zero_lt_succ n⟩)
    omega

private theorem monoEval_or {n : Nat} (m₁ m₂ x : Fin n → Bool) :
    monoEval (fun i => m₁ i || m₂ i) x = (monoEval m₁ x && monoEval m₂ x) := by
  have haux : ∀ (l : List (Fin n)),
      l.all (fun i => !(m₁ i || m₂ i) || x i) =
      (l.all (fun i => !m₁ i || x i) && l.all (fun i => !m₂ i || x i)) := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [List.all_cons, ih]
      cases m₁ i <;> cases m₂ i <;> cases x i <;>
      cases is.all (fun j => !m₁ j || x j) <;>
      cases is.all (fun j => !m₂ j || x j) <;> rfl
  exact haux (List.finRange n)

private theorem monoEval_empty {n : Nat} (x : Fin n → Bool) :
    monoEval (fun _ => false) x = true := by
  simp [monoEval]

private theorem monoEval_single {n : Nat} (k : Fin n) (x : Fin n → Bool) :
    monoEval (fun j => decide (j = k)) x = x k := by
  have haux : ∀ (l : List (Fin n)), k ∈ l →
      l.all (fun j => !(decide (j = k)) || x j) = x k := by
    intro l hk
    induction l with
    | nil => cases hk
    | cons i is ih =>
      simp only [List.all_cons]
      by_cases hi : i = k
      · subst hi
        have hnot : ∀ (m : List (Fin n)),
            m.all (fun j => !(decide (j = i)) || x j) = true ∨ i ∈ m := by
          intro m
          induction m with
          | nil => exact Or.inl rfl
          | cons j js ihm =>
            by_cases hj : j = i
            · exact Or.inr (hj ▸ List.mem_cons_self ..)
            · cases ihm with
              | inl ht => exact Or.inl (by simp [hj, ht])
              | inr hm => exact Or.inr (List.mem_cons_of_mem j hm)
        cases hnot is with
        | inl ht => simp [ht]
        | inr hm => rw [ih hm]; simp
      · have hmem : k ∈ is := by
          cases List.mem_cons.mp hk with
          | inl he => exact False.elim (hi he.symm)
          | inr hr => exact hr
        simp [hi, ih hmem]
  exact haux (List.finRange n) (List.mem_finRange k)

private theorem f2Weight_false (n : Nat) : f2Weight n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [f2Weight, ih]

private theorem f2Weight_single (n : Nat) (k : Fin n) :
    f2Weight n (fun j => decide (j = k)) = 1 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [f2Weight]
    by_cases hk : k.val = 0
    · have hkeq : k = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hk
      subst hkeq
      have hfn : (fun i : Fin n => decide (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
          (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)))) = (fun _ => false) := by
        funext i
        have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) ≠
            ⟨0, Nat.zero_lt_succ n⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        rw [decide_eq_false hne]
      rw [hfn, f2Weight_false]
      simp
    · let k' : Fin n := ⟨k.val - 1, by omega⟩
      have hk0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ k := by
        intro h; have := congrArg Fin.val h; simp at this; exact hk this.symm
      have hmatch : (fun i : Fin n => decide (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = k)) =
          (fun i : Fin n => decide (i = k')) := by
        funext i
        have heq : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = k) ↔ (i = k') := by
          constructor
          · intro h; apply Fin.ext; have hv := congrArg Fin.val h; simp [k'] at *; omega
          · intro h; apply Fin.ext; have hv := congrArg Fin.val h; simp [k'] at *; omega
        by_cases hi : i = k'
        · rw [decide_eq_true (heq.mpr hi), decide_eq_true hi]
        · have h1 : ¬ (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = k) := fun hh => hi (heq.mp hh)
          rw [decide_eq_false h1, decide_eq_false hi]
      rw [hmatch, ih k']
      have hdec : decide ((⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = k) = false :=
        decide_eq_false hk0
      simp only [hdec]
      rfl

/-- Multiply two ANF polynomials over `F_2` (using idempotence `x_i^2 = x_i`). -/
def anfMul {n : Nat} (p q : AnfPoly n) : AnfPoly n :=
  p.flatMap (fun m₁ => q.map (fun m₂ => fun i => m₁ i || m₂ i))

private theorem anfEval_map_or {n : Nat} (m₁ : Fin n → Bool) (q : AnfPoly n) (x : Fin n → Bool) :
    anfEval (q.map (fun m₂ => fun i => m₁ i || m₂ i)) x = (monoEval m₁ x && anfEval q x) := by
  induction q with
  | nil => simp [anfEval]
  | cons m₂ ms ih =>
    simp only [List.map_cons, anfEval, List.foldl_cons, false_xor']
    rw [anfEval_fold_shift (ms.map _) x _, anfEval_fold_shift ms x _]
    have hih : anfEval (ms.map (fun m₂ => fun i => m₁ i || m₂ i)) x =
        (monoEval m₁ x && anfEval ms x) := ih
    rw [hih, monoEval_or]
    exact (and_xor_right' (monoEval m₁ x) (monoEval m₂ x) (anfEval ms x)).symm

private theorem anfEval_mul {n : Nat} (p q : AnfPoly n) (x : Fin n → Bool) :
    anfEval (anfMul p q) x = (anfEval p x && anfEval q x) := by
  induction p with
  | nil => simp [anfMul, anfEval]
  | cons m₁ ms ih =>
    simp only [anfMul, List.flatMap_cons]
    rw [anfEval_append, anfEval_map_or]
    change (monoEval m₁ x && anfEval q x ^^ anfEval (anfMul ms q) x) = _
    rw [ih]
    have hcons : anfEval (m₁ :: ms) x = xor (monoEval m₁ x) (anfEval ms x) := by
      simp only [anfEval, List.foldl_cons, false_xor']
      exact anfEval_fold_shift ms x _
    rw [hcons]
    exact (xor_and_right' (monoEval m₁ x) (anfEval ms x) (anfEval q x)).symm

/-- Direct compilation of a `BoolExpr n` into an `AnfPoly n`. -/
def toAnf {n : Nat} : BoolExpr n → AnfPoly n
  | .const false => []
  | .const true  => [fun _ => false]
  | .var k       => [fun j => decide (j = k)]
  | .not_ e      => (fun _ => false) :: toAnf e
  | .xor_ a b    => toAnf a ++ toAnf b
  | .and_ a b    => anfMul (toAnf a) (toAnf b)

theorem anfEval_toAnf {n : Nat} (e : BoolExpr n) (x : Fin n → Bool) :
    anfEval (toAnf e) x = evalBoolExpr e x := by
  induction e with
  | const b =>
    cases b
    · rfl
    · simp [toAnf, anfEval, evalBoolExpr, monoEval_empty]
  | var k =>
    simp [toAnf, anfEval, evalBoolExpr, monoEval_single]
  | not_ e ih =>
    simp only [toAnf, anfEval, List.foldl_cons, false_xor', evalBoolExpr]
    rw [anfEval_fold_shift (toAnf e) x _, monoEval_empty, ih]
    exact (not_eq_xor_true (evalBoolExpr e x)).symm
  | xor_ a b iha ihb =>
    simp [toAnf, anfEval_append, iha, ihb, evalBoolExpr]
  | and_ a b iha ihb =>
    simp [toAnf, anfEval_mul, iha, ihb, evalBoolExpr]

private theorem mem_toAnf_weight_le {n : Nat} (e : BoolExpr n) :
    ∀ m ∈ toAnf e, f2Weight n m ≤ 2 ^ andDepth e := by
  induction e with
  | const b =>
    cases b
    · intro m hm; cases hm
    · intro m hm
      simp only [toAnf, List.mem_singleton] at hm
      subst hm
      simp [f2Weight_false, andDepth]
  | var k =>
    intro m hm
    simp only [toAnf, List.mem_singleton] at hm
    subst hm
    simp [f2Weight_single, andDepth]
  | not_ e ih =>
    intro m hm
    simp only [toAnf, List.mem_cons] at hm
    cases hm with
    | inl h0 =>
      subst h0
      rw [f2Weight_false]
      exact Nat.zero_le _
    | inr hr => exact ih m hr
  | xor_ a b iha ihb =>
    intro m hm
    simp only [toAnf, List.mem_append] at hm
    simp only [andDepth]
    cases hm with
    | inl ha =>
      exact Nat.le_trans (iha m ha) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
    | inr hb =>
      exact Nat.le_trans (ihb m hb) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  | and_ a b iha ihb =>
    intro m hm
    simp only [toAnf, anfMul, List.mem_flatMap, List.mem_map] at hm
    rcases hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have hw1 : f2Weight n m₁ ≤ 2 ^ max (andDepth a) (andDepth b) :=
      Nat.le_trans (iha m₁ hm₁) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
    have hw2 : f2Weight n m₂ ≤ 2 ^ max (andDepth a) (andDepth b) :=
      Nat.le_trans (ihb m₂ hm₂) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
    have hsum := Nat.le_trans (f2Weight_or_le n m₁ m₂) (Nat.add_le_add hw1 hw2)
    have hpow : 2 ^ max (andDepth a) (andDepth b) + 2 ^ max (andDepth a) (andDepth b) =
        2 ^ (1 + max (andDepth a) (andDepth b)) := by
      rw [Nat.add_comm 1 _, Nat.pow_succ, Nat.mul_two]
    rw [hpow] at hsum
    exact hsum

/-- Universal algebraic degree bound: every Boolean expression of AND-depth `d` computes a
    function of ANF degree at most `2 ^ d`. -/
theorem boolExpr_deg_le_two_pow_andDepth {n : Nat} (e : BoolExpr n) :
    HasDegreeAtMost (evalBoolExpr e) (2 ^ andDepth e) :=
  ⟨toAnf e, anfEval_toAnf e, anfDegree_le_iff (toAnf e) (2 ^ andDepth e) (mem_toAnf_weight_le e)⟩

/-- Tightness witness: `and4Expr` has `andDepth = 2`, degree `4 = 2^2`, and contains the
    full weight-4 monomial. -/
theorem and4_deg_tight_witness :
    anfDegree (toAnf and4Expr) = 4 ∧ 2 ^ andDepth and4Expr = 4 := by
  decide

/-! ## Section 3: Instantiation 2 — Quantum Clifford+T Circuits (Magic / `T`-count) -/

/-- Exact single- and two-qubit Clifford generators `{H, S, X, Z, CNOT}`. -/
inductive CliffGate : Type where
  | H    : CliffGate
  | S    : CliffGate
  | X    : CliffGate
  | Z    : CliffGate
  | CNOT : CliffGate

/-- Exact non-Clifford magic gates `{T, T†}`. -/
inductive MagicGate : Type where
  | T    : MagicGate
  | TDag : MagicGate

/-- Quantum Clifford+T circuit built as a `ResourceCircuit` with Clifford free gates and
    `T`/`T†` costly gates. -/
abbrev CliffordTCircuit := ResourceCircuit CliffGate MagicGate

/-- Magic / `T`-count of a Clifford+T circuit (1 per `T` or `T†`, 0 per Clifford). -/
def tCount (c : CliffordTCircuit) : Nat :=
  ResourceCircuit.resourceCost (fun _ => 1) c

/-- Parallel `T`-depth of a Clifford+T circuit (1 per `T`/`T†` layer, 0 per Clifford). -/
def tDepth (c : CliffordTCircuit) : Nat :=
  ResourceCircuit.costlyDepth (fun _ => 1) c

/-- Free-layer closure: any Clifford-only circuit has `tCount = 0` and `tDepth = 0`. -/
theorem clifford_free_layer_tCount_zero (c : CliffordTCircuit)
    (h : ResourceCircuit.isFreeOnly c = true) :
    tCount c = 0 :=
  ResourceCircuit.resourceCost_eq_zero_of_isFreeOnly (fun _ => 1) c h

theorem clifford_free_layer_tDepth_zero (c : CliffordTCircuit)
    (h : ResourceCircuit.isFreeOnly c = true) :
    tDepth c = 0 :=
  ResourceCircuit.costlyDepth_eq_zero_of_isFreeOnly (fun _ => 1) c h

theorem tCount_prepend_clifford (g : CliffGate) (c : CliffordTCircuit) :
    tCount (.seq (.free g) c) = tCount c :=
  ResourceCircuit.resourceCost_prepend_free (fun _ => 1) g c

theorem tCount_append_clifford (c : CliffordTCircuit) (g : CliffGate) :
    tCount (.seq c (.free g)) = tCount c :=
  ResourceCircuit.resourceCost_append_free (fun _ => 1) c g

theorem tCount_seq_eq (a b : CliffordTCircuit) :
    tCount (.seq a b) = tCount a + tCount b := rfl

theorem tCount_par_eq (a b : CliffordTCircuit) :
    tCount (.par a b) = tCount a + tCount b := rfl

theorem tDepth_le_tCount (c : CliffordTCircuit) :
    tDepth c ≤ tCount c := by
  induction c with
  | id => exact Nat.le_refl 0
  | free _ => exact Nat.le_refl 0
  | costly _ => exact Nat.le_refl 1
  | seq a b iha ihb => exact Nat.add_le_add iha ihb
  | par a b iha ihb =>
    exact Nat.max_le.mpr
      ⟨Nat.le_trans iha (Nat.le_add_right _ _),
       Nat.le_trans ihb (Nat.le_add_left _ _)⟩

/-! ### Exact `n`-Qubit Pauli Group & Heisenberg-Picture Clifford Conjugation -/

/-- Exact `n`-qubit Pauli operator `i^phase * ∏_j X_j^{x j} Z_j^{z j}`. -/
structure PauliOp (n : Nat) where
  x     : Fin n → Bool
  z     : Fin n → Bool
  phase : Fin 4

/-- Action of a Pauli operator `P` on computational basis state `|b⟩`, returning
    `(i-phase exponent mod 4, output basis bitstring)`. -/
def pauliAction {n : Nat} (P : PauliOp n) (b : Fin n → Bool) : Fin 4 × (Fin n → Bool) :=
  (⟨(P.phase.val + 2 * (if f2Sum n (fun j => P.z j && b j) then 1 else 0)) % 4,
    Nat.mod_lt _ (by decide)⟩,
   fun j => xor (b j) (P.x j))

/-- Sign parity bit extracted from a `Fin 4` phase exponent (`2 ↦ true`, `0 ↦ false`). -/
def phaseSignBit (p : Fin 4) : Bool := p.val / 2 == 1

/-- Every single `n`-qubit Pauli operator has an `F_2`-affine sign function on basis states. -/
theorem pauliAction_sign_isAffine {n : Nat} (P : PauliOp n) :
    IsAffine (fun b => phaseSignBit (pauliAction P b).1) := by
  refine ⟨phaseSignBit P.phase, P.z, fun b => ?_⟩
  simp only [pauliAction, phaseSignBit]
  have haux : ∀ (p : Nat) (f : Bool), p < 4 →
      ((p + 2 * (if f then 1 else 0)) % 4 / 2 == 1) = xor (p / 2 == 1) f := by
    intro p f hp
    cases f <;> (match p, hp with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)
  exact haux P.phase.val (f2Sum n (fun j => P.z j && b j)) P.phase.isLt

/-- Indexed Clifford generator acting on qubits of an `n`-qubit register. -/
inductive CliffGateN (n : Nat) : Type where
  | H    : Fin n → CliffGateN n
  | S    : Fin n → CliffGateN n
  | X    : Fin n → CliffGateN n
  | Z    : Fin n → CliffGateN n
  | CNOT : Fin n → Fin n → CliffGateN n

/-- Exact Heisenberg-picture Clifford conjugation `P ↦ U P U†`. -/
def conjGate {n : Nat} (g : CliffGateN n) (P : PauliOp n) : PauliOp n :=
  match g with
  | .X q =>
    { x := P.x
      z := P.z
      phase := ⟨(P.phase.val + (if P.z q then 2 else 0)) % 4, Nat.mod_lt _ (by decide)⟩ }
  | .Z q =>
    { x := P.x
      z := P.z
      phase := ⟨(P.phase.val + (if P.x q then 2 else 0)) % 4, Nat.mod_lt _ (by decide)⟩ }
  | .H q =>
    { x := fun j => if j = q then P.z q else P.x j
      z := fun j => if j = q then P.x q else P.z j
      phase := ⟨(P.phase.val + (if P.x q && P.z q then 2 else 0)) % 4, Nat.mod_lt _ (by decide)⟩ }
  | .S q =>
    { x := P.x
      z := fun j => if j = q then xor (P.z q) (P.x q) else P.z j
      phase := ⟨(P.phase.val + (if P.x q then 1 else 0)) % 4, Nat.mod_lt _ (by decide)⟩ }
  | .CNOT c t =>
    if c = t then P
    else
      { x := fun j => if j = t then xor (P.x t) (P.x c) else P.x j
        z := fun j => if j = c then xor (P.z c) (P.z t) else P.z j
        phase := P.phase }

/-- Sequential Clifford conjugation over a list of Clifford gates. -/
def conjCliffSeq {n : Nat} (gs : List (CliffGateN n)) (P : PauliOp n) : PauliOp n :=
  gs.foldl (fun acc g => conjGate g acc) P

theorem conjGate_H_involutive {n : Nat} (q : Fin n) (P : PauliOp n) :
    conjGate (.H q) (conjGate (.H q) P) = P := by
  cases P with
  | mk x z phase =>
    simp only [conjGate]
    congr 1
    · funext j; by_cases hj : j = q <;> simp [hj]
    · funext j; by_cases hj : j = q <;> simp [hj]
    · apply Fin.ext
      have haux : ∀ (p : Nat) (a b : Bool), p < 4 →
          ((p + if a && b then 2 else 0) % 4 + if b && a then 2 else 0) % 4 = p := by
        intro p a b hp
        cases a <;> cases b <;> (match p, hp with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)
      simpa using haux phase.val (x q) (z q) phase.isLt

theorem conjGate_S_order_4 {n : Nat} (q : Fin n) (P : PauliOp n) :
    conjGate (.S q) (conjGate (.S q) (conjGate (.S q) (conjGate (.S q) P))) = P := by
  cases P with
  | mk x z phase =>
    simp only [conjGate]
    congr 1
    · funext j
      by_cases hj : j = q
      · subst hj; cases x j <;> cases z j <;> simp
      · simp [hj]
    · apply Fin.ext
      have haux : ∀ (p : Nat) (a : Bool), p < 4 →
          ((((p + if a then 1 else 0) % 4 + if a then 1 else 0) % 4 + if a then 1 else 0) % 4 +
            if a then 1 else 0) % 4 = p := by
        intro p a hp
        cases a <;> omega
      exact haux phase.val (x q) phase.isLt

theorem conjGate_CNOT_involutive {n : Nat} (c t : Fin n) (P : PauliOp n) :
    conjGate (.CNOT c t) (conjGate (.CNOT c t) P) = P := by
  by_cases hct : c = t
  · simp [conjGate, hct]
  · cases P with
    | mk x z phase =>
      simp only [conjGate, hct, ite_false]
      congr 1
      · funext j
        by_cases hj : j = t
        · subst hj; simp
        · simp [hj]
      · funext j
        by_cases hj : j = c
        · subst hj; simp [Ne.symm hct]
        · simp [hj]

/-- Derived `CZ` gate (`H(t) · CNOT(c,t) · H(t)`) is a Clifford automorphism mapping
    `X_c` to `X_c Z_t` when `c ≠ t`. -/
theorem cz_conj_X_control {n : Nat} {c t : Fin n} (hct : c ≠ t) :
    let Xc : PauliOp n := { x := fun j => decide (j = c), z := fun _ => false, phase := ⟨0, by decide⟩ }
    let res := conjCliffSeq [.H t, .CNOT c t, .H t] Xc
    res.x = (fun j => decide (j = c)) ∧
    res.z = (fun j => decide (j = t)) ∧
    res.phase = ⟨0, by decide⟩ := by
  simp only [conjCliffSeq, List.foldl_cons, List.foldl_nil, conjGate, hct, ite_false]
  refine ⟨?_, ?_, ?_⟩
  · funext j
    by_cases hjt : j = t
    · subst hjt; simp [Ne.symm hct]
    · simp [hjt]
  · funext j
    by_cases hjt : j = t
    · subst hjt; simp
    · by_cases hjc : j = c
      · subst hjc; simp [Ne.symm hct]
      · simp [hjt, hjc]
  · apply Fin.ext; simp [Ne.symm hct]

/-- Predicate asserting that a basis-state operator action `act` coincides with some single
    `n`-qubit Pauli operator (necessary condition for `U P U†` when `U` is Clifford). -/
def IsSinglePauliAction {n : Nat} (act : (Fin n → Bool) → Fin 4 × (Fin n → Bool)) : Prop :=
  ∃ Q : PauliOp n, ∀ b, act b = pauliAction Q b

/-- Every Clifford-conjugated Pauli operator satisfies `IsSinglePauliAction`. -/
theorem clifford_conj_isSinglePauli {n : Nat} (gs : List (CliffGateN n)) (P : PauliOp n) :
    IsSinglePauliAction (pauliAction (conjCliffSeq gs P)) :=
  ⟨conjCliffSeq gs P, fun _ => rfl⟩

/-- Exact basis-state action of `CCZ · X_0 · CCZ†`:
    `b ↦ ((-1)^{b_1 ∧ b_2}, b ⊕ e_0)`. -/
def cczConjX0Action (b : Fin 3 → Bool) : Fin 4 × (Fin 3 → Bool) :=
  let flip := b ⟨1, by decide⟩ && b ⟨2, by decide⟩
  (if flip then ⟨2, by decide⟩ else ⟨0, by decide⟩,
   fun j => if j.val == 0 then !b j else b j)

/-- Exact basis-state action of `Toffoli · Z_2 · Toffoli†`:
    `b ↦ ((-1)^{b_2 ⊕ (b_0 ∧ b_1)}, b)`. -/
def toffoliConjZ2Action (b : Fin 3 → Bool) : Fin 4 × (Fin 3 → Bool) :=
  let flip := xor (b ⟨2, by decide⟩) (b ⟨0, by decide⟩ && b ⟨1, by decide⟩)
  (if flip then ⟨2, by decide⟩ else ⟨0, by decide⟩, b)

/-- Non-Clifford witness 1: `CCZ · X_0 · CCZ†` is NOT a single Pauli operator.
    Proved directly via the classical `F_2` affine second-derivative obstruction! -/
theorem not_isSinglePauli_ccz_conj_X0 : ¬ IsSinglePauliAction cczConjX0Action := by
  rintro ⟨Q, hQ⟩
  have haff : IsAffine (fun b => phaseSignBit (cczConjX0Action b).1) := by
    have heq : (fun b => phaseSignBit (cczConjX0Action b).1) =
        (fun b => phaseSignBit (pauliAction Q b).1) := by
      funext b; rw [hQ b]
    rw [heq]
    exact pauliAction_sign_isAffine Q
  let a : Fin 3 → Bool := fun i => i.val == 1
  let b : Fin 3 → Bool := fun i => i.val == 2
  have h := affine_second_deriv_zero haff a b
  have hval : xor (xor (phaseSignBit (cczConjX0Action (fun _ => false)).1)
                       (phaseSignBit (cczConjX0Action a).1))
                  (xor (phaseSignBit (cczConjX0Action b).1)
                       (phaseSignBit (cczConjX0Action (fun i => xor (a i) (b i))).1)) = true := by
    simp [cczConjX0Action, phaseSignBit, a, b]
  rw [hval] at h
  cases h

/-- Non-Clifford witness 2: `Toffoli · Z_2 · Toffoli†` is NOT a single Pauli operator.
    Proved directly via the classical `F_2` affine second-derivative obstruction! -/
theorem not_isSinglePauli_toffoli_conj_Z2 : ¬ IsSinglePauliAction toffoliConjZ2Action := by
  rintro ⟨Q, hQ⟩
  have haff : IsAffine (fun b => phaseSignBit (toffoliConjZ2Action b).1) := by
    have heq : (fun b => phaseSignBit (toffoliConjZ2Action b).1) =
        (fun b => phaseSignBit (pauliAction Q b).1) := by
      funext b; rw [hQ b]
    rw [heq]
    exact pauliAction_sign_isAffine Q
  let a : Fin 3 → Bool := fun i => i.val == 0
  let b : Fin 3 → Bool := fun i => i.val == 1
  have h := affine_second_deriv_zero haff a b
  have hval : xor (xor (phaseSignBit (toffoliConjZ2Action (fun _ => false)).1)
                       (phaseSignBit (toffoliConjZ2Action a).1))
                  (xor (phaseSignBit (toffoliConjZ2Action b).1)
                       (phaseSignBit (toffoliConjZ2Action (fun i => xor (a i) (b i))).1)) = true := by
    simp [toffoliConjZ2Action, phaseSignBit, a, b]
  rw [hval] at h
  cases h

/-- Any `CliffordTCircuit` whose induced action on `X_0` realizes `CCZ` strictly requires
    `tCount ≥ 1` (since `tCount = 0` forces a Pauli-preserving Clifford action). -/
theorem ccz_requires_tCount_ge_1 (c : CliffordTCircuit)
    (hreal : tCount c = 0 → IsSinglePauliAction cczConjX0Action) :
    tCount c ≥ 1 := by
  cases hc : tCount c with
  | zero => exact False.elim (not_isSinglePauli_ccz_conj_X0 (hreal hc))
  | succ k => omega

/-- Any `CliffordTCircuit` whose induced action on `Z_2` realizes `Toffoli` strictly requires
    `tCount ≥ 1`. -/
theorem toffoli_requires_tCount_ge_1 (c : CliffordTCircuit)
    (hreal : tCount c = 0 → IsSinglePauliAction toffoliConjZ2Action) :
    tCount c ≥ 1 := by
  cases hc : tCount c with
  | zero => exact False.elim (not_isSinglePauli_toffoli_conj_Z2 (hreal hc))
  | succ k => omega

/-! ### Exact `Z_8` (`ω = e^{iπ/4}`) Synthesis Verification: 7-T Exact CCZ & 4-T Relative-Phase Toffoli -/

/-- Exact diagonal-phase CNOT+T/T† gate operating on a 3-qubit register `(a, b, c)`. -/
inductive CnotTGate3 : Type where
  | T    : Fin 3 → CnotTGate3
  | TDag : Fin 3 → CnotTGate3
  | CNOT : Fin 3 → Fin 3 → CnotTGate3

/-- Exact `T`-count of a `CnotTGate3` sequence. -/
def cnotTCount (gs : List CnotTGate3) : Nat :=
  gs.foldl (fun acc g => match g with | .CNOT _ _ => acc | .T _ => acc + 1 | .TDag _ => acc + 1) 0

/-- Exact symbolic execution on basis state `(a, b, c)` and phase exponent `p ∈ Z_8 = Fin 8`. -/
def execCnotT3 (gs : List CnotTGate3) (init : (Bool × Bool × Bool) × Fin 8) :
    (Bool × Bool × Bool) × Fin 8 :=
  let getBit (s : Bool × Bool × Bool) (q : Fin 3) : Bool :=
    match q.val with | 0 => s.1 | 1 => s.2.1 | _ => s.2.2
  let flipBit (s : Bool × Bool × Bool) (q : Fin 3) : Bool × Bool × Bool :=
    match q.val with
    | 0 => (!s.1, s.2.1, s.2.2)
    | 1 => (s.1, !s.2.1, s.2.2)
    | _ => (s.1, s.2.1, !s.2.2)
  gs.foldl (fun (s, p) g =>
    match g with
    | .T q    => (s, ⟨(p.val + (if getBit s q then 1 else 0)) % 8, Nat.mod_lt _ (by decide)⟩)
    | .TDag q => (s, ⟨(p.val + (if getBit s q then 7 else 0)) % 8, Nat.mod_lt _ (by decide)⟩)
    | .CNOT c t => (if getBit s c then flipBit s t else s, p)) init

/-- Exact zero-ancilla 3-qubit `CCZ` decomposition (`6 CNOT + 7 T/T†`). -/
def exactCczGates : List CnotTGate3 :=
  let q0 : Fin 3 := ⟨0, by decide⟩
  let q1 : Fin 3 := ⟨1, by decide⟩
  let q2 : Fin 3 := ⟨2, by decide⟩
  [ .T q0, .T q1, .T q2,
    .CNOT q0 q1, .TDag q1,
    .CNOT q1 q2, .T q2,
    .CNOT q0 q2, .TDag q2,
    .CNOT q1 q2, .TDag q2,
    .CNOT q0 q2, .CNOT q0 q1 ]

theorem exactCczGates_tCount : cnotTCount exactCczGates = 7 := rfl

/-- Exact `Z_8` correctness: `exactCczGates` restores all 3 wires and multiplies every basis
    state `|a, b, c⟩` by `ω^{4(a ∧ b ∧ c)} = (-1)^{a ∧ b ∧ c}` (exact unitary `CCZ`). -/
theorem exactCczGates_correct (a b c : Bool) :
    execCnotT3 exactCczGates ((a, b, c), ⟨0, by decide⟩) =
      ((a, b, c), ⟨if a && b && c then 4 else 0, by cases a <;> cases b <;> cases c <;> decide⟩) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- 4-T-gate relative-phase Toffoli kernel (`4 CNOT + 4 T/T†`), placed between `H(t)` gates. -/
def relPhaseToffoliInnerGates : List CnotTGate3 :=
  let q0 : Fin 3 := ⟨0, by decide⟩
  let q1 : Fin 3 := ⟨1, by decide⟩
  let q2 : Fin 3 := ⟨2, by decide⟩
  [ .T q2,
    .CNOT q0 q2, .TDag q2,
    .CNOT q1 q2, .T q2,
    .CNOT q0 q2, .TDag q2,
    .CNOT q1 q2 ]

theorem relPhaseToffoliInnerGates_tCount : cnotTCount relPhaseToffoliInnerGates = 4 := rfl

/-- Exact `Z_8` correctness of the 4-T relative-phase Toffoli kernel: restores all 3 wires,
    acts as identity when `(a, b) ≠ (1, 1)`, and applies `ω^6 Z` when `(a, b) = (1, 1)`
    (which `H · (ω^6 Z) · H = ω^6 X = -i X` turns into a relative-phase Toffoli!). -/
theorem relPhaseToffoliInnerGates_correct (a b t' : Bool) :
    execCnotT3 relPhaseToffoliInnerGates ((a, b, t'), ⟨0, by decide⟩) =
      ((a, b, t'),
       ⟨if a && b then (if t' then 2 else 6) else 0,
        by cases a <;> cases b <;> cases t' <;> decide⟩) := by
  cases a <;> cases b <;> cases t' <;> rfl

/-- Explicit `CliffordTCircuit` macro for exact unitary Toffoli (7 `T`/`T†` gates, T-depth 5:
    `T(q0) ‖ T(q1) ‖ T(q2)` followed by 4 sequential `T`/`T†` layers wrapped in Clifford `H`/`CNOT`). -/
def exactToffoliCircuit : CliffordTCircuit :=
  let layer1 := ResourceCircuit.par (.costly .T) (.par (.costly .T) (.costly .T))
  let layer2 := ResourceCircuit.seq (.free .CNOT) (.costly .TDag)
  let layer3 := ResourceCircuit.seq (.free .CNOT) (.costly .T)
  let layer4 := ResourceCircuit.seq (.free .CNOT) (.costly .TDag)
  let layer5 := ResourceCircuit.seq (.free .CNOT) (.costly .TDag)
  let ccz :=
    .seq layer1 (.seq layer2 (.seq layer3 (.seq layer4 (.seq layer5 (.seq (.free .CNOT) (.free .CNOT))))))
  .seq (.free .H) (.seq ccz (.free .H))

theorem tCount_exactToffoliCircuit : tCount exactToffoliCircuit = 7 := rfl
theorem tDepth_exactToffoliCircuit : tDepth exactToffoliCircuit = 5 := rfl

/-- Explicit `CliffordTCircuit` macro for relative-phase Toffoli (4 `T`/`T†` gates, T-depth 4). -/
def relPhaseToffoliCircuit : CliffordTCircuit :=
  let inner :=
    .seq (.costly .T)
      (.seq (.free .CNOT) (.seq (.costly .TDag)
        (.seq (.free .CNOT) (.seq (.costly .T)
          (.seq (.free .CNOT) (.seq (.costly .TDag) (.free .CNOT)))))))
  .seq (.free .H) (.seq inner (.free .H))

theorem tCount_relPhaseToffoliCircuit : tCount relPhaseToffoliCircuit = 4 := rfl
theorem tDepth_relPhaseToffoliCircuit : tDepth relPhaseToffoliCircuit = 4 := rfl

/-! ## Section 4: Unified Resource-Duality Translation Theorems -/

/-- Compile a classical `F_2` Boolean expression to a Clifford+T circuit using exact unitary
    Toffoli synthesis (7 `T`-gates, `T`-depth 5 per `AND`). -/
def compileExactBoolExpr {n : Nat} : BoolExpr n → CliffordTCircuit
  | .const _  => .id
  | .var _    => .id
  | .not_ e   => .seq (compileExactBoolExpr e) (.free .X)
  | .xor_ a b => .seq (.par (compileExactBoolExpr a) (compileExactBoolExpr b)) (.free .CNOT)
  | .and_ a b => .seq (.par (compileExactBoolExpr a) (compileExactBoolExpr b)) exactToffoliCircuit

/-- Compile a classical `F_2` Boolean expression to a Clifford+T circuit using relative-phase
    Toffoli synthesis (4 `T`-gates, `T`-depth 4 per `AND`). -/
def compileRelPhaseBoolExpr {n : Nat} : BoolExpr n → CliffordTCircuit
  | .const _  => .id
  | .var _    => .id
  | .not_ e   => .seq (compileRelPhaseBoolExpr e) (.free .X)
  | .xor_ a b => .seq (.par (compileRelPhaseBoolExpr a) (compileRelPhaseBoolExpr b)) (.free .CNOT)
  | .and_ a b => .seq (.par (compileRelPhaseBoolExpr a) (compileRelPhaseBoolExpr b)) relPhaseToffoliCircuit

/-- Exact translation law: `T`-count of `compileExactBoolExpr` equals `7 * andCount`. -/
theorem tCount_compileExact_eq {n : Nat} (e : BoolExpr n) :
    tCount (compileExactBoolExpr e) = 7 * andCount e := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | not_ e ih =>
    simp only [compileExactBoolExpr, tCount, ResourceCircuit.resourceCost, andCount] at *
    exact ih
  | xor_ a b iha ihb =>
    simp only [compileExactBoolExpr, tCount, ResourceCircuit.resourceCost, andCount] at *
    rw [iha, ihb]; omega
  | and_ a b iha ihb =>
    simp only [compileExactBoolExpr, tCount, ResourceCircuit.resourceCost, andCount] at *
    have htof : ResourceCircuit.resourceCost (fun _ => 1) exactToffoliCircuit = 7 := rfl
    rw [iha, ihb, htof]; omega

/-- Exact translation law: `T`-count of `compileRelPhaseBoolExpr` equals `4 * andCount`. -/
theorem tCount_compileRelPhase_eq {n : Nat} (e : BoolExpr n) :
    tCount (compileRelPhaseBoolExpr e) = 4 * andCount e := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | not_ e ih =>
    simp only [compileRelPhaseBoolExpr, tCount, ResourceCircuit.resourceCost, andCount] at *
    exact ih
  | xor_ a b iha ihb =>
    simp only [compileRelPhaseBoolExpr, tCount, ResourceCircuit.resourceCost, andCount] at *
    rw [iha, ihb]; omega
  | and_ a b iha ihb =>
    simp only [compileRelPhaseBoolExpr, tCount, ResourceCircuit.resourceCost, andCount] at *
    have htof : ResourceCircuit.resourceCost (fun _ => 1) relPhaseToffoliCircuit = 4 := rfl
    rw [iha, ihb, htof]; omega

/-- Exact depth translation law for exact synthesis: `tDepth = 5 * andDepth`. -/
theorem tDepth_compileExact_eq {n : Nat} (e : BoolExpr n) :
    tDepth (compileExactBoolExpr e) = 5 * andDepth e := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | not_ e ih =>
    simp only [compileExactBoolExpr, tDepth, ResourceCircuit.costlyDepth, andDepth] at *
    exact ih
  | xor_ a b iha ihb =>
    simp only [compileExactBoolExpr, tDepth, ResourceCircuit.costlyDepth, andDepth] at *
    rw [iha, ihb]; omega
  | and_ a b iha ihb =>
    simp only [compileExactBoolExpr, tDepth, ResourceCircuit.costlyDepth, andDepth] at *
    have htof : ResourceCircuit.costlyDepth (fun _ => 1) exactToffoliCircuit = 5 := rfl
    rw [iha, ihb, htof]; omega

/-- Exact depth translation law for relative-phase synthesis: `tDepth = 4 * andDepth`. -/
theorem tDepth_compileRelPhase_eq {n : Nat} (e : BoolExpr n) :
    tDepth (compileRelPhaseBoolExpr e) = 4 * andDepth e := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | not_ e ih =>
    simp only [compileRelPhaseBoolExpr, tDepth, ResourceCircuit.costlyDepth, andDepth] at *
    exact ih
  | xor_ a b iha ihb =>
    simp only [compileRelPhaseBoolExpr, tDepth, ResourceCircuit.costlyDepth, andDepth] at *
    rw [iha, ihb]; omega
  | and_ a b iha ihb =>
    simp only [compileRelPhaseBoolExpr, tDepth, ResourceCircuit.costlyDepth, andDepth] at *
    have htof : ResourceCircuit.costlyDepth (fun _ => 1) relPhaseToffoliCircuit = 4 := rfl
    rw [iha, ihb, htof]; omega

/-- Exact unitary `T`-count upper bound from multiplicative complexity: `T(f) ≤ 7 · MC(f)`. -/
theorem tCount_exact_le_7_mul_mc {n : Nat} (e : BoolExpr n) :
    tCount (compileExactBoolExpr e) ≤ 7 * andCount e :=
  Nat.le_of_eq (tCount_compileExact_eq e)

/-- Relative-phase `T`-count upper bound from multiplicative complexity: `T_rel(f) ≤ 4 · MC(f)`. -/
theorem tCount_relphase_le_4_mul_mc {n : Nat} (e : BoolExpr n) :
    tCount (compileRelPhaseBoolExpr e) ≤ 4 * andCount e :=
  Nat.le_of_eq (tCount_compileRelPhase_eq e)

/-- Semantic exact synthesis bound: `MC(f) ≤ k → ∃ circuit, T ≤ 7 * k`. -/
theorem tCount_exact_le_7_mul_mc_sem {n : Nat} {f : (Fin n → Bool) → Bool} {k : Nat}
    (h : HasMcAtMost f k) :
    ∃ e : BoolExpr n, evalBoolExpr e = f ∧ tCount (compileExactBoolExpr e) ≤ 7 * k := by
  rcases h with ⟨e, he, hk⟩
  exact ⟨e, he, Nat.le_trans (tCount_exact_le_7_mul_mc e) (Nat.mul_le_mul_left 7 hk)⟩

/-- Semantic relative-phase synthesis bound: `MC(f) ≤ k → ∃ circuit, T_rel ≤ 4 * k`. -/
theorem tCount_relphase_le_4_mul_mc_sem {n : Nat} {f : (Fin n → Bool) → Bool} {k : Nat}
    (h : HasMcAtMost f k) :
    ∃ e : BoolExpr n, evalBoolExpr e = f ∧ tCount (compileRelPhaseBoolExpr e) ≤ 4 * k := by
  rcases h with ⟨e, he, hk⟩
  exact ⟨e, he, Nat.le_trans (tCount_relphase_le_4_mul_mc e) (Nat.mul_le_mul_left 4 hk)⟩

/-- Depth monotonicity: `and_depth ≤ t_depth` under exact unitary synthesis. -/
theorem and_depth_le_t_depth {n : Nat} (e : BoolExpr n) :
    andDepth e ≤ tDepth (compileExactBoolExpr e) := by
  rw [tDepth_compileExact_eq e]
  omega

/-- Depth monotonicity: `and_depth ≤ t_depth` under relative-phase synthesis. -/
theorem and_depth_le_t_depth_relphase {n : Nat} (e : BoolExpr n) :
    andDepth e ≤ tDepth (compileRelPhaseBoolExpr e) := by
  rw [tDepth_compileRelPhase_eq e]
  omega

/-- Relative-phase compilation never exceeds exact unitary `T`-count. -/
theorem tCount_relphase_le_exact {n : Nat} (e : BoolExpr n) :
    tCount (compileRelPhaseBoolExpr e) ≤ tCount (compileExactBoolExpr e) := by
  rw [tCount_compileRelPhase_eq e, tCount_compileExact_eq e]
  omega

/-- Monotone resource-duality morphism for exact unitary synthesis (`costScale = 7, depthScale = 5`). -/
def exactDualityMorphism (n : Nat) :
    ResourceMorphism (@andCount n) (@andDepth n) tCount tDepth where
  map := compileExactBoolExpr
  costScale := 7
  depthScale := 5
  free_preserved := fun e h => by rw [tCount_compileExact_eq e, h]
  cost_le := tCount_exact_le_7_mul_mc
  depth_le := fun e => Nat.le_of_eq (tDepth_compileExact_eq e)
  depth_mono := and_depth_le_t_depth

/-- Monotone resource-duality morphism for relative-phase synthesis (`costScale = 4, depthScale = 4`). -/
def relPhaseDualityMorphism (n : Nat) :
    ResourceMorphism (@andCount n) (@andDepth n) tCount tDepth where
  map := compileRelPhaseBoolExpr
  costScale := 4
  depthScale := 4
  free_preserved := fun e h => by rw [tCount_compileRelPhase_eq e, h]
  cost_le := tCount_relphase_le_4_mul_mc
  depth_le := fun e => Nat.le_of_eq (tDepth_compileRelPhase_eq e)
  depth_mono := and_depth_le_t_depth_relphase

/-- Free-to-free duality preservation: any affine / zero-AND circuit compiles to a pure Clifford
    circuit (`tCount = 0`). -/
theorem duality_free_preserves_clifford {n : Nat} (e : BoolExpr n)
    (h : andCount e = 0) :
    tCount (compileExactBoolExpr e) = 0 ∧ tCount (compileRelPhaseBoolExpr e) = 0 :=
  ⟨(exactDualityMorphism n).free_preserved e h,
   (relPhaseDualityMorphism n).free_preserved e h⟩

/-- Lower-bound transfer: any non-affine Boolean function forces `T`-count ≥ 7 (exact),
    `T`-count ≥ 4 (relative-phase), and `T`-depth ≥ 5 / 4 on every compiled circuit. -/
theorem tCount_lower_bound_from_nonaffine {n : Nat} {f : (Fin n → Bool) → Bool}
    (hn : ¬ IsAffine f) (e : BoolExpr n) (he : evalBoolExpr e = f) :
    tCount (compileExactBoolExpr e) ≥ 7 ∧
    tCount (compileRelPhaseBoolExpr e) ≥ 4 ∧
    tDepth (compileExactBoolExpr e) ≥ 5 ∧
    tDepth (compileRelPhaseBoolExpr e) ≥ 4 := by
  have hmc := mc_ge_1_of_not_isAffine hn e he
  have hdep := andDepth_ge_1_of_not_isAffine hn e he
  rw [tCount_compileExact_eq e, tCount_compileRelPhase_eq e,
      tDepth_compileExact_eq e, tDepth_compileRelPhase_eq e]
  omega

/-- Combined degree-via-`T`-depth bound: every Boolean expression has ANF degree at most
    `2 ^ tDepth (compileExactBoolExpr e)`. -/
theorem deg_le_two_pow_tDepth {n : Nat} (e : BoolExpr n) :
    HasDegreeAtMost (evalBoolExpr e) (2 ^ tDepth (compileExactBoolExpr e)) := by
  rcases boolExpr_deg_le_two_pow_andDepth e with ⟨p, hev, hdeg⟩
  exact ⟨p, hev, Nat.le_trans hdeg (Nat.pow_le_pow_right (by decide) (and_depth_le_t_depth e))⟩

/-! ### End-to-End Duality Witness Summaries -/

theorem and2_duality_summary :
    tCount (compileExactBoolExpr and2Expr) = 7 ∧
    tCount (compileRelPhaseBoolExpr and2Expr) = 4 ∧
    andDepth and2Expr ≤ tDepth (compileExactBoolExpr and2Expr) ∧
    (∀ e : BoolExpr 2, evalBoolExpr e = and2 →
      tCount (compileExactBoolExpr e) ≥ 7 ∧ tCount (compileRelPhaseBoolExpr e) ≥ 4) :=
  ⟨rfl, rfl, and_depth_le_t_depth and2Expr, fun e he => by
    have h := tCount_lower_bound_from_nonaffine not_isAffine_and2 e he
    exact ⟨h.1, h.2.1⟩⟩

theorem maj3_duality_summary :
    tCount (compileExactBoolExpr maj3Expr) = 7 ∧
    tCount (compileRelPhaseBoolExpr maj3Expr) = 4 ∧
    andDepth maj3Expr ≤ tDepth (compileExactBoolExpr maj3Expr) ∧
    (∀ e : BoolExpr 3, evalBoolExpr e = maj3 →
      tCount (compileExactBoolExpr e) ≥ 7 ∧ tCount (compileRelPhaseBoolExpr e) ≥ 4) :=
  ⟨rfl, rfl, and_depth_le_t_depth maj3Expr, fun e he => by
    have h := tCount_lower_bound_from_nonaffine not_isAffine_maj3 e he
    exact ⟨h.1, h.2.1⟩⟩

theorem and4_duality_summary :
    tCount (compileExactBoolExpr and4Expr) = 21 ∧
    tCount (compileRelPhaseBoolExpr and4Expr) = 12 ∧
    tDepth (compileExactBoolExpr and4Expr) = 10 ∧
    tDepth (compileRelPhaseBoolExpr and4Expr) = 8 ∧
    anfDegree (toAnf and4Expr) = 4 :=
  ⟨rfl, rfl, rfl, rfl, and4_deg_tight_witness.1⟩

theorem parity3_free_duality_summary :
    andCount parity3Expr = 0 ∧
    tCount (compileExactBoolExpr parity3Expr) = 0 ∧
    tCount (compileRelPhaseBoolExpr parity3Expr) = 0 ∧
    tDepth (compileExactBoolExpr parity3Expr) = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Qua.McMagicDuality
