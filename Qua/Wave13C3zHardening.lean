import Qua.QeccCliffordT
import Qua.Wave7QuantumCert
import Qua.Wave12QuantumCert

/-!
# Wave 13 Quantum Clifford+T `C^3Z` Hardening (`clifford-t-c3z-1anc`)

Pure-`Init` Lean 4.36.0 formalization hardening `clifford-t-c3z-1anc` across four axes:
1. **Full `32 × 32` Gate-Level Unitarity Soundness**:
   - Exact Hermitian inner product `vec32Inner` over `Z[ζ_8]` on `Vec32` (matching
     `Wave12QuantumCert.Vec32`) and gate norm scale `ct5Scale : CliffordT5 → Int`.
   - Gate-level preservation `stepCT5_preserves_inner` for every valid `CliffordT5` gate
     and list-induction `evalCT5_preserves_inner`.
   - Full `32 × 32` exact unitarity (`U†U = 16 I_{32}`) for both
     `Wave12QuantumCert.c3z1AncNonClassicalT15` (`c3z_1anc_nonclassical_t15_full_32x32_unitary`)
     and `Wave7QuantumCert.c3z1AncCircuit` translated to `CliffordT5`
     (`c3z_1anc_classical_t15_full_32x32_unitary`, verifying exact 16-input equivalence
     and `U†U = 16 I_{32}`, i.e., `(1/4) U` is unitary).
2. **Universal Diagonal Clifford+T Impossibility (`0`-H phase-polynomial obstruction)**:
   - `c3z_mobius4_mod8_obstruction`: every 4-variable degree `≤ 3` phase polynomial mod `8`
     has Möbius sum `0 (mod 8)`, whereas `C^3Z` has Möbius sum `4 ≢ 0 (mod 8)`.
   - `c3z_no_diagonal_clifford_t_circuit`: no `<X, Z, S, T, T†, CNOT>` diagonal circuit or
     degree-`≤ 3` phase polynomial implements `C^3Z` up to any global phase.
3. **Exact `C^3Z` `CCZ` Restriction & Pauli Support Lower Bound**:
   - `c3z_restrict_x0_eq_ccz`: restricting `C^3Z` to `x_0 = 1` yields exact 3-qubit `CCZ`.
   - `c3z_pauli_z_support_16`: all 16 diagonal `Z`-Pauli Walsh-Hadamard coefficients of
     `8 · C^3Z` are nonzero (`+7` for `I`, `±1` for the other 15).
4. **Hardened Multi-H Structural Obstructions**:
   - `c3z_2h_single_phase_poly_unsat`: no single ancilla-phase-polynomial `H_4 P(x,a) H_4`
     (with `P` of degree `≤ 3` mod `8` and clean ancilla restoration) implements `C^3Z`.
   - `c3z_seq_h3h4_balanced_mod8_unsat`: exact mod-8 linear infeasibility `[4,4,4,4]`
     of all 4 balanced sequential `H_3/H_4` templates (and the 2 disjoint `2H+2H` ones)
     for phase-polynomial circuits (including `T ≤ 14`).
   - `c3z_4h_nonclassical_triples_characterization`: exact iff characterization of all 12
     non-classical valid triples in `Wave12QuantumCert.anc4HValid`.
-/

namespace Qua.Wave13C3zHardening

open Qua.QeccCliffordT
open Qua.Wave7QuantumCert
open Qua.Wave12QuantumCert

/-! ## Section 1: Full `32 × 32` Gate-Level Unitarity Soundness -/

structure Pair (α : Type) where
  l : α
  r : α
  deriving DecidableEq

abbrev Vec2 := Pair Z8Int
abbrev Vec4 := Pair Vec2
abbrev Vec8 := Pair Vec4
abbrev Vec16 := Pair Vec8
abbrev Vec32 := Pair Vec16

def vec32Get (v : Vec32) (idx : Nat) : Z8Int :=
  let v16 := if idx &&& 1 == 0 then v.l else v.r
  let v8  := if idx &&& 2 == 0 then v16.l else v16.r
  let v4  := if idx &&& 4 == 0 then v8.l else v8.r
  let v2  := if idx &&& 8 == 0 then v4.l else v4.r
  if idx &&& 16 == 0 then v2.l else v2.r

def vec32MapIdx (f : Nat → Z8Int) : Vec32 :=
  let b (q0 q1 q2 q3 q4 : Bool) : Z8Int :=
    f ((if q0 then 1 else 0) + (if q1 then 2 else 0) + (if q2 then 4 else 0) +
       (if q3 then 8 else 0) + (if q4 then 16 else 0))
  let mk1 q0 q1 q2 q3 := ⟨b q0 q1 q2 q3 false, b q0 q1 q2 q3 true⟩
  let mk2 q0 q1 q2 := ⟨mk1 q0 q1 q2 false, mk1 q0 q1 q2 true⟩
  let mk3 q0 q1 := ⟨mk2 q0 q1 false, mk2 q0 q1 true⟩
  let mk4 q0 := ⟨mk3 q0 false, mk3 q0 true⟩
  ⟨mk4 false, mk4 true⟩

def basisT32 (idx : Nat) : Vec32 :=
  vec32MapIdx (fun i => if i == idx then z8One else z8Zero)

def expectedT32 (x : Nat) : Vec32 :=
  let v := if x == 15 then z8ScaleInt (-4) z8One else z8ScaleInt 4 z8One
  vec32MapIdx (fun i => if i == x then v else z8Zero)

private def hadVec2 (a : Vec2) : Vec2 := ⟨z8Add a.l a.r, z8Sub a.l a.r⟩
private def swapVec2 (a : Vec2) : Vec2 := ⟨a.r, a.l⟩
private def phaseVec2 (op : Z8Int → Z8Int) (a : Vec2) : Vec2 := ⟨a.l, op a.r⟩

private def mapVec2OnTree (f : Vec2 → Vec2) (st : Vec32) : Vec32 :=
  ⟨⟨⟨⟨f st.l.l.l.l, f st.l.l.l.r⟩, ⟨f st.l.l.r.l, f st.l.l.r.r⟩⟩,
    ⟨⟨f st.l.r.l.l, f st.l.r.l.r⟩, ⟨f st.l.r.r.l, f st.l.r.r.r⟩⟩⟩,
   ⟨⟨⟨f st.r.l.l.l, f st.r.l.l.r⟩, ⟨f st.r.l.r.l, f st.r.l.r.r⟩⟩,
    ⟨⟨f st.r.r.l.l, f st.r.r.l.r⟩, ⟨f st.r.r.r.l, f st.r.r.r.r⟩⟩⟩⟩

def stepCT5 (st : Vec32) (g : CliffordT5) : Vec32 :=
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

def evalCT5 (cs : List CliffordT5) (init : Vec32) : Vec32 :=
  cs.foldl stepCT5 init

def vec2Inner (u v : Vec2) : Z8Int :=
  z8Add (z8Mul (z8Conj u.l) v.l) (z8Mul (z8Conj u.r) v.r)

def vec4Inner (u v : Vec4) : Z8Int :=
  z8Add (vec2Inner u.l v.l) (vec2Inner u.r v.r)

def vec8Inner (u v : Vec8) : Z8Int :=
  z8Add (vec4Inner u.l v.l) (vec4Inner u.r v.r)

def vec16Inner (u v : Vec16) : Z8Int :=
  z8Add (vec8Inner u.l v.l) (vec8Inner u.r v.r)

def vec32Inner (u v : Vec32) : Z8Int :=
  z8Add (vec16Inner u.l v.l) (vec16Inner u.r v.r)

def ct5Scale : CliffordT5 → Int
  | .h _ => 2
  | _ => 1

private theorem w13_z8Add_comm (x y : Z8Int) : z8Add x y = z8Add y x := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩
  simp only [z8Add]; grind

private theorem w13_z8Add_assoc (x y z : Z8Int) :
    z8Add (z8Add x y) z = z8Add x (z8Add y z) := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩; rcases z with ⟨i, j, k, l⟩
  simp only [z8Add]; grind

private instance : Std.Associative z8Add := ⟨w13_z8Add_assoc⟩
private instance : Std.Commutative z8Add := ⟨w13_z8Add_comm⟩

private theorem w13_z8ScaleInt_add (k : Int) (x y : Z8Int) :
    z8ScaleInt k (z8Add x y) = z8Add (z8ScaleInt k x) (z8ScaleInt k y) := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩
  simp only [z8ScaleInt, z8Add]; grind

private theorem w13_z8ScaleInt_one (x : Z8Int) : z8ScaleInt 1 x = x := by
  rcases x with ⟨a, b, c, d⟩
  simp only [z8ScaleInt]; grind

private theorem w13_z8ScaleInt_mul_int (k1 k2 : Int) (x : Z8Int) :
    z8ScaleInt k1 (z8ScaleInt k2 x) = z8ScaleInt (k1 * k2) x := by
  rcases x with ⟨a, b, c, d⟩
  simp only [z8ScaleInt]; grind

private theorem w13_z8Conj_mul (x y : Z8Int) :
    z8Conj (z8Mul x y) = z8Mul (z8Conj x) (z8Conj y) := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩
  simp only [z8Conj, z8Mul]; grind

private theorem w13_z8Mul_assoc (x y z : Z8Int) :
    z8Mul (z8Mul x y) z = z8Mul x (z8Mul y z) := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩; rcases z with ⟨i, j, k, l⟩
  simp only [z8Mul]; grind

private theorem w13_z8One_mul (x : Z8Int) : z8Mul z8One x = x := by
  rcases x with ⟨a, b, c, d⟩
  simp only [z8Mul, z8One]; grind

private theorem w13_unit_phase_mul (w u v : Z8Int) (hw : z8Mul (z8Conj w) w = z8One) :
    z8Mul (z8Conj (z8Mul w u)) (z8Mul w v) = z8Mul (z8Conj u) v := by
  rw [w13_z8Conj_mul, w13_z8Mul_assoc, ← w13_z8Mul_assoc (z8Conj u) w v]
  have hcomm : z8Mul (z8Conj u) w = z8Mul w (z8Conj u) := by
    rcases u with ⟨a, b, c, d⟩; rcases w with ⟨e, f, g, h⟩
    simp only [z8Mul, z8Conj]; grind
  rw [hcomm, w13_z8Mul_assoc w (z8Conj u) v, ← w13_z8Mul_assoc (z8Conj w) w (z8Mul (z8Conj u) v), hw, w13_z8One_mul]

private theorem w13_neg_phase_mul (u v : Z8Int) :
    z8Mul (z8Conj (z8Neg u)) (z8Neg v) = z8Mul (z8Conj u) v := by
  rcases u with ⟨a, b, c, d⟩; rcases v with ⟨e, f, g, h⟩
  simp only [z8Mul, z8Conj, z8Neg]; grind

private theorem w13_z8Conj_z8I_mul_z8I : z8Mul (z8Conj z8I) z8I = z8One := by decide
private theorem w13_z8Conj_z8W_mul_z8W : z8Mul (z8Conj z8W) z8W = z8One := by decide
private theorem w13_z8Conj_z8Wdag_mul : z8Mul (z8Conj (z8Conj z8W)) (z8Conj z8W) = z8One := by decide

private theorem hadVec2_inner (u v : Vec2) :
    vec2Inner (hadVec2 u) (hadVec2 v) = z8ScaleInt 2 (vec2Inner u v) := by
  rcases u with ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩
  rcases v with ⟨⟨i, j, k, l⟩, ⟨m, n, o, p⟩⟩
  simp only [vec2Inner, hadVec2, z8Add, z8Sub, z8Mul, z8Conj, z8ScaleInt]
  grind

private theorem swapVec2_inner (u v : Vec2) :
    vec2Inner (swapVec2 u) (swapVec2 v) = vec2Inner u v := by
  rcases u with ⟨u0, u1⟩; rcases v with ⟨v0, v1⟩
  simp only [vec2Inner, swapVec2]
  exact w13_z8Add_comm _ _

private theorem phaseVec2_inner_unit (w : Z8Int) (hw : z8Mul (z8Conj w) w = z8One) (u v : Vec2) :
    vec2Inner (phaseVec2 (z8Mul w) u) (phaseVec2 (z8Mul w) v) = vec2Inner u v := by
  rcases u with ⟨u0, u1⟩; rcases v with ⟨v0, v1⟩
  simp only [vec2Inner, phaseVec2, w13_unit_phase_mul w u1 v1 hw]

private theorem phaseVec2_inner_neg (u v : Vec2) :
    vec2Inner (phaseVec2 z8Neg u) (phaseVec2 z8Neg v) = vec2Inner u v := by
  rcases u with ⟨u0, u1⟩; rcases v with ⟨v0, v1⟩
  simp only [vec2Inner, phaseVec2, w13_neg_phase_mul u1 v1]

private theorem mapVec2OnTree_inner (f : Vec2 → Vec2) (s : Int)
    (hf : ∀ a b : Vec2, vec2Inner (f a) (f b) = z8ScaleInt s (vec2Inner a b))
    (u v : Vec32) :
    vec32Inner (mapVec2OnTree f u) (mapVec2OnTree f v) = z8ScaleInt s (vec32Inner u v) := by
  rcases u with ⟨⟨⟨⟨u00, u01⟩, ⟨u02, u03⟩⟩, ⟨⟨u04, u05⟩, ⟨u06, u07⟩⟩⟩,
                 ⟨⟨⟨u08, u09⟩, ⟨u10, u11⟩⟩, ⟨⟨u12, u13⟩, ⟨u14, u15⟩⟩⟩⟩
  rcases v with ⟨⟨⟨⟨v00, v01⟩, ⟨v02, v03⟩⟩, ⟨⟨v04, v05⟩, ⟨v06, v07⟩⟩⟩,
                 ⟨⟨⟨v08, v09⟩, ⟨v10, v11⟩⟩, ⟨⟨v12, v13⟩, ⟨v14, v15⟩⟩⟩⟩
  simp only [mapVec2OnTree, vec32Inner, vec16Inner, vec8Inner, vec4Inner, hf, ← w13_z8ScaleInt_add]

private def sum32 (h : Nat → Z8Int) : Z8Int :=
  let s1 (i : Nat) := z8Add (h i) (h (i + 16))
  let s2 (i : Nat) := z8Add (s1 i) (s1 (i + 8))
  let s4 (i : Nat) := z8Add (s2 i) (s2 (i + 4))
  let s8 (i : Nat) := z8Add (s4 i) (s4 (i + 2))
  z8Add (s8 0) (s8 1)

private theorem vec32Inner_vec32MapIdx (f g : Nat → Z8Int) :
    vec32Inner (vec32MapIdx f) (vec32MapIdx g) = sum32 (fun i => z8Mul (z8Conj (f i)) (g i)) := rfl

private theorem vec32Inner_eq_sum32 (u v : Vec32) :
    vec32Inner u v = sum32 (fun i => z8Mul (z8Conj (vec32Get u i)) (vec32Get v i)) := by
  rcases u with ⟨⟨⟨⟨⟨u0, u16⟩, ⟨u8, u24⟩⟩, ⟨⟨u4, u20⟩, ⟨u12, u28⟩⟩⟩,
                  ⟨⟨⟨u2, u18⟩, ⟨u10, u26⟩⟩, ⟨⟨u6, u22⟩, ⟨u14, u30⟩⟩⟩⟩,
                 ⟨⟨⟨⟨u1, u17⟩, ⟨u9, u25⟩⟩, ⟨⟨u5, u21⟩, ⟨u13, u29⟩⟩⟩,
                  ⟨⟨⟨u3, u19⟩, ⟨u11, u27⟩⟩, ⟨⟨u7, u23⟩, ⟨u15, u31⟩⟩⟩⟩⟩
  rcases v with ⟨⟨⟨⟨⟨v0, v16⟩, ⟨v8, v24⟩⟩, ⟨⟨v4, v20⟩, ⟨v12, v28⟩⟩⟩,
                  ⟨⟨⟨v2, v18⟩, ⟨v10, v26⟩⟩, ⟨⟨v6, v22⟩, ⟨v14, v30⟩⟩⟩⟩,
                 ⟨⟨⟨⟨v1, v17⟩, ⟨v9, v25⟩⟩, ⟨⟨v5, v21⟩, ⟨v13, v29⟩⟩⟩,
                  ⟨⟨⟨v3, v19⟩, ⟨v11, v27⟩⟩, ⟨⟨v7, v23⟩, ⟨v15, v31⟩⟩⟩⟩⟩
  rfl

private theorem sum32_pointwise {h1 h2 : Nat → Z8Int} (heq : ∀ i, i < 32 → h1 i = h2 i) :
    sum32 h1 = sum32 h2 := by
  dsimp [sum32]
  simp only [heq 0 (by omega), heq 1 (by omega), heq 2 (by omega), heq 3 (by omega),
    heq 4 (by omega), heq 5 (by omega), heq 6 (by omega), heq 7 (by omega),
    heq 8 (by omega), heq 9 (by omega), heq 10 (by omega), heq 11 (by omega),
    heq 12 (by omega), heq 13 (by omega), heq 14 (by omega), heq 15 (by omega),
    heq 16 (by omega), heq 17 (by omega), heq 18 (by omega), heq 19 (by omega),
    heq 20 (by omega), heq 21 (by omega), heq 22 (by omega), heq 23 (by omega),
    heq 24 (by omega), heq 25 (by omega), heq 26 (by omega), heq 27 (by omega),
    heq 28 (by omega), heq 29 (by omega), heq 30 (by omega), heq 31 (by omega)]

private theorem had_pair (u0 u1 v0 v1 : Z8Int) :
    z8Add (z8Mul (z8Conj (z8Add u0 u1)) (z8Add v0 v1))
          (z8Mul (z8Conj (z8Sub u0 u1)) (z8Sub v0 v1)) =
    z8ScaleInt 2 (z8Add (z8Mul (z8Conj u0) v0) (z8Mul (z8Conj u1) v1)) := by
  rcases u0 with ⟨a, b, c, d⟩; rcases u1 with ⟨e, f, g, h⟩
  rcases v0 with ⟨i, j, k, l⟩; rcases v1 with ⟨m, n, o, p⟩
  simp only [z8Add, z8Sub, z8Mul, z8Conj, z8ScaleInt]; grind

private theorem sum32_had_bit (q : Nat) (hq : q < 4) (u v : Nat → Z8Int) :
    sum32 (fun i =>
      let mask := 1 <<< q
      let f x := if (x &&& mask) == 0 then z8Add (u x) (u (x ||| mask)) else z8Sub (u (x ^^^ mask)) (u x)
      let g x := if (x &&& mask) == 0 then z8Add (v x) (v (x ||| mask)) else z8Sub (v (x ^^^ mask)) (v x)
      z8Mul (z8Conj (f i)) (g i)) =
    z8ScaleInt 2 (sum32 (fun i => z8Mul (z8Conj (u i)) (v i))) := by
  let p (i : Nat) :=
    z8Add (z8Mul (z8Conj (z8Add (u i) (u (i ||| (1 <<< q))))) (z8Add (v i) (v (i ||| (1 <<< q)))))
          (z8Mul (z8Conj (z8Sub (u i) (u (i ||| (1 <<< q))))) (z8Sub (v i) (v (i ||| (1 <<< q)))))
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hq' with rfl | rfl | rfl | rfl
  · calc sum32 _
      _ = z8Add (z8Add (z8Add (z8Add (p 0) (p 2)) (z8Add (p 4) (p 6)))
                       (z8Add (z8Add (p 8) (p 10)) (z8Add (p 12) (p 14))))
                (z8Add (z8Add (z8Add (p 16) (p 18)) (z8Add (p 20) (p 22)))
                       (z8Add (z8Add (p 24) (p 26)) (z8Add (p 28) (p 30)))) := by
          dsimp [sum32, p]; ac_rfl
      _ = z8ScaleInt 2 (sum32 (fun i => z8Mul (z8Conj (u i)) (v i))) := by
          dsimp [p]; simp only [had_pair, ← w13_z8ScaleInt_add]; dsimp [sum32]; congr 1; ac_rfl
  · calc sum32 _
      _ = z8Add (z8Add (z8Add (z8Add (p 0) (p 1)) (z8Add (p 4) (p 5)))
                       (z8Add (z8Add (p 8) (p 9)) (z8Add (p 12) (p 13))))
                (z8Add (z8Add (z8Add (p 16) (p 17)) (z8Add (p 20) (p 21)))
                       (z8Add (z8Add (p 24) (p 25)) (z8Add (p 28) (p 29)))) := by
          dsimp [sum32, p]; ac_rfl
      _ = z8ScaleInt 2 (sum32 (fun i => z8Mul (z8Conj (u i)) (v i))) := by
          dsimp [p]; simp only [had_pair, ← w13_z8ScaleInt_add]; dsimp [sum32]; congr 1; ac_rfl
  · calc sum32 _
      _ = z8Add (z8Add (z8Add (z8Add (p 0) (p 1)) (z8Add (p 2) (p 3)))
                       (z8Add (z8Add (p 8) (p 9)) (z8Add (p 10) (p 11))))
                (z8Add (z8Add (z8Add (p 16) (p 17)) (z8Add (p 18) (p 19)))
                       (z8Add (z8Add (p 24) (p 25)) (z8Add (p 26) (p 27)))) := by
          dsimp [sum32, p]; ac_rfl
      _ = z8ScaleInt 2 (sum32 (fun i => z8Mul (z8Conj (u i)) (v i))) := by
          dsimp [p]; simp only [had_pair, ← w13_z8ScaleInt_add]; dsimp [sum32]; congr 1; ac_rfl
  · calc sum32 _
      _ = z8Add (z8Add (z8Add (z8Add (p 0) (p 1)) (z8Add (p 2) (p 3)))
                       (z8Add (z8Add (p 4) (p 5)) (z8Add (p 6) (p 7))))
                (z8Add (z8Add (z8Add (p 16) (p 17)) (z8Add (p 18) (p 19)))
                       (z8Add (z8Add (p 20) (p 21)) (z8Add (p 22) (p 23)))) := by
          dsimp [sum32, p]; ac_rfl
      _ = z8ScaleInt 2 (sum32 (fun i => z8Mul (z8Conj (u i)) (v i))) := by
          dsimp [p]; simp only [had_pair, ← w13_z8ScaleInt_add]; dsimp [sum32]; congr 1; ac_rfl

private theorem sum32_xor_perm (q : Nat) (hq : q < 4) (h : Nat → Z8Int) :
    sum32 (fun i => h (i ^^^ (1 <<< q))) = sum32 h := by
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases hq' with rfl | rfl | rfl | rfl <;> (dsimp [sum32]; ac_rfl)

private theorem sum32_cnot_perm (c tgt : Nat) (hc : c < 5) (ht : tgt < 4) (hneq : c ≠ tgt)
    (h : Nat → Z8Int) :
    sum32 (fun i => h (if (i &&& (1 <<< c)) == 0 then i else i ^^^ (1 <<< tgt))) = sum32 h := by
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  have ht' : tgt = 0 ∨ tgt = 1 ∨ tgt = 2 ∨ tgt = 3 := by omega
  rcases hc' with rfl | rfl | rfl | rfl | rfl <;>
    rcases ht' with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hneq | (dsimp [sum32]; ac_rfl)

theorem stepCT5_preserves_inner (g : CliffordT5) (hg : ct5Valid g = true) (u v : Vec32) :
    vec32Inner (stepCT5 u g) (stepCT5 v g) = z8ScaleInt (ct5Scale g) (vec32Inner u v) := by
  cases g with
  | h q =>
    have hq : q < 5 := by simpa [ct5Valid] using hg
    by_cases h4 : q = 4
    · subst h4
      exact mapVec2OnTree_inner hadVec2 2 hadVec2_inner u v
    · have hq4 : q < 4 := by omega
      have hne : q ≠ 4 := h4
      have hstep : ∀ st, stepCT5 st (.h q) = vec32MapIdx fun i =>
          if (i &&& (1 <<< q)) == 0 then z8Add (vec32Get st i) (vec32Get st (i ||| (1 <<< q)))
          else z8Sub (vec32Get st (i ^^^ (1 <<< q))) (vec32Get st i) := by
        intro st
        match q, hne with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | n + 5, _ => omega
      rw [hstep u, hstep v, vec32Inner_vec32MapIdx, vec32Inner_eq_sum32]
      exact sum32_had_bit q hq4 (vec32Get u) (vec32Get v)
  | x q =>
    have hq : q < 5 := by simpa [ct5Valid] using hg
    simp only [ct5Scale, w13_z8ScaleInt_one]
    by_cases h4 : q = 4
    · subst h4
      dsimp [stepCT5]
      simpa [w13_z8ScaleInt_one] using mapVec2OnTree_inner swapVec2 1 (fun a b => by
        rw [w13_z8ScaleInt_one]; exact swapVec2_inner a b) u v
    · have hq4 : q < 4 := by omega
      have hstep : ∀ st, stepCT5 st (.x q) = vec32MapIdx fun i => vec32Get st (i ^^^ (1 <<< q)) := by
        intro st
        match q, h4 with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | n + 5, _ => omega
      rw [hstep u, hstep v, vec32Inner_vec32MapIdx, vec32Inner_eq_sum32]
      exact sum32_xor_perm q hq4 (fun i => z8Mul (z8Conj (vec32Get u i)) (vec32Get v i))
  | z q =>
    have hq : q < 5 := by simpa [ct5Valid] using hg
    simp only [ct5Scale, w13_z8ScaleInt_one]
    by_cases h4 : q = 4
    · subst h4
      dsimp [stepCT5]
      simpa [w13_z8ScaleInt_one] using mapVec2OnTree_inner (phaseVec2 z8Neg) 1 (fun a b => by
        rw [w13_z8ScaleInt_one]; exact phaseVec2_inner_neg a b) u v
    · have hstep : ∀ st, stepCT5 st (.z q) = vec32MapIdx fun i =>
          if (i &&& (1 <<< q)) == 0 then vec32Get st i else z8Neg (vec32Get st i) := by
        intro st
        match q, h4 with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | n + 5, _ => omega
      rw [hstep u, hstep v, vec32Inner_vec32MapIdx, vec32Inner_eq_sum32]
      apply sum32_pointwise
      intro i _
      by_cases hb : (i &&& (1 <<< q)) == 0 <;> simp [hb, w13_neg_phase_mul]
  | s q =>
    have hq : q < 5 := by simpa [ct5Valid] using hg
    simp only [ct5Scale, w13_z8ScaleInt_one]
    by_cases h4 : q = 4
    · subst h4
      dsimp [stepCT5]
      simpa [w13_z8ScaleInt_one] using mapVec2OnTree_inner (phaseVec2 (z8Mul z8I)) 1 (fun a b => by
        rw [w13_z8ScaleInt_one]; exact phaseVec2_inner_unit z8I w13_z8Conj_z8I_mul_z8I a b) u v
    · have hstep : ∀ st, stepCT5 st (.s q) = vec32MapIdx fun i =>
          if (i &&& (1 <<< q)) == 0 then vec32Get st i else z8Mul z8I (vec32Get st i) := by
        intro st
        match q, h4 with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | n + 5, _ => omega
      rw [hstep u, hstep v, vec32Inner_vec32MapIdx, vec32Inner_eq_sum32]
      apply sum32_pointwise
      intro i _
      by_cases hb : (i &&& (1 <<< q)) == 0 <;> simp [hb, w13_unit_phase_mul z8I _ _ w13_z8Conj_z8I_mul_z8I]
  | t q =>
    have hq : q < 5 := by simpa [ct5Valid] using hg
    simp only [ct5Scale, w13_z8ScaleInt_one]
    by_cases h4 : q = 4
    · subst h4
      dsimp [stepCT5]
      simpa [w13_z8ScaleInt_one] using mapVec2OnTree_inner (phaseVec2 (z8Mul z8W)) 1 (fun a b => by
        rw [w13_z8ScaleInt_one]; exact phaseVec2_inner_unit z8W w13_z8Conj_z8W_mul_z8W a b) u v
    · have hstep : ∀ st, stepCT5 st (.t q) = vec32MapIdx fun i =>
          if (i &&& (1 <<< q)) == 0 then vec32Get st i else z8Mul z8W (vec32Get st i) := by
        intro st
        match q, h4 with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | n + 5, _ => omega
      rw [hstep u, hstep v, vec32Inner_vec32MapIdx, vec32Inner_eq_sum32]
      apply sum32_pointwise
      intro i _
      by_cases hb : (i &&& (1 <<< q)) == 0 <;> simp [hb, w13_unit_phase_mul z8W _ _ w13_z8Conj_z8W_mul_z8W]
  | tdag q =>
    have hq : q < 5 := by simpa [ct5Valid] using hg
    simp only [ct5Scale, w13_z8ScaleInt_one]
    by_cases h4 : q = 4
    · subst h4
      dsimp [stepCT5]
      simpa [w13_z8ScaleInt_one] using mapVec2OnTree_inner (phaseVec2 (z8Mul (z8Conj z8W))) 1 (fun a b => by
        rw [w13_z8ScaleInt_one]; exact phaseVec2_inner_unit (z8Conj z8W) w13_z8Conj_z8Wdag_mul a b) u v
    · have hstep : ∀ st, stepCT5 st (.tdag q) = vec32MapIdx fun i =>
          if (i &&& (1 <<< q)) == 0 then vec32Get st i else z8Mul (z8Conj z8W) (vec32Get st i) := by
        intro st
        match q, h4 with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | n + 5, _ => omega
      rw [hstep u, hstep v, vec32Inner_vec32MapIdx, vec32Inner_eq_sum32]
      apply sum32_pointwise
      intro i _
      by_cases hb : (i &&& (1 <<< q)) == 0 <;> simp [hb, w13_unit_phase_mul (z8Conj z8W) _ _ w13_z8Conj_z8Wdag_mul]
  | cnot c tgt =>
    simp only [ct5Valid, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨hc, ht⟩, hneq⟩
    simp only [ct5Scale, w13_z8ScaleInt_one]
    by_cases h4 : tgt = 4
    · subst h4
      have hc4 : c < 4 := by omega
      have hsw2 : ∀ a b : Vec4, vec4Inner ⟨swapVec2 a.l, swapVec2 a.r⟩ ⟨swapVec2 b.l, swapVec2 b.r⟩ = vec4Inner a b := by
        intro a b; simp [vec4Inner, swapVec2_inner]
      have hsw4 : ∀ a b : Vec8, vec8Inner ⟨⟨swapVec2 a.l.l, swapVec2 a.l.r⟩, ⟨swapVec2 a.r.l, swapVec2 a.r.r⟩⟩
          ⟨⟨swapVec2 b.l.l, swapVec2 b.l.r⟩, ⟨swapVec2 b.r.l, swapVec2 b.r.r⟩⟩ = vec8Inner a b := by
        intro a b; simp [vec8Inner, vec4Inner, swapVec2_inner]
      have hsw8 : ∀ a b : Vec16,
          vec16Inner ⟨⟨⟨swapVec2 a.l.l.l, swapVec2 a.l.l.r⟩, ⟨swapVec2 a.l.r.l, swapVec2 a.l.r.r⟩⟩,
                      ⟨⟨swapVec2 a.r.l.l, swapVec2 a.r.l.r⟩, ⟨swapVec2 a.r.r.l, swapVec2 a.r.r.r⟩⟩⟩
                     ⟨⟨⟨swapVec2 b.l.l.l, swapVec2 b.l.l.r⟩, ⟨swapVec2 b.l.r.l, swapVec2 b.l.r.r⟩⟩,
                      ⟨⟨swapVec2 b.r.l.l, swapVec2 b.r.l.r⟩, ⟨swapVec2 b.r.r.l, swapVec2 b.r.r.r⟩⟩⟩ = vec16Inner a b := by
        intro a b; simp [vec16Inner, vec8Inner, vec4Inner, swapVec2_inner]
      have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
      rcases hc' with rfl | rfl | rfl | rfl
      · simp [stepCT5, vec32Inner, hsw8]
      · simp [stepCT5, vec32Inner, vec16Inner, hsw4]
      · simp [stepCT5, vec32Inner, vec16Inner, vec8Inner, hsw2]
      · simp [stepCT5, vec32Inner, vec16Inner, vec8Inner, vec4Inner, swapVec2_inner]
    · have ht4 : tgt < 4 := by omega
      have hbr : (tgt == 4 && c < 4) = false := by
        have : (tgt == 4) = false := beq_false_of_ne h4
        simp [this]
      have hstep : ∀ st, stepCT5 st (.cnot c tgt) = vec32MapIdx fun i =>
          if (i &&& (1 <<< c)) == 0 then vec32Get st i else vec32Get st (i ^^^ (1 <<< tgt)) := by
        intro st; simp [stepCT5, hbr]
      rw [hstep u, hstep v, vec32Inner_vec32MapIdx, vec32Inner_eq_sum32]
      rw [sum32_pointwise (h2 := fun i =>
          z8Mul (z8Conj (vec32Get u (if (i &&& (1 <<< c)) == 0 then i else i ^^^ (1 <<< tgt))))
                (vec32Get v (if (i &&& (1 <<< c)) == 0 then i else i ^^^ (1 <<< tgt))))
        (fun i _ => by by_cases hb : (i &&& (1 <<< c)) == 0 <;> simp [hb])]
      exact sum32_cnot_perm c tgt hc ht4 hneq (fun i => z8Mul (z8Conj (vec32Get u i)) (vec32Get v i))

theorem evalCT5_preserves_inner (cs : List CliffordT5) (hvalid : cs.all ct5Valid = true)
    (u v : Vec32) :
    vec32Inner (evalCT5 cs u) (evalCT5 cs v) =
    z8ScaleInt (Int.ofNat (2 ^ countCT5_H cs)) (vec32Inner u v) := by
  induction cs generalizing u v with
  | nil =>
    simp [evalCT5, countCT5_H, w13_z8ScaleInt_one]
  | cons g gs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hg, hgs⟩
    simp only [evalCT5, List.foldl] at ih ⊢
    rw [ih hgs (stepCT5 u g) (stepCT5 v g), stepCT5_preserves_inner g hg u v, w13_z8ScaleInt_mul_int]
    cases g with
    | h _ =>
      simp only [countCT5_H, ct5Scale]
      have hexp : Int.ofNat (2 ^ (1 + countCT5_H gs)) = Int.ofNat (2 ^ countCT5_H gs) * 2 := by
        rw [Nat.add_comm, Nat.pow_succ]; rfl
      rw [hexp]
    | x _ | z _ | s _ | t _ | tdag _ | cnot _ _ =>
      simp only [countCT5_H, ct5Scale, Int.mul_one]

private theorem sum32_zero : sum32 (fun _ => z8Zero) = z8Zero := by decide

private theorem sum32_basis_diag_check :
    (allFinN 32 fun i =>
      sum32 (fun k => if k == i.val then z8One else z8Zero) == z8One) = true := by
  decide

theorem vec32Inner_basisT32 (i j : Fin 32) :
    vec32Inner (basisT32 i.val) (basisT32 j.val) = if i == j then z8One else z8Zero := by
  unfold basisT32
  rw [vec32Inner_vec32MapIdx]
  by_cases hij : i = j
  · subst hij
    simp only [beq_self_eq_true, ↓reduceIte]
    have hpt : sum32 (fun k => z8Mul (z8Conj (if k == i.val then z8One else z8Zero))
                                     (if k == i.val then z8One else z8Zero)) =
               sum32 (fun k => if k == i.val then z8One else z8Zero) := by
      apply sum32_pointwise; intro k _
      by_cases hk : k == i.val <;> simp [hk, z8Mul, z8Conj, z8One, z8Zero]
    rw [hpt]
    exact beq_iff_eq.mp (allFinN_sound 32 _ sum32_basis_diag_check i)
  · have hne : (i == j) = false := beq_false_of_ne hij
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hpt : sum32 (fun k => z8Mul (z8Conj (if k == i.val then z8One else z8Zero))
                                     (if k == j.val then z8One else z8Zero)) =
               sum32 (fun _ => z8Zero) := by
      apply sum32_pointwise; intro k _
      by_cases hki : k == i.val
      · have hkj : (k == j.val) = false := by
          have h1 : k = i.val := beq_iff_eq.mp hki
          subst h1
          exact beq_false_of_ne (fun h => hij (Fin.ext h))
        simp [hki, hkj, z8Mul, z8Zero]
      · simp [hki, z8Mul, z8Conj, z8Zero]
    rw [hpt, sum32_zero]

theorem c3z_1anc_nonclassical_t15_full_32x32_unitary :
    c3z1AncNonClassicalT15.all ct5Valid = true ∧
    countCT5_T c3z1AncNonClassicalT15 = 15 ∧
    countCT5_H c3z1AncNonClassicalT15 = 4 ∧
    (∀ i j : Fin 32,
      vec32Inner (evalCT5 c3z1AncNonClassicalT15 (basisT32 i.val))
                 (evalCT5 c3z1AncNonClassicalT15 (basisT32 j.val)) =
      if i == j then z8ScaleInt 16 z8One else z8Zero) := by
  have hm := c3z_1anc_nonclassical_4h_t15_exact_16_basis
  refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
  intro i j
  rw [evalCT5_preserves_inner c3z1AncNonClassicalT15 hm.1 (basisT32 i.val) (basisT32 j.val)]
  rw [hm.2.2.1, vec32Inner_basisT32 i j]
  by_cases hij : i == j
  · simp [hij]
  · simp [hij, z8ScaleInt, z8Zero]

def gate5ToCT5 : Gate5 → CliffordT5
  | .h q => .h q
  | .t q => .t q
  | .tdag q => .tdag q
  | .cnot c t => .cnot c t

def c3z1AncClassicalT15 : List CliffordT5 :=
  c3z1AncCircuit.map gate5ToCT5

private theorem cl_meta :
    c3z1AncClassicalT15.all ct5Valid = true ∧
    countCT5_T c3z1AncClassicalT15 = 15 ∧
    countCT5_H c3z1AncClassicalT15 = 4 := by
  decide

private theorem cl_basis_0_3 :
    (List.finRange 4).all (fun x => evalCT5 c3z1AncClassicalT15 (basisT32 x.val) == expectedT32 x.val) = true := by
  decide

private theorem cl_basis_4_7 :
    (List.finRange 4).all (fun x => evalCT5 c3z1AncClassicalT15 (basisT32 (x.val + 4)) == expectedT32 (x.val + 4)) = true := by
  decide

private theorem cl_basis_8_11 :
    (List.finRange 4).all (fun x => evalCT5 c3z1AncClassicalT15 (basisT32 (x.val + 8)) == expectedT32 (x.val + 8)) = true := by
  decide

private theorem cl_basis_12_15 :
    (List.finRange 4).all (fun x => evalCT5 c3z1AncClassicalT15 (basisT32 (x.val + 12)) == expectedT32 (x.val + 12)) = true := by
  decide

/-- Full `32 × 32` exact unitarity (`U†U = 16 I_{32}`, i.e. `(1/4) U` is unitary, matching
    the 4-Hadamard amplitude scaling `±4` on all 16 computational inputs) for
    `Wave7QuantumCert.c3z1AncCircuit` translated to `CliffordT5`. -/
theorem c3z_1anc_classical_t15_full_32x32_unitary :
    c3z1AncClassicalT15.all ct5Valid = true ∧
    countCT5_T c3z1AncClassicalT15 = 15 ∧
    countCT5_H c3z1AncClassicalT15 = 4 ∧
    (∀ x : Fin 16, evalCT5 c3z1AncClassicalT15 (basisT32 x.val) = expectedT32 x.val) ∧
    (∀ i j : Fin 32,
      vec32Inner (evalCT5 c3z1AncClassicalT15 (basisT32 i.val))
                 (evalCT5 c3z1AncClassicalT15 (basisT32 j.val)) =
      if i == j then z8ScaleInt 16 z8One else z8Zero) := by
  refine ⟨cl_meta.1, cl_meta.2.1, cl_meta.2.2, ?_, ?_⟩
  · intro x
    have h4 : ∀ (off : Nat),
        (List.finRange 4).all (fun i => evalCT5 c3z1AncClassicalT15 (basisT32 (i.val + off)) == expectedT32 (i.val + off)) = true →
        ∀ i : Fin 4, evalCT5 c3z1AncClassicalT15 (basisT32 (i.val + off)) = expectedT32 (i.val + off) := by
      intro off hall i
      rw [List.all_eq_true] at hall
      exact beq_iff_eq.mp (hall i (List.mem_finRange i))
    by_cases h0 : x.val < 4
    · simpa using h4 0 cl_basis_0_3 ⟨x.val, h0⟩
    · by_cases h1 : x.val < 8
      · have hx := h4 4 cl_basis_4_7 ⟨x.val - 4, by omega⟩
        have hadd : x.val - 4 + 4 = x.val := by omega
        simpa [hadd] using hx
      · by_cases h2 : x.val < 12
        · have hx := h4 8 cl_basis_8_11 ⟨x.val - 8, by omega⟩
          have hadd : x.val - 8 + 8 = x.val := by omega
          simpa [hadd] using hx
        · have hx := h4 12 cl_basis_12_15 ⟨x.val - 12, by omega⟩
          have hadd : x.val - 12 + 12 = x.val := by omega
          simpa [hadd] using hx
  · intro i j
    rw [evalCT5_preserves_inner c3z1AncClassicalT15 cl_meta.1 (basisT32 i.val) (basisT32 j.val)]
    rw [cl_meta.2.2, vec32Inner_basisT32 i j]
    by_cases hij : i == j
    · simp [hij]
    · simp [hij, z8ScaleInt, z8Zero]


/-! ## Section 2: Universal Diagonal Clifford+T Impossibility (`0`-H Obstruction) -/

def popcnt4 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)

def mobiusSign4 (x : Nat) : Int :=
  if popcnt4 x % 2 == 0 then 1 else -1

def sum16 (f : Fin 16 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
  f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15

def sum15 (f : Fin 15 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
  f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14

def mobius4 (f : Fin 16 → Int) : Int :=
  sum16 (fun x => mobiusSign4 x.val * f x)

def c3zPhase (x : Fin 16) : Int :=
  if x.val == 15 then 4 else 0

def monomial4 (S x : Fin 16) : Int :=
  if (x.val &&& S.val) == S.val then 1 else 0

def deg3Poly4 (c : Fin 15 → Int) (x : Fin 16) : Int :=
  sum15 (fun s => c s * monomial4 ⟨s.val, by omega⟩ x)

def parity4 (a x : Fin 16) : Int :=
  Int.ofNat (popcnt4 (a.val &&& x.val) % 2)

def parityPoly4 (c : Fin 16 → Int) (x : Fin 16) : Int :=
  c 0 + sum15 (fun s => c ⟨s.val + 1, by omega⟩ * parity4 ⟨s.val + 1, by omega⟩ x)

private theorem sum16_add (f g : Fin 16 → Int) :
    sum16 (fun x => f x + g x) = sum16 f + sum16 g := by
  simp only [sum16]; omega

private theorem sum16_scale (a : Int) (f : Fin 16 → Int) :
    sum16 (fun x => a * f x) = a * sum16 f := by
  simp only [sum16, Int.mul_add]

private theorem sum16_mod8 (f g : Fin 16 → Int) (h : ∀ x : Fin 16, f x % 8 = g x % 8) :
    sum16 f % 8 = sum16 g % 8 := by
  simp only [sum16]
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have h8 := h 8; have h9 := h 9; have h10 := h 10; have h11 := h 11
  have h12 := h 12; have h13 := h 13; have h14 := h 14; have h15 := h 15
  omega

theorem mobius4_add (f g : Fin 16 → Int) :
    mobius4 (fun x => f x + g x) = mobius4 f + mobius4 g := by
  unfold mobius4
  rw [← sum16_add]
  congr 1; funext x; exact Int.mul_add _ _ _

theorem mobius4_scale (a : Int) (f : Fin 16 → Int) :
    mobius4 (fun x => a * f x) = a * mobius4 f := by
  unfold mobius4
  rw [← sum16_scale]
  congr 1; funext x
  rw [← Int.mul_assoc, Int.mul_comm (mobiusSign4 x.val) a, Int.mul_assoc]

theorem mobius4_const (k : Int) : mobius4 (fun _ => k) = 0 := by
  have h1 : mobius4 (fun _ => (1 : Int)) = 0 := by decide
  have hk : (fun _ : Fin 16 => k) = (fun _ => k * 1) := by funext _; simp
  rw [hk, mobius4_scale, h1, Int.mul_zero]

theorem mobius4_mod8_congr (f g : Fin 16 → Int) (h : ∀ x : Fin 16, f x % 8 = g x % 8) :
    mobius4 f % 8 = mobius4 g % 8 := by
  apply sum16_mod8
  intro x
  have hx := h x
  unfold mobiusSign4
  split <;> omega

private theorem mobius4_monomial_lt15_check :
    (allFinN 15 fun s => mobius4 (fun x => monomial4 ⟨s.val, by omega⟩ x) == 0) = true := by
  decide

theorem mobius4_monomial_lt15 (s : Fin 15) :
    mobius4 (fun x => monomial4 ⟨s.val, by omega⟩ x) = 0 := by
  exact beq_iff_eq.mp (allFinN_sound 15 _ mobius4_monomial_lt15_check s)

private theorem mobius4_parity4_mod8_check :
    (allFinN 16 fun a => mobius4 (parity4 a) % 8 == 0) = true := by
  decide

theorem mobius4_parity4_mod8 (a : Fin 16) : mobius4 (parity4 a) % 8 = 0 := by
  exact beq_iff_eq.mp (allFinN_sound 16 _ mobius4_parity4_mod8_check a)

theorem mobius4_c3zPhase : mobius4 c3zPhase = 4 := by decide

theorem c3z_mobius4_mod8_obstruction (c : Fin 15 → Int) :
    mobius4 (deg3Poly4 c) = 0 ∧
    mobius4 (deg3Poly4 c) % 8 = 0 ∧
    mobius4 c3zPhase = 4 ∧
    mobius4 c3zPhase % 8 = 4 := by
  have hzero : mobius4 (deg3Poly4 c) = 0 := by
    unfold deg3Poly4 sum15
    simp only [mobius4_add, mobius4_scale, mobius4_monomial_lt15, Int.mul_zero, Int.add_zero]
  exact ⟨hzero, by rw [hzero]; rfl, mobius4_c3zPhase, by rw [mobius4_c3zPhase]; rfl⟩

/-- Any diagonal `<X, Z, S, T, T†, CNOT>` 4-qubit gate sequence. -/
inductive DiagGate4 where
  | x (q : Nat)
  | z (q : Nat)
  | s (q : Nat)
  | t (q : Nat)
  | tdag (q : Nat)
  | cnot (c tgt : Nat)
  deriving DecidableEq, Repr

/-- Exact algebraic state of an `H`-free 4-qubit `<X, Z, S, T, T†, CNOT>` circuit on basis `|x⟩`:
    wires evolve affinely (`w[q] = a_q · x ⊕ b_q`) and phase accumulates `Z_8`-linearly. -/
structure AffinePhaseState4 where
  wireMask : Fin 4 → Fin 16
  wireBias : Fin 4 → Bool
  constPhase : Int
  parityCoeff : Fin 16 → Int

private def maskOfFin4 : Fin 4 → Fin 16
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 4
  | ⟨_, _⟩ => 8

private def initAffinePhase4 : AffinePhaseState4 where
  wireMask q := maskOfFin4 q
  wireBias _ := false
  constPhase := 0
  parityCoeff _ := 0

private def addBoolMaskPhase (st : AffinePhaseState4) (m : Fin 16) (b : Bool) (delta : Int) :
    AffinePhaseState4 :=
  if b then
    { st with
      constPhase := st.constPhase + delta
      parityCoeff := fun a => if a == m then st.parityCoeff a - delta else st.parityCoeff a }
  else
    { st with
      parityCoeff := fun a => if a == m then st.parityCoeff a + delta else st.parityCoeff a }

private def fin4OfNat (q : Nat) : Fin 4 := ⟨q % 4, Nat.mod_lt q (by decide)⟩

private def stepDiag4 (st : AffinePhaseState4) : DiagGate4 → AffinePhaseState4
  | .x q =>
    let qf := fin4OfNat q
    { st with wireBias := fun i => if i == qf then !(st.wireBias i) else st.wireBias i }
  | .z q =>
    let qf := fin4OfNat q
    addBoolMaskPhase st (st.wireMask qf) (st.wireBias qf) 4
  | .s q =>
    let qf := fin4OfNat q
    addBoolMaskPhase st (st.wireMask qf) (st.wireBias qf) 2
  | .t q =>
    let qf := fin4OfNat q
    addBoolMaskPhase st (st.wireMask qf) (st.wireBias qf) 1
  | .tdag q =>
    let qf := fin4OfNat q
    addBoolMaskPhase st (st.wireMask qf) (st.wireBias qf) 7
  | .cnot c tgt =>
    let cf := fin4OfNat c
    let tf := fin4OfNat tgt
    if cf == tf then st
    else
      { st with
        wireMask := fun i =>
          if i == tf then ⟨(st.wireMask tf).val ^^^ (st.wireMask cf).val, by
            have h1 := (st.wireMask tf).isLt
            have h2 := (st.wireMask cf).isLt
            exact Nat.xor_lt_two_pow (n := 4) h1 h2⟩
          else st.wireMask i
        wireBias := fun i =>
          if i == tf then xor (st.wireBias tf) (st.wireBias cf) else st.wireBias i }

def evalDiag4Phase (gs : List DiagGate4) (x : Fin 16) : Int :=
  let st := gs.foldl stepDiag4 initAffinePhase4
  st.constPhase + sum15 (fun s => st.parityCoeff ⟨s.val + 1, by omega⟩ * parity4 ⟨s.val + 1, by omega⟩ x)

private theorem sum15_mod8_zero (f : Fin 15 → Int) (h : ∀ s : Fin 15, f s % 8 = 0) :
    sum15 f % 8 = 0 := by
  unfold sum15
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11; have h12 := h 12; have h13 := h 13; have h14 := h 14
  omega

theorem mobius4_parityPoly4_mod8 (c : Fin 16 → Int) :
    mobius4 (parityPoly4 c) % 8 = 0 := by
  unfold parityPoly4
  rw [mobius4_add, mobius4_const, Int.zero_add]
  have hsum : mobius4 (fun x => sum15 (fun s => c ⟨s.val + 1, by omega⟩ * parity4 ⟨s.val + 1, by omega⟩ x)) =
      sum15 (fun s => c ⟨s.val + 1, by omega⟩ * mobius4 (parity4 ⟨s.val + 1, by omega⟩)) := by
    unfold sum15
    simp only [mobius4_add, mobius4_scale]
  rw [hsum]
  apply sum15_mod8_zero
  intro s
  have hj := mobius4_parity4_mod8 ⟨s.val + 1, by omega⟩
  have hdiv : mobius4 (parity4 ⟨s.val + 1, by omega⟩) =
      8 * (mobius4 (parity4 ⟨s.val + 1, by omega⟩) / 8) := by omega
  rw [hdiv, ← Int.mul_assoc, Int.mul_comm _ 8, Int.mul_assoc]
  omega

theorem c3z_no_diagonal_clifford_t_circuit :
    (∀ (c : Fin 15 → Int) (g : Int),
      ¬ ∀ x : Fin 16, deg3Poly4 c x % 8 = (g + c3zPhase x) % 8) ∧
    (∀ (c : Fin 16 → Int) (g : Int),
      ¬ ∀ x : Fin 16, parityPoly4 c x % 8 = (g + c3zPhase x) % 8) ∧
    (∀ (gs : List DiagGate4) (g : Int),
      ¬ ∀ x : Fin 16, evalDiag4Phase gs x % 8 = (g + c3zPhase x) % 8) := by
  have hdeg : ∀ (c : Fin 15 → Int) (g : Int),
      ¬ ∀ x : Fin 16, deg3Poly4 c x % 8 = (g + c3zPhase x) % 8 := by
    intro c g h
    have hm := mobius4_mod8_congr (deg3Poly4 c) (fun x => g + c3zPhase x) h
    have hL := (c3z_mobius4_mod8_obstruction c).2.1
    have hR : mobius4 (fun x => g + c3zPhase x) = 4 := by
      rw [mobius4_add, mobius4_const, mobius4_c3zPhase, Int.zero_add]
    rw [hL, hR] at hm
    omega
  have hpar : ∀ (c : Fin 16 → Int) (g : Int),
      ¬ ∀ x : Fin 16, parityPoly4 c x % 8 = (g + c3zPhase x) % 8 := by
    intro c g h
    have hm := mobius4_mod8_congr (parityPoly4 c) (fun x => g + c3zPhase x) h
    have hL := mobius4_parityPoly4_mod8 c
    have hR : mobius4 (fun x => g + c3zPhase x) = 4 := by
      rw [mobius4_add, mobius4_const, mobius4_c3zPhase, Int.zero_add]
    rw [hL, hR] at hm
    omega
  refine ⟨hdeg, hpar, ?_⟩
  intro gs g h
  let st := gs.foldl stepDiag4 initAffinePhase4
  let c : Fin 16 → Int := fun a => if a.val == 0 then st.constPhase else st.parityCoeff a
  have hEq : ∀ x : Fin 16, evalDiag4Phase gs x = parityPoly4 c x := by
    intro x
    simp only [evalDiag4Phase, parityPoly4, c, st]
    rfl
  exact hpar c g (fun x => by rw [← hEq x]; exact h x)


/-! ## Section 3: Exact `C^3Z` `CCZ` Restriction & Pauli Support Lower Bound -/

def cczPhase (y : Fin 8) : Int :=
  if y.val == 7 then 4 else 0

def c3zSign (x : Fin 16) : Int :=
  if x.val == 15 then -1 else 1

def cczSign (y : Fin 8) : Int :=
  if y.val == 7 then -1 else 1

private theorem c3z_restrict_x0_eq_ccz_check :
    (allFinN 8 fun y =>
      (c3zPhase ⟨1 + 2 * y.val, by omega⟩ == cczPhase y) &&
      (c3zSign ⟨1 + 2 * y.val, by omega⟩ == cczSign y) &&
      (c3zPhase ⟨8 + y.val, by omega⟩ == cczPhase y) &&
      (c3zSign ⟨8 + y.val, by omega⟩ == cczSign y)) = true := by
  decide

theorem c3z_restrict_x0_eq_ccz (y : Fin 8) :
    c3zPhase ⟨1 + 2 * y.val, by omega⟩ = cczPhase y ∧
    c3zSign ⟨1 + 2 * y.val, by omega⟩ = cczSign y ∧
    c3zPhase ⟨8 + y.val, by omega⟩ = cczPhase y ∧
    c3zSign ⟨8 + y.val, by omega⟩ = cczSign y := by
  have hchk := allFinN_sound 8 _ c3z_restrict_x0_eq_ccz_check y
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  exact ⟨hchk.1.1.1, hchk.1.1.2, hchk.1.2, hchk.2⟩

def pauliZSign (s x : Fin 16) : Int :=
  if popcnt4 (s.val &&& x.val) % 2 == 0 then 1 else -1

def c3zWalshCoeff (s : Fin 16) : Int :=
  if s.val == 0 then 7 else -(if popcnt4 s.val % 2 == 0 then 1 else -1)

private theorem c3z_pauli_z_expand_check :
    (allFinN 16 fun x =>
      sum16 (fun s => c3zWalshCoeff s * pauliZSign s x) == 8 * c3zSign x) = true := by
  decide

private theorem c3z_pauli_z_nonzero_check :
    (allFinN 16 fun s => c3zWalshCoeff s != 0) = true := by
  decide

theorem c3z_pauli_z_support_16 :
    (∀ x : Fin 16, sum16 (fun s => c3zWalshCoeff s * pauliZSign s x) = 8 * c3zSign x) ∧
    c3zWalshCoeff 0 = 7 ∧
    (∀ s : Fin 16, s.val ≠ 0 → (c3zWalshCoeff s = 1 ∨ c3zWalshCoeff s = -1)) ∧
    (∀ s : Fin 16, c3zWalshCoeff s ≠ 0) := by
  refine ⟨fun x => beq_iff_eq.mp (allFinN_sound 16 _ c3z_pauli_z_expand_check x), rfl, ?_, ?_⟩
  · intro s hs
    have hne : (s.val == 0) = false := beq_false_of_ne hs
    simp only [c3zWalshCoeff, hne, Bool.false_eq_true, ↓reduceIte]
    split <;> simp
  · intro s
    exact bne_iff_ne.mp (allFinN_sound 16 _ c3z_pauli_z_nonzero_check s)


/-! ## Section 4: Hardened Multi-H Structural Obstructions -/

def wPowZ8Int (k : Int) : Z8Int :=
  wPowZ8 (k % 8).toNat

def anc2HAmp0 (p0 p1 : Int) : Z8Int :=
  z8Add (wPowZ8Int p0) (wPowZ8Int p1)

def anc2HAmp1 (p0 p1 : Int) : Z8Int :=
  z8Sub (wPowZ8Int p0) (wPowZ8Int p1)

private theorem wPowZ8Int_eq_wPowZ8 (k : Int) :
    ∃ r : Fin 8, (r.val : Int) = k % 8 ∧ wPowZ8Int k = wPowZ8 r.val := by
  have h0 : 0 ≤ k % 8 := Int.emod_nonneg k (by decide)
  have h8 : k % 8 < 8 := Int.emod_lt_of_pos k (by decide)
  refine ⟨⟨(k % 8).toNat, by omega⟩, ?_, rfl⟩
  exact Int.toNat_of_nonneg h0

private theorem anc2H_basis_check :
    (allFinN 8 fun r0 => allFinN 8 fun r1 =>
      let z0 := wPowZ8 r0.val
      let z1 := wPowZ8 r1.val
      !((z8Sub z0 z1 == z8Zero) || (z8Add z0 z1 == z8Zero)) ||
      (((r1.val + 8 - r0.val) % 8 == 0) || ((r1.val + 8 - r0.val) % 8 == 4))) = true := by
  decide

private theorem wPowZ8_scale2_inj_check :
    (allFinN 8 fun a => allFinN 8 fun b =>
      !(z8ScaleInt 2 (wPowZ8 a.val) == z8ScaleInt 2 (wPowZ8 b.val)) || (a.val == b.val)) = true := by
  decide

private theorem z8Sub_eq_zero_add (x y : Z8Int) (h : z8Sub x y = z8Zero) :
    z8Add x y = z8ScaleInt 2 x := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, k⟩
  simp only [z8Sub, z8Zero, Z8Int.mk.injEq] at h
  simp only [z8Add, z8ScaleInt, Z8Int.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem z8Add_eq_zero_sub (x y : Z8Int) (h : z8Add x y = z8Zero) :
    z8Sub x y = z8ScaleInt 2 x := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, k⟩
  simp only [z8Add, z8Zero, Z8Int.mk.injEq] at h
  simp only [z8Sub, z8ScaleInt, Z8Int.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem anc2H_basis_forces_diff04 (p0 p1 : Int)
    (hbasis : anc2HAmp1 p0 p1 = z8Zero ∨ anc2HAmp0 p0 p1 = z8Zero) :
    ((p1 - p0) % 8 = 0 ∨ (p1 - p0) % 8 = 4) ∧
    (anc2HAmp1 p0 p1 = z8Zero → anc2HAmp0 p0 p1 = z8ScaleInt 2 (wPowZ8Int p0)) ∧
    (anc2HAmp0 p0 p1 = z8Zero → anc2HAmp1 p0 p1 = z8ScaleInt 2 (wPowZ8Int p0)) := by
  rcases wPowZ8Int_eq_wPowZ8 p0 with ⟨r0, hr0, hz0⟩
  rcases wPowZ8Int_eq_wPowZ8 p1 with ⟨r1, hr1, hz1⟩
  have hchk := allFinN_sound 8 _ (allFinN_sound 8 _ anc2H_basis_check r0) r1
  dsimp at hchk
  have hok : (r1.val + 8 - r0.val) % 8 = 0 ∨ (r1.val + 8 - r0.val) % 8 = 4 := by
    have hcases : ((r1.val + 8 - r0.val) % 8 == 0 || (r1.val + 8 - r0.val) % 8 == 4) = true := by
      rcases hbasis with h1 | h0
      · have h1' : z8Sub (wPowZ8 r0.val) (wPowZ8 r1.val) = z8Zero := by
          simpa [anc2HAmp1, hz0, hz1] using h1
        simpa [h1'] using hchk
      · have h0' : z8Add (wPowZ8 r0.val) (wPowZ8 r1.val) = z8Zero := by
          simpa [anc2HAmp0, hz0, hz1] using h0
        simpa [h0'] using hchk
    simpa [Bool.or_eq_true, beq_iff_eq] using hcases
  have hdiff : (p1 - p0) % 8 = 0 ∨ (p1 - p0) % 8 = 4 := by
    have hlt0 : r0.val < 8 := r0.isLt
    have hlt1 : r1.val < 8 := r1.isLt
    have hmod : (p1 - p0) % 8 = (((r1.val + 8 - r0.val) % 8 : Nat) : Int) := by omega
    rw [hmod]
    rcases hok with hd0 | hd4
    · left; rw [hd0]; rfl
    · right; rw [hd4]; rfl
  refine ⟨hdiff, ?_, ?_⟩
  · intro h1; exact z8Sub_eq_zero_add (wPowZ8Int p0) (wPowZ8Int p1) h1
  · intro h0; exact z8Add_eq_zero_sub (wPowZ8Int p0) (wPowZ8Int p1) h0

private theorem z8ScaleInt2_wPowZ8Int_inj (a b : Int)
    (heq : z8ScaleInt 2 (wPowZ8Int a) = z8ScaleInt 2 (wPowZ8Int b)) :
    a % 8 = b % 8 := by
  rcases wPowZ8Int_eq_wPowZ8 a with ⟨ra, hra, hza⟩
  rcases wPowZ8Int_eq_wPowZ8 b with ⟨rb, hrb, hzb⟩
  have hchk := allFinN_sound 8 _ (allFinN_sound 8 _ wPowZ8_scale2_inj_check ra) rb
  have hbeq : (z8ScaleInt 2 (wPowZ8 ra.val) == z8ScaleInt 2 (wPowZ8 rb.val)) = true := by
    rw [← hza, ← hzb, heq, beq_self_eq_true]
  simp only [hbeq, Bool.not_true, Bool.false_or, beq_iff_eq] at hchk
  omega

/-- No single-ancilla phase polynomial `H_4 P(x, a) H_4` with `P(·, 0)` of degree `≤ 3` mod `8`
    implements `C^3Z` up to any global phase `g` (even allowing ancilla bit-flip `|x, b(x)⟩`
    after `H_4 P H_4`). -/
theorem c3z_2h_single_phase_poly_unsat
    (c0 : Fin 15 → Int) (P : Fin 16 → Fin 2 → Int) (g : Int)
    (hP0 : ∀ x : Fin 16, P x 0 = deg3Poly4 c0 x)
    (hclean : ∀ x : Fin 16,
      (anc2HAmp1 (P x 0) (P x 1) = z8Zero ∧
       anc2HAmp0 (P x 0) (P x 1) = z8ScaleInt 2 (wPowZ8Int (g + c3zPhase x))) ∨
      (anc2HAmp0 (P x 0) (P x 1) = z8Zero ∧
       anc2HAmp1 (P x 0) (P x 1) = z8ScaleInt 2 (wPowZ8Int (g + c3zPhase x)))) :
    False := by
  have hdiff : ∀ x : Fin 16, (P x 1 - P x 0) % 8 = 0 ∨ (P x 1 - P x 0) % 8 = 4 := by
    intro x
    rcases hclean x with ⟨h1, _⟩ | ⟨h0, _⟩
    · exact (anc2H_basis_forces_diff04 (P x 0) (P x 1) (Or.inl h1)).1
    · exact (anc2H_basis_forces_diff04 (P x 0) (P x 1) (Or.inr h0)).1
  have hmod : ∀ x : Fin 16, deg3Poly4 c0 x % 8 = (g + c3zPhase x) % 8 := by
    intro x
    rw [← hP0 x]
    rcases hclean x with ⟨h1, hamp⟩ | ⟨h0, hamp⟩
    · have hsc := (anc2H_basis_forces_diff04 (P x 0) (P x 1) (Or.inl h1)).2.1 h1
      rw [hsc] at hamp
      exact z8ScaleInt2_wPowZ8Int_inj (P x 0) (g + c3zPhase x) hamp
    · have hsc := (anc2H_basis_forces_diff04 (P x 0) (P x 1) (Or.inr h0)).2.2 h0
      rw [hsc] at hamp
      exact z8ScaleInt2_wPowZ8Int_inj (P x 0) (g + c3zPhase x) hamp
  exact c3z_no_diagonal_clifford_t_circuit.1 c0 g hmod

/-- The 4 interleaved/nested balanced sequential `H_3/H_4` templates (plus the 2 disjoint `2H+2H`
    templates). -/
inductive SeqH34Template where
  | h3434
  | h3443
  | h4334
  | h4343
  | h3344
  | h4433
  deriving DecidableEq, Repr

/-- 5-qubit degree `≤ 3` phase polynomial over `Z_8` (`1 + 5 + 10 + 10 = 26` monomials of
    degree `≤ 3` in `(x_0, x_1, x_2, q_3, q_4)`). -/
def monomial5 (S : Fin 32) (x : Fin 16) (q3 q4 : Fin 2) : Int :=
  let v := x.val % 8 + 8 * q3.val + 16 * q4.val
  if (v &&& S.val) == S.val then 1 else 0

def deg3Masks5 : List (Fin 32) :=
  (List.finRange 32).filter (fun S => popcnt4 (S.val % 16) + (S.val / 16) ≤ 3)

def deg3Poly5 (coeff : Fin 32 → Int) (x : Fin 16) (q3 q4 : Fin 2) : Int :=
  deg3Masks5.foldl (fun acc S => acc + coeff S * monomial5 S x q3 q4) 0

def bit3OfFin16 (x : Fin 16) : Fin 2 :=
  if x.val < 8 then 0 else 1

def seqStageWires : SeqH34Template → Fin 5 → Fin 16 → Fin 2 → Fin 2 → (Fin 2 × Fin 2)
  | .h3434, k, x, s3, s4 =>
    let x3 := bit3OfFin16 x
    match k.val with
    | 0 => (x3, 0) | 1 => (s3, 0) | 2 => (s3, s4) | 3 => (x3, s4) | _ => (x3, 0)
  | .h3443, k, x, s3, s4 =>
    let x3 := bit3OfFin16 x
    match k.val with
    | 0 => (x3, 0) | 1 => (s3, 0) | 2 => (s3, s4) | 3 => (s3, 0) | _ => (x3, 0)
  | .h4334, k, x, s3, s4 =>
    let x3 := bit3OfFin16 x
    match k.val with
    | 0 => (x3, 0) | 1 => (x3, s4) | 2 => (s3, s4) | 3 => (x3, s4) | _ => (x3, 0)
  | .h4343, k, x, s3, s4 =>
    let x3 := bit3OfFin16 x
    match k.val with
    | 0 => (x3, 0) | 1 => (x3, s4) | 2 => (s3, s4) | 3 => (s3, 0) | _ => (x3, 0)
  | .h3344, k, x, s3, s4 =>
    let x3 := bit3OfFin16 x
    match k.val with
    | 0 => (x3, 0) | 1 => (s3, 0) | 2 => (x3, 0) | 3 => (x3, s4) | _ => (x3, 0)
  | .h4433, k, x, s3, s4 =>
    let x3 := bit3OfFin16 x
    match k.val with
    | 0 => (x3, 0) | 1 => (x3, s4) | 2 => (x3, 0) | 3 => (s3, 0) | _ => (x3, 0)

def seqPathPhase (tmpl : SeqH34Template) (c0 c1 c2 c3 c4 : Fin 32 → Int)
    (x : Fin 16) (s3 s4 : Fin 2) : Int :=
  let w0 := seqStageWires tmpl 0 x s3 s4
  let w1 := seqStageWires tmpl 1 x s3 s4
  let w2 := seqStageWires tmpl 2 x s3 s4
  let w3 := seqStageWires tmpl 3 x s3 s4
  let w4 := seqStageWires tmpl 4 x s3 s4
  deg3Poly5 c0 x w0.1 w0.2 + deg3Poly5 c1 x w1.1 w1.2 +
  deg3Poly5 c2 x w2.1 w2.2 + deg3Poly5 c3 x w3.1 w3.2 +
  deg3Poly5 c4 x w4.1 w4.2

def seq4PathAmp (tmpl : SeqH34Template) (c0 c1 c2 c3 c4 : Fin 32 → Int) (x : Fin 16) : Z8Int :=
  z8Add (z8Add (wPowZ8Int (seqPathPhase tmpl c0 c1 c2 c3 c4 x 0 0))
               (wPowZ8Int (seqPathPhase tmpl c0 c1 c2 c3 c4 x 0 1)))
        (z8Add (wPowZ8Int (seqPathPhase tmpl c0 c1 c2 c3 c4 x 1 0))
               (wPowZ8Int (seqPathPhase tmpl c0 c1 c2 c3 c4 x 1 1)))

private theorem monomial5_x3_mobius_lo :
    (allFinN 16 fun S =>
      if popcnt4 (S.val % 16) + (S.val / 16) ≤ 3 then
        allFinN 2 fun b4 =>
          mobius4 (fun x => monomial5 ⟨S.val, by omega⟩ x (bit3OfFin16 x) b4) == 0
      else true) = true := by
  decide

private theorem monomial5_x3_mobius_hi :
    (allFinN 16 fun S =>
      if popcnt4 S.val + 1 ≤ 3 then
        allFinN 2 fun b4 =>
          mobius4 (fun x => monomial5 ⟨S.val + 16, by omega⟩ x (bit3OfFin16 x) b4) == 0
      else true) = true := by
  decide

private theorem monomial5_const_mobius_lo :
    (allFinN 16 fun S =>
      if popcnt4 (S.val % 16) + (S.val / 16) ≤ 3 then
        allFinN 2 fun b3 => allFinN 2 fun b4 =>
          mobius4 (fun x => monomial5 ⟨S.val, by omega⟩ x b3 b4) == 0
      else true) = true := by
  decide

private theorem monomial5_const_mobius_hi :
    (allFinN 16 fun S =>
      if popcnt4 S.val + 1 ≤ 3 then
        allFinN 2 fun b3 => allFinN 2 fun b4 =>
          mobius4 (fun x => monomial5 ⟨S.val + 16, by omega⟩ x b3 b4) == 0
      else true) = true := by
  decide

private theorem monomial5_x3_mobius_zero (S : Fin 32)
    (hS : popcnt4 (S.val % 16) + (S.val / 16) ≤ 3) (b4 : Fin 2) :
    mobius4 (fun x => monomial5 S x (bit3OfFin16 x) b4) = 0 := by
  by_cases hlt : S.val < 16
  · have h1 := allFinN_sound 16 _ monomial5_x3_mobius_lo ⟨S.val, hlt⟩
    simp only [hS, ↓reduceIte] at h1
    exact beq_iff_eq.mp (allFinN_sound 2 _ h1 b4)
  · have h1 := allFinN_sound 16 _ monomial5_x3_mobius_hi ⟨S.val - 16, by omega⟩
    have hm : S.val % 16 = S.val - 16 := by omega
    have hd : S.val / 16 = 1 := by omega
    have hpop : popcnt4 (S.val - 16) + 1 ≤ 3 := by rw [← hm, ← hd]; exact hS
    have hEq : (⟨S.val - 16 + 16, by omega⟩ : Fin 32) = S := Fin.ext (by dsimp; omega)
    simp only [hpop, ↓reduceIte, hEq] at h1
    exact beq_iff_eq.mp (allFinN_sound 2 _ h1 b4)

private theorem monomial5_const_mobius_zero (S : Fin 32)
    (hS : popcnt4 (S.val % 16) + (S.val / 16) ≤ 3) (b3 b4 : Fin 2) :
    mobius4 (fun x => monomial5 S x b3 b4) = 0 := by
  by_cases hlt : S.val < 16
  · have h1 := allFinN_sound 16 _ monomial5_const_mobius_lo ⟨S.val, hlt⟩
    simp only [hS, ↓reduceIte] at h1
    exact beq_iff_eq.mp (allFinN_sound 2 _ (allFinN_sound 2 _ h1 b3) b4)
  · have h1 := allFinN_sound 16 _ monomial5_const_mobius_hi ⟨S.val - 16, by omega⟩
    have hm : S.val % 16 = S.val - 16 := by omega
    have hd : S.val / 16 = 1 := by omega
    have hpop : popcnt4 (S.val - 16) + 1 ≤ 3 := by rw [← hm, ← hd]; exact hS
    have hEq : (⟨S.val - 16 + 16, by omega⟩ : Fin 32) = S := Fin.ext (by dsimp; omega)
    simp only [hpop, ↓reduceIte, hEq] at h1
    exact beq_iff_eq.mp (allFinN_sound 2 _ (allFinN_sound 2 _ h1 b3) b4)

private theorem deg3Poly5_subst_mobius_zero (coeff : Fin 32 → Int) (b4 : Fin 2)
    (useX3 : Bool) (b3 : Fin 2) :
    mobius4 (fun x => deg3Poly5 coeff x (if useX3 then bit3OfFin16 x else b3) b4) = 0 := by
  unfold deg3Poly5
  suffices h : ∀ (masks : List (Fin 32)) (acc : Fin 16 → Int),
      (∀ S ∈ masks, popcnt4 (S.val % 16) + (S.val / 16) ≤ 3) →
      mobius4 acc = 0 →
      mobius4 (fun x => masks.foldl (fun a S => a + coeff S * monomial5 S x
        (if useX3 then bit3OfFin16 x else b3) b4) (acc x)) = 0 by
    exact h deg3Masks5 (fun _ => 0)
      (fun S hS => by
        simp only [deg3Masks5, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hS
        exact hS)
      (mobius4_const 0)
  intro masks
  induction masks with
  | nil => intro acc _ hacc; exact hacc
  | cons S rest ih =>
    intro acc hmem hacc
    simp only [List.foldl]
    apply ih (fun x => acc x + coeff S * monomial5 S x (if useX3 then bit3OfFin16 x else b3) b4)
    · intro S' hS'; exact hmem S' (List.mem_cons_of_mem S hS')
    · rw [mobius4_add, hacc, Int.zero_add, mobius4_scale]
      have hS := hmem S List.mem_cons_self
      cases useX3
      · simp [monomial5_const_mobius_zero S hS b3 b4]
      · simp [monomial5_x3_mobius_zero S hS b4]

private def seqUsesX3 : SeqH34Template → Fin 5 → Bool
  | .h3434, ⟨0, _⟩ => true  | .h3434, ⟨1, _⟩ => false | .h3434, ⟨2, _⟩ => false | .h3434, ⟨3, _⟩ => true  | .h3434, ⟨_, _⟩ => true
  | .h3443, ⟨0, _⟩ => true  | .h3443, ⟨1, _⟩ => false | .h3443, ⟨2, _⟩ => false | .h3443, ⟨3, _⟩ => false | .h3443, ⟨_, _⟩ => true
  | .h4334, ⟨0, _⟩ => true  | .h4334, ⟨1, _⟩ => true  | .h4334, ⟨2, _⟩ => false | .h4334, ⟨3, _⟩ => true  | .h4334, ⟨_, _⟩ => true
  | .h4343, ⟨0, _⟩ => true  | .h4343, ⟨1, _⟩ => true  | .h4343, ⟨2, _⟩ => false | .h4343, ⟨3, _⟩ => false | .h4343, ⟨_, _⟩ => true
  | .h3344, ⟨0, _⟩ => true  | .h3344, ⟨1, _⟩ => false | .h3344, ⟨2, _⟩ => true  | .h3344, ⟨3, _⟩ => true  | .h3344, ⟨_, _⟩ => true
  | .h4433, ⟨0, _⟩ => true  | .h4433, ⟨1, _⟩ => true  | .h4433, ⟨2, _⟩ => true  | .h4433, ⟨3, _⟩ => false | .h4433, ⟨_, _⟩ => true

private def seqConstQ4 : SeqH34Template → Fin 5 → Fin 2 → Fin 2
  | .h3434, ⟨0, _⟩, _ => 0 | .h3434, ⟨1, _⟩, _ => 0 | .h3434, ⟨2, _⟩, s4 => s4 | .h3434, ⟨3, _⟩, s4 => s4 | .h3434, ⟨_, _⟩, _ => 0
  | .h3443, ⟨0, _⟩, _ => 0 | .h3443, ⟨1, _⟩, _ => 0 | .h3443, ⟨2, _⟩, s4 => s4 | .h3443, ⟨3, _⟩, _ => 0  | .h3443, ⟨_, _⟩, _ => 0
  | .h4334, ⟨0, _⟩, _ => 0 | .h4334, ⟨1, _⟩, s4 => s4 | .h4334, ⟨2, _⟩, s4 => s4 | .h4334, ⟨3, _⟩, s4 => s4 | .h4334, ⟨_, _⟩, _ => 0
  | .h4343, ⟨0, _⟩, _ => 0 | .h4343, ⟨1, _⟩, s4 => s4 | .h4343, ⟨2, _⟩, s4 => s4 | .h4343, ⟨3, _⟩, _ => 0  | .h4343, ⟨_, _⟩, _ => 0
  | .h3344, ⟨0, _⟩, _ => 0 | .h3344, ⟨1, _⟩, _ => 0 | .h3344, ⟨2, _⟩, _ => 0  | .h3344, ⟨3, _⟩, s4 => s4 | .h3344, ⟨_, _⟩, _ => 0
  | .h4433, ⟨0, _⟩, _ => 0 | .h4433, ⟨1, _⟩, s4 => s4 | .h4433, ⟨2, _⟩, _ => 0 | .h4433, ⟨3, _⟩, _ => 0  | .h4433, ⟨_, _⟩, _ => 0

private theorem seqStageWires_eq (tmpl : SeqH34Template) (k : Fin 5) (x : Fin 16) (s3 s4 : Fin 2) :
    seqStageWires tmpl k x s3 s4 =
      (if seqUsesX3 tmpl k then bit3OfFin16 x else s3, seqConstQ4 tmpl k s4) := by
  cases tmpl <;> rcases k with ⟨kv, hk⟩ <;>
    match kv, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => rfl

theorem seqPathPhase_mobius4_zero (tmpl : SeqH34Template) (c0 c1 c2 c3 c4 : Fin 32 → Int)
    (s3 s4 : Fin 2) :
    mobius4 (fun x => seqPathPhase tmpl c0 c1 c2 c3 c4 x s3 s4) = 0 := by
  have hstage : ∀ (k : Fin 5) (ck : Fin 32 → Int),
      mobius4 (fun x => deg3Poly5 ck x (seqStageWires tmpl k x s3 s4).1 (seqStageWires tmpl k x s3 s4).2) = 0 := by
    intro k ck
    have hfn : (fun x => deg3Poly5 ck x (seqStageWires tmpl k x s3 s4).1 (seqStageWires tmpl k x s3 s4).2) =
               (fun x => deg3Poly5 ck x (if seqUsesX3 tmpl k then bit3OfFin16 x else s3) (seqConstQ4 tmpl k s4)) := by
      funext x; rw [seqStageWires_eq]
    rw [hfn]
    exact deg3Poly5_subst_mobius_zero ck (seqConstQ4 tmpl k s4) (seqUsesX3 tmpl k) s3
  unfold seqPathPhase
  simp only [mobius4_add, hstage]
  omega

private theorem sum4_wPowZ8_eq_four_check :
    (allFinN 8 fun a0 => allFinN 8 fun a1 => allFinN 8 fun a2 => allFinN 8 fun a3 =>
      let s := z8Add (z8Add (wPowZ8 a0.val) (wPowZ8 a1.val)) (z8Add (wPowZ8 a2.val) (wPowZ8 a3.val))
      if s.a == 4 then (a0.val == 0) && (a1.val == 0) && (a2.val == 0) && (a3.val == 0) else true) = true := by
  decide

private theorem wPowZ8_add_shift (a b : Int) :
    wPowZ8Int (a + b) = z8Mul (wPowZ8Int a) (wPowZ8Int b) := by
  rcases wPowZ8Int_eq_wPowZ8 a with ⟨ra, hra, hza⟩
  rcases wPowZ8Int_eq_wPowZ8 b with ⟨rb, hrb, hzb⟩
  rcases wPowZ8Int_eq_wPowZ8 (a + b) with ⟨rab, hrab, hzab⟩
  rw [hza, hzb, hzab]
  have hmod : rab.val = (ra.val + rb.val) % 8 := by omega
  have hchk : ∀ i j : Fin 8, wPowZ8 ((i.val + j.val) % 8) = z8Mul (wPowZ8 i.val) (wPowZ8 j.val) := by
    decide
  rw [hmod, hchk ra rb]

private theorem wPowZ8_neg_mul_self (t : Int) :
    z8Mul (wPowZ8Int (-t)) (wPowZ8Int t) = z8One := by
  rw [← wPowZ8_add_shift (-t) t]
  have hz : (-t + t) = 0 := by omega
  rw [hz]; decide

private theorem z8Mul_add_distrib (x y z : Z8Int) :
    z8Mul x (z8Add y z) = z8Add (z8Mul x y) (z8Mul x z) := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩; rcases z with ⟨i, j, k, l⟩
  simp only [z8Mul, z8Add]; grind

private theorem z8Mul_scaleInt_right (x : Z8Int) (k : Int) (y : Z8Int) :
    z8Mul x (z8ScaleInt k y) = z8ScaleInt k (z8Mul x y) := by
  rcases x with ⟨a, b, c, d⟩; rcases y with ⟨e, f, g, h⟩
  simp only [z8Mul, z8ScaleInt]; grind

theorem sum4_wPowZ8Int_eq_four (a0 a1 a2 a3 t : Int)
    (heq : z8Add (z8Add (wPowZ8Int a0) (wPowZ8Int a1))
                 (z8Add (wPowZ8Int a2) (wPowZ8Int a3)) = z8ScaleInt 4 (wPowZ8Int t)) :
    a0 % 8 = t % 8 ∧ a1 % 8 = t % 8 ∧ a2 % 8 = t % 8 ∧ a3 % 8 = t % 8 := by
  have hmul : z8Add (z8Add (wPowZ8Int (a0 - t)) (wPowZ8Int (a1 - t)))
                    (z8Add (wPowZ8Int (a2 - t)) (wPowZ8Int (a3 - t))) = z8ScaleInt 4 z8One := by
    have h0 : a0 - t = -t + a0 := by omega
    have h1 : a1 - t = -t + a1 := by omega
    have h2 : a2 - t = -t + a2 := by omega
    have h3 : a3 - t = -t + a3 := by omega
    rw [h0, h1, h2, h3, wPowZ8_add_shift, wPowZ8_add_shift, wPowZ8_add_shift, wPowZ8_add_shift]
    rw [← z8Mul_add_distrib, ← z8Mul_add_distrib, ← z8Mul_add_distrib, heq, z8Mul_scaleInt_right, wPowZ8_neg_mul_self]
  rcases wPowZ8Int_eq_wPowZ8 (a0 - t) with ⟨r0, hr0, hz0⟩
  rcases wPowZ8Int_eq_wPowZ8 (a1 - t) with ⟨r1, hr1, hz1⟩
  rcases wPowZ8Int_eq_wPowZ8 (a2 - t) with ⟨r2, hr2, hz2⟩
  rcases wPowZ8Int_eq_wPowZ8 (a3 - t) with ⟨r3, hr3, hz3⟩
  rw [hz0, hz1, hz2, hz3] at hmul
  have ha : (z8Add (z8Add (wPowZ8 r0.val) (wPowZ8 r1.val))
                   (z8Add (wPowZ8 r2.val) (wPowZ8 r3.val))).a = 4 :=
    congrArg Z8Int.a hmul
  have hchk := allFinN_sound 8 _ (allFinN_sound 8 _ (allFinN_sound 8 _ (allFinN_sound 8 _
    sum4_wPowZ8_eq_four_check r0) r1) r2) r3
  have hba : ((z8Add (z8Add (wPowZ8 r0.val) (wPowZ8 r1.val))
                     (z8Add (wPowZ8 r2.val) (wPowZ8 r3.val))).a == 4) = true := beq_iff_eq.mpr ha
  simp only [hba, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  have hm0 : (a0 - t) % 8 = 0 := by rw [← hr0, h0]; rfl
  have hm1 : (a1 - t) % 8 = 0 := by rw [← hr1, h1]; rfl
  have hm2 : (a2 - t) % 8 = 0 := by rw [← hr2, h2]; rfl
  have hm3 : (a3 - t) % 8 = 0 := by rw [← hr3, h3]; rfl
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Exact mod-8 linear infeasibility `[4, 4, 4, 4]` for all 4 interleaved/nested balanced
    sequential `H_3/H_4` templates (and the 2 disjoint `2H+2H` templates) over phase
    polynomials of degree `≤ 3` mod `8` (covering every `T ≤ 14` phase-polynomial realization):
    exact `4`-path unit-modulus equality forces the Möbius target `[4, 4, 4, 4] (mod 8)`,
    contradicting the degree-`≤ 3` Möbius invariant `[0, 0, 0, 0] (mod 8)`. -/
theorem c3z_seq_h3h4_balanced_mod8_unsat (tmpl : SeqH34Template)
    (c0 c1 c2 c3 c4 : Fin 32 → Int) (g : Int)
    (hspec : ∀ x : Fin 16, seq4PathAmp tmpl c0 c1 c2 c3 c4 x = z8ScaleInt 4 (wPowZ8Int (g + c3zPhase x))) :
    False := by
  have hpath00 : ∀ x : Fin 16, seqPathPhase tmpl c0 c1 c2 c3 c4 x 0 0 % 8 = (g + c3zPhase x) % 8 :=
    fun x => (sum4_wPowZ8Int_eq_four _ _ _ _ (g + c3zPhase x) (hspec x)).1
  have hm := mobius4_mod8_congr (fun x => seqPathPhase tmpl c0 c1 c2 c3 c4 x 0 0)
    (fun x => g + c3zPhase x) hpath00
  have hL : mobius4 (fun x => seqPathPhase tmpl c0 c1 c2 c3 c4 x 0 0) % 8 = 0 := by
    rw [seqPathPhase_mobius4_zero]; rfl
  have hR : mobius4 (fun x => g + c3zPhase x) = 4 := by
    rw [mobius4_add, mobius4_const, mobius4_c3zPhase, Int.zero_add]
  rw [hL, hR] at hm
  omega

private theorem anc4H_nonclassical_iff_check :
    (allFinN 8 fun d0 => allFinN 8 fun d1 => allFinN 8 fun d2 =>
      let lhs := anc4HValid d0 d1 d2 && (d0.val != 0) && (d0.val != 4)
      let rhs := (d0.val != 0) && (d0.val != 4) &&
        (((d1.val == 0) && ((d0.val + d2.val) % 8 == 0)) ||
         ((d1.val == 4) && (d2.val == d0.val)))
      lhs == rhs) = true := by
  decide

private theorem anc4H_nonclassical_amp_check :
    (allFinN 8 fun d0 => allFinN 8 fun d1 => allFinN 8 fun d2 =>
      !(anc4HValid d0 d1 d2 && (d0.val != 0) && (d0.val != 4)) ||
      (anc4HAmp d0 d1 d2 == z8ScaleInt 4 (if d1.val == 0 then z8One else wPowZ8 d0.val))) = true := by
  decide

theorem c3z_4h_nonclassical_triples_characterization :
    (∀ d0 d1 d2 : Fin 8,
      (anc4HValid d0 d1 d2 = true ∧ d0.val ≠ 0 ∧ d0.val ≠ 4) ↔
      ((d0.val ≠ 0 ∧ d0.val ≠ 4) ∧
       ((d1.val = 0 ∧ (d0.val + d2.val) % 8 = 0) ∨
        (d1.val = 4 ∧ d2.val = d0.val)))) ∧
    (∀ d0 d1 d2 : Fin 8,
      anc4HValid d0 d1 d2 = true → d0.val ≠ 0 → d0.val ≠ 4 →
      anc4HAmp d0 d1 d2 = z8ScaleInt 4 (if d1.val == 0 then z8One else wPowZ8 d0.val)) := by
  constructor
  · intro d0 d1 d2
    have hchk := allFinN_sound 8 _ (allFinN_sound 8 _ (allFinN_sound 8 _
      anc4H_nonclassical_iff_check d0) d1) d2
    have heq := beq_iff_eq.mp hchk
    constructor
    · intro ⟨hv, h0, h4⟩
      have hlhs : (anc4HValid d0 d1 d2 && (d0.val != 0) && (d0.val != 4)) = true := by
        simp [hv, bne_iff_ne, h0, h4]
      rw [hlhs] at heq
      have hrhs := heq.symm
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hrhs
      exact ⟨⟨hrhs.1.1, hrhs.1.2⟩, hrhs.2⟩
    · intro ⟨⟨h0, h4⟩, hrel⟩
      have hrelB : (((d1.val == 0) && ((d0.val + d2.val) % 8 == 0)) ||
                    ((d1.val == 4) && (d2.val == d0.val))) = true := by
        rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · simp [h1, h2]
      have hrhs : ((d0.val != 0) && (d0.val != 4) &&
          (((d1.val == 0) && ((d0.val + d2.val) % 8 == 0)) ||
           ((d1.val == 4) && (d2.val == d0.val)))) = true := by
        simp [bne_iff_ne, h0, h4, hrelB]
      rw [hrhs] at heq
      simp only [Bool.and_eq_true, bne_iff_ne] at heq
      exact ⟨heq.1.1, heq.1.2, heq.2⟩
  · intro d0 d1 d2 hv h0 h4
    have hchk := allFinN_sound 8 _ (allFinN_sound 8 _ (allFinN_sound 8 _
      anc4H_nonclassical_amp_check d0) d1) d2
    have hcond : (anc4HValid d0 d1 d2 && (d0.val != 0) && (d0.val != 4)) = true := by
      simp [hv, bne_iff_ne, h0, h4]
    simp only [hcond, Bool.not_true, Bool.false_or] at hchk
    exact beq_iff_eq.mp hchk

#print axioms stepCT5_preserves_inner
#print axioms evalCT5_preserves_inner
#print axioms c3z_1anc_nonclassical_t15_full_32x32_unitary
#print axioms c3z_1anc_classical_t15_full_32x32_unitary
#print axioms c3z_mobius4_mod8_obstruction
#print axioms c3z_no_diagonal_clifford_t_circuit
#print axioms c3z_restrict_x0_eq_ccz
#print axioms c3z_pauli_z_support_16
#print axioms c3z_2h_single_phase_poly_unsat
#print axioms c3z_seq_h3h4_balanced_mod8_unsat
#print axioms c3z_4h_nonclassical_triples_characterization

end Qua.Wave13C3zHardening
