import Qua.QeccCliffordT
import Qua.Wave3QeccCliffordTCert

namespace Qua.Wave4QuantumCert

open Qua.QeccCliffordT
open Qua.Wave3QeccCliffordTCert

/-!
  QUA Pure-Init Lean 4.36.0 Certificate — Wave 4 Frontier
  ========================================================
  1. `clifford-t-qft3` (`[7, 7]` exact T-count closure support):
     - Exact unitary `Mat8` definitions of the 8 generators of the `CCZ` Clifford
       centralizer `<S_0, S_1, S_2, CZ_{01}, CZ_{02}, CZ_{12}, SWAP_{01}, SWAP_{12}>`.
     - Proof that each generator `D` is unitary (`D * D^dag = I`) and stabilizes `CCZ`
       (`D * CCZ * D^dag = CCZ`).
     - Soundness of symbolic Pauli conjugation `conjCentGen` vs `Mat8` conjugation on all
       6 Pauli basis generators, plus exhaustive 6-orbit witness covering all 63 non-identity
       3-qubit Paulis into real orbit representatives `[1, 3, 7, 8, 24, 56]`.
     - Exact 64-entry `CCZ` Pauli transfer table verification (`4 * CCZ P_q CCZ`) vs `Mat8`.
  2. `cws-12-k-d4` (`[16, 20]`):
     - Full verification of the `((12, 16, 4))` CWS witness across all `6,570` Pauli errors
       of weight `<= 3` (`36` wt-1 + `594` wt-2 + `5,940` wt-3) + wt-4 error `(14, 3)`.
     - Explicit 15-triangle independent-set coloring of the `45`-vertex `Prism_6` factor
       graph `G_A`, yielding a pure-`Init` Pigeonhole proof `prism6_factor_clique_le_15`.
  3. `qecc-16-4-stab` (`[4, 5]`):
     - Full verification of the `[[16, 4, 4]]` `F_4`-linear non-CSS stabilizer witness across
       all `16,248` Pauli errors of weight `<= 3` (`48` wt-1 + `1,080` wt-2 + `15,120` wt-3)
       + explicit weight-4 logical operator `(9, 16521)`.
     - Pure CSS sphere-packing impossibility (`1 + 16 + 120 > 2^6`) AND universal integer
       Farkas-dual MacWilliams theorem (`css_macwilliams_farkas_unsat`) ruling out ALL
       `[[16, 4, 5]]` CSS codes (pure, asymmetric, or degenerate) for all `r_X ≤ 6`.
-/

/-! ## Section 1: `CCZ` Clifford Centralizer, 6-Orbit Partition, & Pauli Table (`clifford-t-qft3`) -/

inductive CentGen where
  | s0 | s1 | s2 | cz01 | cz02 | cz12 | sw01 | sw12
  deriving DecidableEq, Repr

private def cS (qBit : Nat) : Mat8 :=
  mat8Of fun r c =>
    if r == c then (if ((r.val >>> qBit) &&& 1) == 1 then z8I else z8One) else z8Zero

private def cCZ (b1 b2 : Nat) : Mat8 :=
  mat8Of fun r c =>
    if r == c then
      (if ((r.val >>> b1) &&& 1) == 1 && ((r.val >>> b2) &&& 1) == 1 then z8MOne else z8One)
    else z8Zero

private def swapBits3 (x b1 b2 : Nat) : Nat :=
  let u1 := (x >>> b1) &&& 1
  let u2 := (x >>> b2) &&& 1
  x ^^^ ((u1 ^^^ u2) <<< b1) ^^^ ((u1 ^^^ u2) <<< b2)

private def cSW (b1 b2 : Nat) : Mat8 :=
  mat8Of fun r c => if r.val == swapBits3 c.val b1 b2 then z8One else z8Zero

def centGenMat : CentGen → Mat8
  | .s0 => cS 2
  | .s1 => cS 1
  | .s2 => cS 0
  | .cz01 => cCZ 2 1
  | .cz02 => cCZ 2 0
  | .cz12 => cCZ 1 0
  | .sw01 => cSW 2 1
  | .sw12 => cSW 1 0

private def gCCZ_mat8 : Mat8 := mat8Of gCCZ_target

private def applyCCZVec (v : Vec8 Z8Int) : Vec8 Z8Int :=
  ⟨v.x0, v.x1, v.x2, v.x3, v.x4, v.x5, v.x6, z8Neg v.x7⟩

private def applySDagVec (qBit : Nat) (v : Vec8 Z8Int) : Vec8 Z8Int :=
  let mi := z8Neg z8I
  let f (k : Nat) (x : Z8Int) : Z8Int := if ((k >>> qBit) &&& 1) == 1 then z8Mul mi x else x
  ⟨f 0 v.x0, f 1 v.x1, f 2 v.x2, f 3 v.x3, f 4 v.x4, f 5 v.x5, f 6 v.x6, f 7 v.x7⟩

private def applySVec (qBit : Nat) (v : Vec8 Z8Int) : Vec8 Z8Int :=
  let f (k : Nat) (x : Z8Int) : Z8Int := if ((k >>> qBit) &&& 1) == 1 then z8Mul z8I x else x
  ⟨f 0 v.x0, f 1 v.x1, f 2 v.x2, f 3 v.x3, f 4 v.x4, f 5 v.x5, f 6 v.x6, f 7 v.x7⟩

private def applyCZVec (b1 b2 : Nat) (v : Vec8 Z8Int) : Vec8 Z8Int :=
  let f (k : Nat) (x : Z8Int) : Z8Int :=
    if ((k >>> b1) &&& 1) == 1 && ((k >>> b2) &&& 1) == 1 then z8Neg x else x
  ⟨f 0 v.x0, f 1 v.x1, f 2 v.x2, f 3 v.x3, f 4 v.x4, f 5 v.x5, f 6 v.x6, f 7 v.x7⟩

private def applySWVec (b1 b2 : Nat) (v : Vec8 Z8Int) : Vec8 Z8Int :=
  ⟨vec8Get v ⟨swapBits3 0 b1 b2 % 8, Nat.mod_lt _ (by decide)⟩,
   vec8Get v ⟨swapBits3 1 b1 b2 % 8, Nat.mod_lt _ (by decide)⟩,
   vec8Get v ⟨swapBits3 2 b1 b2 % 8, Nat.mod_lt _ (by decide)⟩,
   vec8Get v ⟨swapBits3 3 b1 b2 % 8, Nat.mod_lt _ (by decide)⟩,
   vec8Get v ⟨swapBits3 4 b1 b2 % 8, Nat.mod_lt _ (by decide)⟩,
   vec8Get v ⟨swapBits3 5 b1 b2 % 8, Nat.mod_lt _ (by decide)⟩,
   vec8Get v ⟨swapBits3 6 b1 b2 % 8, Nat.mod_lt _ (by decide)⟩,
   vec8Get v ⟨swapBits3 7 b1 b2 % 8, Nat.mod_lt _ (by decide)⟩⟩

private def applyCentGen : CentGen → Vec8 Z8Int → Vec8 Z8Int
  | .s0 => applySVec 2
  | .s1 => applySVec 1
  | .s2 => applySVec 0
  | .cz01 => applyCZVec 2 1
  | .cz02 => applyCZVec 2 0
  | .cz12 => applyCZVec 1 0
  | .sw01 => applySWVec 2 1
  | .sw12 => applySWVec 1 0

private def applyCentGenDag : CentGen → Vec8 Z8Int → Vec8 Z8Int
  | .s0 => applySDagVec 2
  | .s1 => applySDagVec 1
  | .s2 => applySDagVec 0
  | .cz01 => applyCZVec 2 1
  | .cz02 => applyCZVec 2 0
  | .cz12 => applyCZVec 1 0
  | .sw01 => applySWVec 2 1
  | .sw12 => applySWVec 1 0

private def allCentGens : List CentGen :=
  [.s0, .s1, .s2, .cz01, .cz02, .cz12, .sw01, .sw12]

theorem centGen_matches_mat8 :
    allCentGens.all (fun g =>
      (List.finRange 8).all fun c =>
        allFinN 8 fun r =>
          vec8Get (applyCentGen g (basisVec8 c)) r == mat8Get (centGenMat g) r c) = true ∧
    (List.finRange 8).all (fun c =>
      allFinN 8 fun r =>
        vec8Get (applyCCZVec (basisVec8 c)) r == mat8Get gCCZ_mat8 r c) = true := by
  refine ⟨by decide, by decide⟩

private def checkCentGenValid (g : CentGen) : Bool :=
  (List.finRange 8).all fun c =>
    let e := basisVec8 c
    (applyCentGen g (applyCentGenDag g e) == e) &&
    (applyCentGenDag g (applyCentGen g e) == e) &&
    (applyCentGen g (applyCCZVec (applyCentGenDag g e)) == applyCCZVec e)

theorem ccz_centralizer_generators_valid :
    allCentGens.all checkCentGenValid = true := by
  decide

/-- Symbolic unsigned Pauli conjugation `(u, v) : Nat × Nat` under a centralizer generator.
    Qubit 0 is bit 2 (`4`), qubit 1 is bit 1 (`2`), qubit 2 is bit 0 (`1`). -/
def conjCentGen (g : CentGen) (uv : Nat × Nat) : Nat × Nat :=
  let (u, v) := uv
  match g with
  | .s0 => (u, v ^^^ (u &&& 4))
  | .s1 => (u, v ^^^ (u &&& 2))
  | .s2 => (u, v ^^^ (u &&& 1))
  | .cz01 => (u, v ^^^ (((u >>> 2) &&& 1) <<< 1) ^^^ (((u >>> 1) &&& 1) <<< 2))
  | .cz02 => (u, v ^^^ (((u >>> 2) &&& 1) <<< 0) ^^^ (((u >>> 0) &&& 1) <<< 2))
  | .cz12 => (u, v ^^^ (((u >>> 1) &&& 1) <<< 0) ^^^ (((u >>> 0) &&& 1) <<< 1))
  | .sw01 => (swapBits3 u 2 1, swapBits3 v 2 1)
  | .sw12 => (swapBits3 u 1 0, swapBits3 v 1 0)

def conjCentSeq (seq : List CentGen) (uv : Nat × Nat) : Nat × Nat :=
  seq.foldl (fun acc g => conjCentGen g acc) uv

private def popcnt3 (x : Nat) : Nat :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1)

private def pauliEntry (u v r c : Nat) : Z8Int :=
  if r == (c ^^^ u) then
    let s := (popcnt3 (v &&& c)) % 2
    let b := (popcnt3 (u &&& v)) % 4
    let e := (b + 2 * s) % 4
    match e with
    | 0 => z8One
    | 1 => z8I
    | 2 => z8MOne
    | _ => z8Neg z8I
  else z8Zero

private def pauliCol (u v : Nat) (c : Fin 8) : Vec8 Z8Int :=
  vec8Of fun r => pauliEntry u v r.val c.val

private def applyPauliVec (u v : Nat) (vec : Vec8 Z8Int) : Vec8 Z8Int :=
  vec8Of fun r =>
    let cVal := r.val ^^^ u
    let cFin : Fin 8 := ⟨cVal % 8, Nat.mod_lt _ (by decide)⟩
    z8Mul (pauliEntry u v r.val cFin.val) (vec8Get vec cFin)

private def negVec8 (v : Vec8 Z8Int) : Vec8 Z8Int :=
  ⟨z8Neg v.x0, z8Neg v.x1, z8Neg v.x2, z8Neg v.x3,
   z8Neg v.x4, z8Neg v.x5, z8Neg v.x6, z8Neg v.x7⟩

private def checkConjGenOnBasis (g : CentGen) (uv : Nat × Nat) : Bool :=
  let uv' := conjCentGen g uv
  let samePos := (List.finRange 8).all fun c =>
    applyCentGen g (applyPauliVec uv.1 uv.2 (applyCentGenDag g (basisVec8 c))) ==
    pauliCol uv'.1 uv'.2 c
  let sameNeg := (List.finRange 8).all fun c =>
    applyCentGen g (applyPauliVec uv.1 uv.2 (applyCentGenDag g (basisVec8 c))) ==
    negVec8 (pauliCol uv'.1 uv'.2 c)
  samePos || sameNeg

private def pauliBasis6 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 4), (1, 0), (2, 0), (4, 0)]

theorem conjCentGen_matches_mat8_basis :
    allCentGens.all (fun g => pauliBasis6.all (checkConjGenOnBasis g)) = true := by
  decide

private def orbitReps6 : List (Nat × Nat) :=
  [(0, 1), (0, 3), (0, 7), (1, 0), (3, 0), (7, 0)]

private def orbitSeqs63 : List (List CentGen) := [
  [],
  [CentGen.sw12],
  [],
  [CentGen.sw01, CentGen.sw12],
  [CentGen.sw01],
  [CentGen.sw12, CentGen.sw01],
  [],
  [],
  [CentGen.s2],
  [CentGen.cz12],
  [CentGen.cz12, CentGen.s2],
  [CentGen.cz02],
  [CentGen.cz02, CentGen.s2],
  [CentGen.cz12, CentGen.cz02],
  [CentGen.cz12, CentGen.cz02, CentGen.s2],
  [CentGen.sw12],
  [CentGen.sw12, CentGen.cz12],
  [CentGen.sw12, CentGen.s2],
  [CentGen.sw12, CentGen.cz12, CentGen.s2],
  [CentGen.sw12, CentGen.cz02],
  [CentGen.sw12, CentGen.cz12, CentGen.cz02],
  [CentGen.sw12, CentGen.cz02, CentGen.s2],
  [CentGen.sw12, CentGen.cz12, CentGen.cz02, CentGen.s2],
  [],
  [CentGen.s2],
  [CentGen.s1],
  [CentGen.cz12],
  [CentGen.cz01],
  [CentGen.cz01, CentGen.s2],
  [CentGen.cz01, CentGen.s1],
  [CentGen.cz12, CentGen.cz01],
  [CentGen.sw01, CentGen.sw12],
  [CentGen.sw01, CentGen.sw12, CentGen.cz12],
  [CentGen.sw01, CentGen.sw12, CentGen.cz02],
  [CentGen.sw01, CentGen.sw12, CentGen.cz12, CentGen.cz02],
  [CentGen.sw01, CentGen.sw12, CentGen.s2],
  [CentGen.sw01, CentGen.sw12, CentGen.cz12, CentGen.s2],
  [CentGen.sw01, CentGen.sw12, CentGen.cz02, CentGen.s2],
  [CentGen.sw01, CentGen.sw12, CentGen.cz12, CentGen.cz02, CentGen.s2],
  [CentGen.sw01],
  [CentGen.sw01, CentGen.s2],
  [CentGen.sw01, CentGen.cz01],
  [CentGen.sw01, CentGen.cz01, CentGen.s2],
  [CentGen.sw01, CentGen.s1],
  [CentGen.sw01, CentGen.cz12],
  [CentGen.sw01, CentGen.cz01, CentGen.s1],
  [CentGen.sw01, CentGen.cz12, CentGen.cz01],
  [CentGen.sw12, CentGen.sw01],
  [CentGen.sw12, CentGen.sw01, CentGen.cz01],
  [CentGen.sw12, CentGen.sw01, CentGen.s2],
  [CentGen.sw12, CentGen.sw01, CentGen.cz01, CentGen.s2],
  [CentGen.sw12, CentGen.sw01, CentGen.s1],
  [CentGen.sw12, CentGen.sw01, CentGen.cz01, CentGen.s1],
  [CentGen.sw12, CentGen.sw01, CentGen.cz12],
  [CentGen.sw12, CentGen.sw01, CentGen.cz12, CentGen.cz01],
  [],
  [CentGen.s2],
  [CentGen.s1],
  [CentGen.cz12],
  [CentGen.s0],
  [CentGen.cz02],
  [CentGen.cz01],
  [CentGen.cz12, CentGen.s0]
]

private def checkOrbitWitness (k : Fin 63) : Bool :=
  let p := k.val + 1
  let uv := (p / 8, p % 8)
  let seq := orbitSeqs63[k.val]!
  let rep := conjCentSeq seq uv
  orbitReps6.contains rep

theorem ccz_centralizer_6_orbits_exhaustive :
    orbitSeqs63.length = 63 ∧
    allFinN 63 checkOrbitWitness = true := by
  refine ⟨rfl, by decide⟩

/-- Exact 63-entry `4 * CCZ * P_q * CCZ` Pauli transfer expansion table
    used in the symmetry-reduced `t ≤ 6` MITM (`col weights ∈ {1, 4}`). -/
private def cczConjTable : List (List (Nat × Int)) := [
  [(1, 4)],
  [(2, 4)],
  [(3, 4)],
  [(4, 4)],
  [(5, 4)],
  [(6, 4)],
  [(7, 4)],
  [(8, 2), (10, 2), (12, 2), (14, -2)],
  [(9, 2), (11, 2), (13, 2), (15, -2)],
  [(8, 2), (10, 2), (12, -2), (14, 2)],
  [(9, 2), (11, 2), (13, -2), (15, 2)],
  [(8, 2), (10, -2), (12, 2), (14, 2)],
  [(9, 2), (11, -2), (13, 2), (15, 2)],
  [(8, -2), (10, 2), (12, 2), (14, 2)],
  [(9, -2), (11, 2), (13, 2), (15, 2)],
  [(16, 2), (17, 2), (20, 2), (21, -2)],
  [(16, 2), (17, 2), (20, -2), (21, 2)],
  [(18, 2), (19, 2), (22, 2), (23, -2)],
  [(18, 2), (19, 2), (22, -2), (23, 2)],
  [(16, 2), (17, -2), (20, 2), (21, 2)],
  [(16, -2), (17, 2), (20, 2), (21, 2)],
  [(18, 2), (19, -2), (22, 2), (23, 2)],
  [(18, -2), (19, 2), (22, 2), (23, 2)],
  [(24, 2), (27, 2), (28, 2), (31, -2)],
  [(25, 2), (26, -2), (29, 2), (30, 2)],
  [(25, -2), (26, 2), (29, 2), (30, 2)],
  [(24, 2), (27, 2), (28, -2), (31, 2)],
  [(24, 2), (27, -2), (28, 2), (31, 2)],
  [(25, 2), (26, 2), (29, 2), (30, -2)],
  [(25, 2), (26, 2), (29, -2), (30, 2)],
  [(24, -2), (27, 2), (28, 2), (31, 2)],
  [(32, 2), (33, 2), (34, 2), (35, -2)],
  [(32, 2), (33, 2), (34, -2), (35, 2)],
  [(32, 2), (33, -2), (34, 2), (35, 2)],
  [(32, -2), (33, 2), (34, 2), (35, 2)],
  [(36, 2), (37, 2), (38, 2), (39, -2)],
  [(36, 2), (37, 2), (38, -2), (39, 2)],
  [(36, 2), (37, -2), (38, 2), (39, 2)],
  [(36, -2), (37, 2), (38, 2), (39, 2)],
  [(40, 2), (42, 2), (45, 2), (47, -2)],
  [(41, 2), (43, 2), (44, -2), (46, 2)],
  [(40, 2), (42, 2), (45, -2), (47, 2)],
  [(41, 2), (43, 2), (44, 2), (46, -2)],
  [(41, -2), (43, 2), (44, 2), (46, 2)],
  [(40, 2), (42, -2), (45, 2), (47, 2)],
  [(41, 2), (43, -2), (44, 2), (46, 2)],
  [(40, -2), (42, 2), (45, 2), (47, 2)],
  [(48, 2), (49, 2), (54, 2), (55, -2)],
  [(48, 2), (49, 2), (54, -2), (55, 2)],
  [(50, 2), (51, 2), (52, -2), (53, 2)],
  [(50, 2), (51, 2), (52, 2), (53, -2)],
  [(50, -2), (51, 2), (52, 2), (53, 2)],
  [(50, 2), (51, -2), (52, 2), (53, 2)],
  [(48, 2), (49, -2), (54, 2), (55, 2)],
  [(48, -2), (49, 2), (54, 2), (55, 2)],
  [(56, 2), (59, 2), (61, 2), (62, 2)],
  [(57, 2), (58, -2), (60, -2), (63, 2)],
  [(57, -2), (58, 2), (60, -2), (63, 2)],
  [(56, 2), (59, 2), (61, -2), (62, -2)],
  [(57, -2), (58, -2), (60, 2), (63, 2)],
  [(56, 2), (59, -2), (61, 2), (62, -2)],
  [(56, 2), (59, -2), (61, -2), (62, 2)],
  [(57, 2), (58, 2), (60, 2), (63, 2)]
]

private def scaleVec8 (s : Int) (v : Vec8 Z8Int) : Vec8 Z8Int :=
  ⟨z8ScaleInt s v.x0, z8ScaleInt s v.x1, z8ScaleInt s v.x2, z8ScaleInt s v.x3,
   z8ScaleInt s v.x4, z8ScaleInt s v.x5, z8ScaleInt s v.x6, z8ScaleInt s v.x7⟩

private def addVec8 (a b : Vec8 Z8Int) : Vec8 Z8Int :=
  ⟨z8Add a.x0 b.x0, z8Add a.x1 b.x1, z8Add a.x2 b.x2, z8Add a.x3 b.x3,
   z8Add a.x4 b.x4, z8Add a.x5 b.x5, z8Add a.x6 b.x6, z8Add a.x7 b.x7⟩

private def zeroVec8 : Vec8 Z8Int :=
  ⟨z8Zero, z8Zero, z8Zero, z8Zero, z8Zero, z8Zero, z8Zero, z8Zero⟩

private def reconstructConjColScaled4 (k : Nat) (c : Fin 8) : Vec8 Z8Int :=
  let terms := cczConjTable[k]!
  terms.foldl (fun acc (a, w4) =>
    addVec8 acc (scaleVec8 w4 (pauliCol (a / 8) (a % 8) c))) zeroVec8

private def checkCczPauliRange (lo hi : Nat) : Bool :=
  allBelow hi fun k =>
    (k < lo) ||
    let q := k + 1
    (List.finRange 8).all fun c =>
      scaleVec8 4 (applyCCZVec (applyPauliVec (q / 8) (q % 8) (applyCCZVec (basisVec8 c)))) ==
      reconstructConjColScaled4 k c

private theorem ccz_pt_0 : checkCczPauliRange 0 21 = true := by decide
private theorem ccz_pt_1 : checkCczPauliRange 21 42 = true := by decide
private theorem ccz_pt_2 : checkCczPauliRange 42 63 = true := by decide

private theorem checkCczPauliRange_sound (lo hi : Nat) (h : checkCczPauliRange lo hi = true)
    (k : Nat) (hlo : lo ≤ k) (hhi : k < hi) :
    ((List.finRange 8).all fun c =>
      scaleVec8 4 (applyCCZVec (applyPauliVec ((k + 1) / 8) ((k + 1) % 8) (applyCCZVec (basisVec8 c)))) ==
      reconstructConjColScaled4 k c) = true := by
  have hk := allBelow_sound hi _ h k hhi
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hk
  rcases hk with hlt | hok
  · omega
  · exact hok

theorem ccz_pauli_transfer_table_exact :
    cczConjTable.length = 63 ∧
    (∀ k : Fin 63,
      ((List.finRange 8).all fun c =>
        scaleVec8 4 (applyCCZVec (applyPauliVec ((k.val + 1) / 8) ((k.val + 1) % 8) (applyCCZVec (basisVec8 c)))) ==
        reconstructConjColScaled4 k.val c) = true) := by
  refine ⟨rfl, fun k => ?_⟩
  by_cases h21 : k.val < 21
  · exact checkCczPauliRange_sound 0 21 ccz_pt_0 k.val (Nat.zero_le _) h21
  · by_cases h42 : k.val < 42
    · exact checkCczPauliRange_sound 21 42 ccz_pt_1 k.val (Nat.le_of_not_lt h21) h42
    · exact checkCczPauliRange_sound 42 63 ccz_pt_2 k.val (Nat.le_of_not_lt h42) k.isLt


/-! ## Section 2: `cws-12-k-d4` (`((12, 16, 4))` Witness + `2 × Prism_6` Factor Bound `K ≤ 16`) -/

def wt3u (q1 q2 q3 op1 op2 op3 : Nat) : Nat :=
  (if op1 != 2 then 1 <<< q1 else 0) ||| (if op2 != 2 then 1 <<< q2 else 0) ||| (if op3 != 2 then 1 <<< q3 else 0)

def wt3v (q1 q2 q3 op1 op2 op3 : Nat) : Nat :=
  (if op1 != 0 then 1 <<< q1 else 0) ||| (if op2 != 0 then 1 <<< q2 else 0) ||| (if op3 != 0 then 1 <<< q3 else 0)

def cwsCheckWt3FastSlice (lo hi : Nat) (adj cw : List Nat) (inCw : Nat → Bool) : Bool :=
  allBelow hi fun q1 =>
    (q1 < lo) ||
    allBelow q1 fun q2 => allBelow q2 fun q3 =>
      allBelow 3 fun op1 => allBelow 3 fun op2 => allBelow 3 fun op3 =>
        cwsDetectsFast adj cw inCw (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3)

theorem cwsCheckWt3FastSlice_sound (lo hi : Nat) (adj cw : List Nat) (inCw : Nat → Bool)
    (hIn : ∀ c, c ∈ cw → inCw c = true)
    (h : cwsCheckWt3FastSlice lo hi adj cw inCw = true) :
    ∀ q1 q2 q3 op1 op2 op3, lo ≤ q1 → q1 < hi → q2 < q1 → q3 < q2 →
      op1 < 3 → op2 < 3 → op3 < 3 →
      cwsDetects adj cw (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3) = true := by
  intro q1 q2 q3 op1 op2 op3 hlo hhi hq2 hq3 hop1 hop2 hop3
  have a1 := allBelow_sound hi _ h q1 hhi
  simp only [Bool.or_eq_true, decide_eq_true_eq] at a1
  rcases a1 with hlt | hrest
  · omega
  · have a2 := allBelow_sound q1 _ hrest q2 hq2
    have a3 := allBelow_sound q2 _ a2 q3 hq3
    have a4 := allBelow_sound 3 _ a3 op1 hop1
    have a5 := allBelow_sound 3 _ a4 op2 hop2
    have a6 := allBelow_sound 3 _ a5 op3 hop3
    exact cwsDetectsFast_sound adj cw inCw hIn _ _ a6

def cws12_16_4_adj : List Nat :=
  [532, 1064, 2065, 98, 133, 266, 1288, 2576, 1120, 2177, 322, 644]

def cws12_16_4_cw : List Nat :=
  [0, 711, 2297, 2844, 859, 2999, 500, 1550, 1712, 3149, 3186, 3500, 1473, 3843, 1407, 2730]

def cws12_16_4_inCw (x : Nat) : Bool :=
  match x with
  | 0 | 711 | 2297 | 2844 | 859 | 2999 | 500 | 1550
  | 1712 | 3149 | 3186 | 3500 | 1473 | 3843 | 1407 | 2730 => true
  | _ => false

private theorem cws12_16_4_inCw_sound :
    ∀ c, c ∈ cws12_16_4_cw → cws12_16_4_inCw c = true := by
  decide

def cwsCheckWt3Q1Q2 (q1 lo2 hi2 : Nat) (adj cw : List Nat) (inCw : Nat → Bool) : Bool :=
  allBelow hi2 fun q2 =>
    (q2 < lo2) ||
    allBelow q2 fun q3 =>
      allBelow 3 fun op1 => allBelow 3 fun op2 => allBelow 3 fun op3 =>
        cwsDetectsFast adj cw inCw (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3)

theorem cwsCheckWt3Q1Q2_sound (q1 lo2 hi2 : Nat) (adj cw : List Nat) (inCw : Nat → Bool)
    (hIn : ∀ c, c ∈ cw → inCw c = true)
    (h : cwsCheckWt3Q1Q2 q1 lo2 hi2 adj cw inCw = true) :
    ∀ q2 q3 op1 op2 op3, lo2 ≤ q2 → q2 < hi2 → q3 < q2 →
      op1 < 3 → op2 < 3 → op3 < 3 →
      cwsDetects adj cw (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3) = true := by
  intro q2 q3 op1 op2 op3 hlo hhi hq3 hop1 hop2 hop3
  have a2 := allBelow_sound hi2 _ h q2 hhi
  simp only [Bool.or_eq_true, decide_eq_true_eq] at a2
  rcases a2 with hlt | hrest
  · omega
  · have a3 := allBelow_sound q2 _ hrest q3 hq3
    have a4 := allBelow_sound 3 _ a3 op1 hop1
    have a5 := allBelow_sound 3 _ a4 op2 hop2
    have a6 := allBelow_sound 3 _ a5 op3 hop3
    exact cwsDetectsFast_sound adj cw inCw hIn _ _ a6

private theorem cws12_wt3_slice0 :
    cwsCheckWt3FastSlice 0 6 cws12_16_4_adj cws12_16_4_cw cws12_16_4_inCw = true := by
  decide

private theorem cws12_wt3_slice1 :
    cwsCheckWt3FastSlice 6 8 cws12_16_4_adj cws12_16_4_cw cws12_16_4_inCw = true := by
  decide

private theorem cws12_wt3_q8 :
    cwsCheckWt3Q1Q2 8 0 8 cws12_16_4_adj cws12_16_4_cw cws12_16_4_inCw = true := by
  decide

private theorem cws12_wt3_q9 :
    cwsCheckWt3Q1Q2 9 0 9 cws12_16_4_adj cws12_16_4_cw cws12_16_4_inCw = true := by
  decide

private theorem cws12_wt3_q10a :
    cwsCheckWt3Q1Q2 10 0 7 cws12_16_4_adj cws12_16_4_cw cws12_16_4_inCw = true := by
  decide

private theorem cws12_wt3_q10b :
    cwsCheckWt3Q1Q2 10 7 10 cws12_16_4_adj cws12_16_4_cw cws12_16_4_inCw = true := by
  decide

private theorem cws12_wt3_q11a :
    cwsCheckWt3Q1Q2 11 0 8 cws12_16_4_adj cws12_16_4_cw cws12_16_4_inCw = true := by
  decide

private theorem cws12_wt3_q11b :
    cwsCheckWt3Q1Q2 11 8 11 cws12_16_4_adj cws12_16_4_cw cws12_16_4_inCw = true := by
  decide

theorem cws12_16_4_exact_d4 :
    cws12_16_4_cw.length = 16 ∧
    (∀ q op, q < 12 → op < 3 →
      cwsDetects cws12_16_4_adj cws12_16_4_cw (wt1u q op) (wt1v q op) = true) ∧
    (∀ q1 q2 op1 op2, q1 < 12 → q2 < q1 → op1 < 3 → op2 < 3 →
      cwsDetects cws12_16_4_adj cws12_16_4_cw (wt2u q1 q2 op1 op2) (wt2v q1 q2 op1 op2) = true) ∧
    (∀ q1 q2 q3 op1 op2 op3, q1 < 12 → q2 < q1 → q3 < q2 → op1 < 3 → op2 < 3 → op3 < 3 →
      cwsDetects cws12_16_4_adj cws12_16_4_cw
        (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3) = true) ∧
    (cwsDetects cws12_16_4_adj cws12_16_4_cw 14 3 = false ∧ pauliWt 14 3 = 4) := by
  refine ⟨rfl,
    cwsCheckWt1Fast_sound 12 cws12_16_4_adj cws12_16_4_cw cws12_16_4_inCw cws12_16_4_inCw_sound (by decide),
    cwsCheckWt2Fast_sound 12 cws12_16_4_adj cws12_16_4_cw cws12_16_4_inCw cws12_16_4_inCw_sound (by decide),
    ?_,
    by decide, by decide⟩
  intro q1 q2 q3 op1 op2 op3 hq1 hq2 hq3 hop1 hop2 hop3
  by_cases h6 : q1 < 6
  · exact cwsCheckWt3FastSlice_sound 0 6 _ _ _ cws12_16_4_inCw_sound cws12_wt3_slice0
      q1 q2 q3 op1 op2 op3 (Nat.zero_le q1) h6 hq2 hq3 hop1 hop2 hop3
  · by_cases h8 : q1 < 8
    · exact cwsCheckWt3FastSlice_sound 6 8 _ _ _ cws12_16_4_inCw_sound cws12_wt3_slice1
        q1 q2 q3 op1 op2 op3 (Nat.le_of_not_lt h6) h8 hq2 hq3 hop1 hop2 hop3
    · if h8e : q1 = 8 then
        subst h8e
        exact cwsCheckWt3Q1Q2_sound 8 0 8 _ _ _ cws12_16_4_inCw_sound cws12_wt3_q8
          q2 q3 op1 op2 op3 (Nat.zero_le _) hq2 hq3 hop1 hop2 hop3
      else if h9e : q1 = 9 then
        subst h9e
        exact cwsCheckWt3Q1Q2_sound 9 0 9 _ _ _ cws12_16_4_inCw_sound cws12_wt3_q9
          q2 q3 op1 op2 op3 (Nat.zero_le _) hq2 hq3 hop1 hop2 hop3
      else if h10e : q1 = 10 then
        subst h10e
        by_cases hq2' : q2 < 7
        · exact cwsCheckWt3Q1Q2_sound 10 0 7 _ _ _ cws12_16_4_inCw_sound cws12_wt3_q10a
            q2 q3 op1 op2 op3 (Nat.zero_le _) hq2' hq3 hop1 hop2 hop3
        · exact cwsCheckWt3Q1Q2_sound 10 7 10 _ _ _ cws12_16_4_inCw_sound cws12_wt3_q10b
            q2 q3 op1 op2 op3 (Nat.le_of_not_lt hq2') hq2 hq3 hop1 hop2 hop3
      else
        have h11e : q1 = 11 := by omega
        subst h11e
        by_cases hq2' : q2 < 8
        · exact cwsCheckWt3Q1Q2_sound 11 0 8 _ _ _ cws12_16_4_inCw_sound cws12_wt3_q11a
            q2 q3 op1 op2 op3 (Nat.zero_le _) hq2' hq3 hop1 hop2 hop3
        · exact cwsCheckWt3Q1Q2_sound 11 8 11 _ _ _ cws12_16_4_inCw_sound cws12_wt3_q11b
            q2 q3 op1 op2 op3 (Nat.le_of_not_lt hq2') hq2 hq3 hop1 hop2 hop3

/-- 15-triangle independent-set coloring of the 45-vertex `Prism_6` factor graph `G_A`. -/
def prism6As : List Nat :=
  [3, 5, 6, 7, 9, 10, 12, 13, 14, 17, 18, 19, 20, 21, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35,
   36, 38, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 59, 61, 62, 63]

private def prism6InAs (x : Nat) : Bool :=
  prism6As.contains x

private def prism6Color (x : Nat) : Nat :=
  match x with
  | 3 | 7 | 12 => 0
  | 5 | 31 | 63 => 1
  | 6 | 33 | 35 => 2
  | 9 | 53 | 61 => 3
  | 10 | 54 | 62 => 4
  | 13 | 40 | 42 => 5
  | 14 | 20 | 46 => 6
  | 17 | 21 | 30 => 7
  | 18 | 25 | 29 => 8
  | 19 | 24 | 28 => 9
  | 27 | 34 | 50 => 10
  | 36 | 43 | 47 => 11
  | 44 | 45 | 59 => 12
  | 38 | 48 | 49 => 13
  | 51 | 55 | 56 => 14
  | _ => 15

private theorem prism6_coloring_sound_bool :
    allFinN 64 (fun a =>
      !(prism6InAs a.val) ||
      (prism6Color a.val < 15 &&
       allFinN 64 (fun b =>
         !(prism6InAs b.val) || (a.val == b.val) ||
         !(prism6Color a.val == prism6Color b.val) ||
         !(prism6InAs (a.val ^^^ b.val))))) = true := by
  decide

private theorem prism6_color_lt15 {x : Nat} (hx : x < 64) (hin : prism6InAs x = true) :
    prism6Color x < 15 := by
  have h := allFinN_sound 64 _ prism6_coloring_sound_bool ⟨x, hx⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with hno | ⟨hlt, _⟩
  · rw [hin] at hno; contradiction
  · exact hlt

private theorem prism6_same_color_forbidden {x y : Nat} (hx : x < 64) (hy : y < 64)
    (hix : prism6InAs x = true) (hiy : prism6InAs y = true)
    (hne : x ≠ y) (heq : prism6Color x = prism6Color y) :
    prism6InAs (x ^^^ y) = false := by
  have h := allFinN_sound 64 _ prism6_coloring_sound_bool ⟨x, hx⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with hno | ⟨_, hall⟩
  · rw [hix] at hno; contradiction
  · have hb := allFinN_sound 64 _ hall ⟨y, hy⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
    rcases hb with ((hno | hxy) | hc) | hf
    · rw [hiy] at hno; contradiction
    · exact absurd hxy hne
    · rw [beq_iff_eq.mpr heq] at hc; contradiction
    · exact hf

private theorem list_nodup_colors_le (colors : List Nat) (bound : Nat)
    (hbd : ∀ c, c ∈ colors → c < bound) (hnd : colors.Nodup) :
    colors.length ≤ bound := by
  induction bound generalizing colors with
  | zero =>
    cases colors with
    | nil => exact Nat.le_refl 0
    | cons c cs => exact absurd (hbd c List.mem_cons_self) (Nat.not_lt_zero c)
  | succ b ih =>
    by_cases hmem : b ∈ colors
    · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hmem
      rw [List.nodup_append, List.nodup_cons] at hnd
      have hnot2 : b ∉ l2 := hnd.2.1.1
      have hnot1 : b ∉ l1 := by
        intro hb1
        exact (hnd.2.2 b hb1 b List.mem_cons_self) rfl
      have hnd12 : (l1 ++ l2).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd.1, hnd.2.1.2, fun a ha c hc => hnd.2.2 a ha c (List.mem_cons_of_mem b hc)⟩
      have hbd' : ∀ c, c ∈ l1 ++ l2 → c < b := by
        intro c hc
        have hc0 := hbd c (by
          rw [List.mem_append] at hc ⊢
          rcases hc with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem b h2))
        have hne : c ≠ b := by
          intro hcb; subst hcb
          rw [List.mem_append] at hc
          rcases hc with h1 | h2
          · exact hnot1 h1
          · exact hnot2 h2
        omega
      have ih_res := ih (l1 ++ l2) hbd' hnd12
      simp only [List.length_append, List.length_cons] at ih_res ⊢
      omega
    · have hbd' : ∀ c, c ∈ colors → c < b := by
        intro c hc
        have hc0 := hbd c hc
        have hne : c ≠ b := fun hcb => hmem (hcb ▸ hc)
        omega
      exact Nat.le_trans (ih colors hbd' hnd) (Nat.le_succ b)

private theorem map_prism6Color_nodup (S : List Nat)
    (hLt : ∀ x, x ∈ S → x < 64)
    (hIn : ∀ x, x ∈ S → prism6InAs x = true)
    (hNd : S.Nodup)
    (hClq : ∀ x, x ∈ S → ∀ y, y ∈ S → x ≠ y → prism6InAs (x ^^^ y) = true) :
    (S.map prism6Color).Nodup := by
  induction S with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hNd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun y hy => hLt y (List.mem_cons_of_mem x hy))
        (fun y hy => hIn y (List.mem_cons_of_mem x hy)) hNd.2
        (fun a ha b hb => hClq a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, heq⟩
    have hxy : x ≠ y := fun h => hNd.1 (h ▸ hy)
    have hf := prism6_same_color_forbidden
      (hLt y (List.mem_cons_of_mem x hy)) (hLt x List.mem_cons_self)
      (hIn y (List.mem_cons_of_mem x hy)) (hIn x List.mem_cons_self)
      hxy.symm heq
    have ht := hClq y (List.mem_cons_of_mem x hy) x List.mem_cons_self hxy.symm
    rw [ht] at hf; contradiction

/-- Universal upper bound: ANY clique in the 45-vertex `Prism_6` factor graph `G_A`
    has size `≤ 15` (so any `2 × [[6, 0, 4]]` CWS code on `Prism_6 + Prism_6` has `K ≤ 16`). -/
theorem prism6_factor_clique_le_15 (S : List Nat)
    (hLt : ∀ x, x ∈ S → x < 64)
    (hIn : ∀ x, x ∈ S → prism6InAs x = true)
    (hNd : S.Nodup)
    (hClq : ∀ x, x ∈ S → ∀ y, y ∈ S → x ≠ y → prism6InAs (x ^^^ y) = true) :
    S.length ≤ 15 := by
  have hcolNd := map_prism6Color_nodup S hLt hIn hNd hClq
  have hbd : ∀ c, c ∈ S.map prism6Color → c < 15 := by
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨x, hx, rfl⟩
    exact prism6_color_lt15 (hLt x hx) (hIn x hx)
  rw [← List.length_map prism6Color]
  exact list_nodup_colors_le (S.map prism6Color) 15 hbd hcolNd


/-! ## Section 3: `qecc-16-4-stab` (`[[16, 4, 4]]` Witness + All-CSS `[[16, 4, 5]]` Impossibility) -/

def stabCheckWt3Slice (lo hi n : Nat) (gens sRref : List (Nat × Nat)) (sPivs : List Nat) : Bool :=
  allBelow hi fun q1 =>
    (q1 < lo) ||
    allBelow q1 fun q2 => allBelow q2 fun q3 =>
      allBelow 3 fun op1 => allBelow 3 fun op2 => allBelow 3 fun op3 =>
        !(commutesAll gens (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3)) ||
        inStabRref n sRref sPivs (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3)

theorem stabCheckWt3Slice_sound (lo hi n : Nat) (gens sRref : List (Nat × Nat)) (sPivs : List Nat)
    (h : stabCheckWt3Slice lo hi n gens sRref sPivs = true) :
    ∀ q1 q2 q3 op1 op2 op3, lo ≤ q1 → q1 < hi → q2 < q1 → q3 < q2 →
      op1 < 3 → op2 < 3 → op3 < 3 →
      commutesAll gens (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3) = true →
      inStabRref n sRref sPivs (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3) = true := by
  intro q1 q2 q3 op1 op2 op3 hlo hhi hq2 hq3 hop1 hop2 hop3 hc
  have a1 := allBelow_sound hi _ h q1 hhi
  simp only [Bool.or_eq_true, decide_eq_true_eq] at a1
  rcases a1 with hlt | hrest
  · omega
  · have a2 := allBelow_sound q1 _ hrest q2 hq2
    have a3 := allBelow_sound q2 _ a2 q3 hq3
    have a4 := allBelow_sound 3 _ a3 op1 hop1
    have a5 := allBelow_sound 3 _ a4 op2 hop2
    have a6 := allBelow_sound 3 _ a5 op3 hop3
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at a6
    rcases a6 with hnc | hins
    · rw [hc] at hnc; contradiction
    · exact hins

def stab1644_gens : List (Nat × Nat) :=
  [(6868, 42343), (42343, 49075), (20668, 24599), (24599, 12459),
   (18460, 44224), (44224, 58588), (19627, 59298), (59298, 43785),
   (62351, 19332), (19332, 47115), (1786, 35501), (35501, 35927)]

def stab1644_srref : List (Nat × Nat) :=
  [(2305, 16922), (258, 36189), (35076, 14107), (8, 2040),
   (49424, 39971), (51232, 29118), (64, 61099), (16512, 53901),
   (33280, 23965), (52224, 35886), (36864, 28644), (8192, 21716)]

def stab1644_spivs : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13]

theorem stab1644_valid :
    pairwiseCommute stab1644_gens = true ∧
    f2Rank 32 (stab1644_gens.map (fun g => g.1 ||| (g.2 <<< 16))) = 12 ∧
    stab1644_gens.any (fun g => g.1 != 0 && g.2 != 0) = true := by
  refine ⟨by decide, by decide, by decide⟩

def stabCheckWt3Q1Q2 (q1 lo2 hi2 n : Nat) (gens sRref : List (Nat × Nat)) (sPivs : List Nat) : Bool :=
  allBelow hi2 fun q2 =>
    (q2 < lo2) ||
    allBelow q2 fun q3 =>
      allBelow 3 fun op1 => allBelow 3 fun op2 => allBelow 3 fun op3 =>
        !(commutesAll gens (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3)) ||
        inStabRref n sRref sPivs (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3)

theorem stabCheckWt3Q1Q2_sound (q1 lo2 hi2 n : Nat) (gens sRref : List (Nat × Nat)) (sPivs : List Nat)
    (h : stabCheckWt3Q1Q2 q1 lo2 hi2 n gens sRref sPivs = true) :
    ∀ q2 q3 op1 op2 op3, lo2 ≤ q2 → q2 < hi2 → q3 < q2 →
      op1 < 3 → op2 < 3 → op3 < 3 →
      commutesAll gens (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3) = true →
      inStabRref n sRref sPivs (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3) = true := by
  intro q2 q3 op1 op2 op3 hlo hhi hq3 hop1 hop2 hop3 hc
  have a2 := allBelow_sound hi2 _ h q2 hhi
  simp only [Bool.or_eq_true, decide_eq_true_eq] at a2
  rcases a2 with hlt | hrest
  · omega
  · have a3 := allBelow_sound q2 _ hrest q3 hq3
    have a4 := allBelow_sound 3 _ a3 op1 hop1
    have a5 := allBelow_sound 3 _ a4 op2 hop2
    have a6 := allBelow_sound 3 _ a5 op3 hop3
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at a6
    rcases a6 with hnc | hins
    · rw [hc] at hnc; contradiction
    · exact hins

private theorem stab1644_wt3_s0 : stabCheckWt3Slice 0 7 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_s1 : stabCheckWt3Slice 7 9 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q9 : stabCheckWt3Q1Q2 9 0 9 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q10a : stabCheckWt3Q1Q2 10 0 7 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q10b : stabCheckWt3Q1Q2 10 7 10 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q11a : stabCheckWt3Q1Q2 11 0 8 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q11b : stabCheckWt3Q1Q2 11 8 11 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q12a : stabCheckWt3Q1Q2 12 0 9 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q12b : stabCheckWt3Q1Q2 12 9 12 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q13a : stabCheckWt3Q1Q2 13 0 9 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q13b : stabCheckWt3Q1Q2 13 9 13 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q14a : stabCheckWt3Q1Q2 14 0 10 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q14b : stabCheckWt3Q1Q2 14 10 14 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q15a : stabCheckWt3Q1Q2 15 0 9 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q15b : stabCheckWt3Q1Q2 15 9 13 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide
private theorem stab1644_wt3_q15c : stabCheckWt3Q1Q2 15 13 15 16 stab1644_gens stab1644_srref stab1644_spivs = true := by decide

theorem stab1644_exact_d4 :
    (∀ q op, q < 16 → op < 3 →
      commutesAll stab1644_gens (wt1u q op) (wt1v q op) = true →
      inStabRref 16 stab1644_srref stab1644_spivs (wt1u q op) (wt1v q op) = true) ∧
    (∀ q1 q2 op1 op2, q1 < 16 → q2 < q1 → op1 < 3 → op2 < 3 →
      commutesAll stab1644_gens (wt2u q1 q2 op1 op2) (wt2v q1 q2 op1 op2) = true →
      inStabRref 16 stab1644_srref stab1644_spivs (wt2u q1 q2 op1 op2) (wt2v q1 q2 op1 op2) = true) ∧
    (∀ q1 q2 q3 op1 op2 op3, q1 < 16 → q2 < q1 → q3 < q2 → op1 < 3 → op2 < 3 → op3 < 3 →
      commutesAll stab1644_gens (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3) = true →
      inStabRref 16 stab1644_srref stab1644_spivs (wt3u q1 q2 q3 op1 op2 op3) (wt3v q1 q2 q3 op1 op2 op3) = true) ∧
    (commutesAll stab1644_gens 9 16521 = true ∧
     inStabRref 16 stab1644_srref stab1644_spivs 9 16521 = false ∧
     pauliWt 9 16521 = 4) := by
  have h12 := stabCheckWtLt3_sound 16 stab1644_gens stab1644_srref stab1644_spivs (by decide)
  refine ⟨h12.1, h12.2, ?_, by decide, by decide, by decide⟩
  intro q1 q2 q3 op1 op2 op3 hq1 hq2 hq3 hop1 hop2 hop3 hc
  by_cases h7 : q1 < 7
  · exact stabCheckWt3Slice_sound 0 7 16 _ _ _ stab1644_wt3_s0
      q1 q2 q3 op1 op2 op3 (Nat.zero_le q1) h7 hq2 hq3 hop1 hop2 hop3 hc
  · by_cases h9 : q1 < 9
    · exact stabCheckWt3Slice_sound 7 9 16 _ _ _ stab1644_wt3_s1
        q1 q2 q3 op1 op2 op3 (Nat.le_of_not_lt h7) h9 hq2 hq3 hop1 hop2 hop3 hc
    · if h9e : q1 = 9 then
        subst h9e
        exact stabCheckWt3Q1Q2_sound 9 0 9 16 _ _ _ stab1644_wt3_q9
          q2 q3 op1 op2 op3 (Nat.zero_le _) hq2 hq3 hop1 hop2 hop3 hc
      else if h10e : q1 = 10 then
        subst h10e
        by_cases hq2' : q2 < 7
        · exact stabCheckWt3Q1Q2_sound 10 0 7 16 _ _ _ stab1644_wt3_q10a
            q2 q3 op1 op2 op3 (Nat.zero_le _) hq2' hq3 hop1 hop2 hop3 hc
        · exact stabCheckWt3Q1Q2_sound 10 7 10 16 _ _ _ stab1644_wt3_q10b
            q2 q3 op1 op2 op3 (Nat.le_of_not_lt hq2') hq2 hq3 hop1 hop2 hop3 hc
      else if h11e : q1 = 11 then
        subst h11e
        by_cases hq2' : q2 < 8
        · exact stabCheckWt3Q1Q2_sound 11 0 8 16 _ _ _ stab1644_wt3_q11a
            q2 q3 op1 op2 op3 (Nat.zero_le _) hq2' hq3 hop1 hop2 hop3 hc
        · exact stabCheckWt3Q1Q2_sound 11 8 11 16 _ _ _ stab1644_wt3_q11b
            q2 q3 op1 op2 op3 (Nat.le_of_not_lt hq2') hq2 hq3 hop1 hop2 hop3 hc
      else if h12e : q1 = 12 then
        subst h12e
        by_cases hq2' : q2 < 9
        · exact stabCheckWt3Q1Q2_sound 12 0 9 16 _ _ _ stab1644_wt3_q12a
            q2 q3 op1 op2 op3 (Nat.zero_le _) hq2' hq3 hop1 hop2 hop3 hc
        · exact stabCheckWt3Q1Q2_sound 12 9 12 16 _ _ _ stab1644_wt3_q12b
            q2 q3 op1 op2 op3 (Nat.le_of_not_lt hq2') hq2 hq3 hop1 hop2 hop3 hc
      else if h13e : q1 = 13 then
        subst h13e
        by_cases hq2' : q2 < 9
        · exact stabCheckWt3Q1Q2_sound 13 0 9 16 _ _ _ stab1644_wt3_q13a
            q2 q3 op1 op2 op3 (Nat.zero_le _) hq2' hq3 hop1 hop2 hop3 hc
        · exact stabCheckWt3Q1Q2_sound 13 9 13 16 _ _ _ stab1644_wt3_q13b
            q2 q3 op1 op2 op3 (Nat.le_of_not_lt hq2') hq2 hq3 hop1 hop2 hop3 hc
      else if h14e : q1 = 14 then
        subst h14e
        by_cases hq2' : q2 < 10
        · exact stabCheckWt3Q1Q2_sound 14 0 10 16 _ _ _ stab1644_wt3_q14a
            q2 q3 op1 op2 op3 (Nat.zero_le _) hq2' hq3 hop1 hop2 hop3 hc
        · exact stabCheckWt3Q1Q2_sound 14 10 14 16 _ _ _ stab1644_wt3_q14b
            q2 q3 op1 op2 op3 (Nat.le_of_not_lt hq2') hq2 hq3 hop1 hop2 hop3 hc
      else
        have h15e : q1 = 15 := by omega
        subst h15e
        by_cases hq2a : q2 < 9
        · exact stabCheckWt3Q1Q2_sound 15 0 9 16 _ _ _ stab1644_wt3_q15a
            q2 q3 op1 op2 op3 (Nat.zero_le _) hq2a hq3 hop1 hop2 hop3 hc
        · by_cases hq2b : q2 < 13
          · exact stabCheckWt3Q1Q2_sound 15 9 13 16 _ _ _ stab1644_wt3_q15b
              q2 q3 op1 op2 op3 (Nat.le_of_not_lt hq2a) hq2b hq3 hop1 hop2 hop3 hc
          · exact stabCheckWt3Q1Q2_sound 15 13 15 16 _ _ _ stab1644_wt3_q15c
              q2 q3 op1 op2 op3 (Nat.le_of_not_lt hq2b) hq2 hq3 hop1 hop2 hop3 hc

/-- Pure CSS sphere-packing obstruction for `[[16, 4, 5]]`: `min(r_X, r_Z) ≤ 6` gives
    at most `2^6 = 64` syndromes, strictly below `1 + 16 + C(16, 2) = 137`. -/
theorem css_16_4_5_pure_sphere_packing_impossible :
    ∀ rX rZ : Nat, rX + rZ = 12 → min rX rZ ≤ 6 ∧ 1 + 16 + 120 > 2 ^ (min rX rZ) := by
  intro rX rZ hsum
  have hmin : min rX rZ ≤ 6 := by omega
  refine ⟨hmin, ?_⟩
  have hpow : 2 ^ (min rX rZ) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hmin
  omega

/-- Binary Krawtchouk polynomial `K_k(x; 16)` in exact `Int` (O(k) binomial). -/
private def binomNat (n k : Nat) : Nat :=
  if k > n then 0
  else (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1

def kraw2_16 (k x : Nat) : Int :=
  (List.range (k + 1)).foldl (fun acc j =>
    let term : Int := Int.ofNat (binomNat x j * binomNat (16 - x) (k - j))
    if j % 2 == 0 then acc + term else acc - term) 0

private def sumRangeInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => sumRangeInt m f + f m

private def sum1to16 (f : Nat → Int) : Int :=
  sumRangeInt 16 fun i => f (i + 1)

private theorem sum1to16_add (f g : Nat → Int) :
    sum1to16 (fun i => f i + g i) = sum1to16 f + sum1to16 g := by
  unfold sum1to16
  suffices h : ∀ m (a b : Nat → Int), sumRangeInt m (fun i => a i + b i) = sumRangeInt m a + sumRangeInt m b by
    exact h 16 _ _
  intro m a b
  induction m with
  | zero => simp [sumRangeInt]
  | succ k ih => simp only [sumRangeInt, ih]; omega

private theorem sum1to16_mul_left (c : Int) (f : Nat → Int) :
    sum1to16 (fun i => c * f i) = c * sum1to16 f := by
  unfold sum1to16
  suffices h : ∀ m (a : Nat → Int), sumRangeInt m (fun i => c * a i) = c * sumRangeInt m a by
    exact h 16 _
  intro m a
  induction m with
  | zero => simp [sumRangeInt]
  | succ k ih => simp only [sumRangeInt, ih, Int.mul_add]

private theorem sum1to16_swap (F : Nat → Nat → Int) :
    sum1to16 (fun w => sum1to16 (fun j => F w j)) =
    sum1to16 (fun j => sum1to16 (fun w => F w j)) := by
  unfold sum1to16
  suffices h : ∀ n m (G : Nat → Nat → Int),
      sumRangeInt n (fun w => sumRangeInt m (fun j => G w j)) =
      sumRangeInt m (fun j => sumRangeInt n (fun w => G w j)) by
    exact h 16 16 _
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

private theorem sum1to16_nonpos {f g : Nat → Int}
    (hf : ∀ i, 1 ≤ i → i ≤ 16 → f i ≥ 0)
    (hg : ∀ i, 1 ≤ i → i ≤ 16 → g i ≤ 0) :
    sum1to16 (fun i => g i * f i) ≤ 0 := by
  unfold sum1to16
  suffices h : ∀ m, m ≤ 16 → sumRangeInt m (fun i => g (i + 1) * f (i + 1)) ≤ 0 by
    exact h 16 (Nat.le_refl 16)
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

private theorem sum1to16_ge_rhs {f coeff rhs : Nat → Int}
    (hf : ∀ w, 1 ≤ w → w ≤ 16 → f w ≥ rhs w)
    (heq : ∀ w, 1 ≤ w → w ≤ 4 → f w = rhs w)
    (hpos : ∀ w, 5 ≤ w → w ≤ 16 → coeff w ≥ 0) :
    sum1to16 (fun w => coeff w * f w) ≥ sum1to16 (fun w => coeff w * rhs w) := by
  unfold sum1to16
  suffices h : ∀ m, m ≤ 16 →
      sumRangeInt m (fun i => coeff (i + 1) * f (i + 1)) ≥
      sumRangeInt m (fun i => coeff (i + 1) * rhs (i + 1)) by
    exact h 16 (Nat.le_refl 16)
  intro m hm
  induction m with
  | zero => simp [sumRangeInt]
  | succ k ih =>
    simp only [sumRangeInt]
    have ih' := ih (Nat.le_trans (Nat.le_succ k) hm)
    have hterm : coeff (k + 1) * f (k + 1) ≥ coeff (k + 1) * rhs (k + 1) := by
      by_cases hle4 : k + 1 ≤ 4
      · rw [heq (k + 1) (by omega) hle4]; exact Int.le_refl _
      · have h5 : 5 ≤ k + 1 := by omega
        have hc := hpos (k + 1) h5 hm
        have hf' := hf (k + 1) (by omega) hm
        have hdiff : 0 ≤ coeff (k + 1) * (f (k + 1) - rhs (k + 1)) :=
          Int.mul_nonneg hc (by omega)
        have hd : coeff (k + 1) * (f (k + 1) - rhs (k + 1)) =
            coeff (k + 1) * f (k + 1) - coeff (k + 1) * rhs (k + 1) := Int.mul_sub _ _ _
        omega
    omega

/-- Precomputed 16×16 binary Krawtchouk matrix `K_w(j; 16)` (`w, j ∈ 1..16`). -/
private def kraw16Mat : List (List Int) := [
  [14, 12, 10, 8, 6, 4, 2, 0, -2, -4, -6, -8, -10, -12, -14, -16],
  [90, 64, 42, 24, 10, 0, -6, -8, -6, 0, 10, 24, 42, 64, 90, 120],
  [350, 196, 90, 24, -10, -20, -14, 0, 14, 20, 10, -24, -90, -196, -350, -560],
  [910, 364, 78, -36, -50, -20, 14, 28, 14, -20, -50, -36, 78, 364, 910, 1820],
  [1638, 364, -78, -120, -34, 36, 42, 0, -42, -36, 34, 120, 78, -364, -1638, -4368],
  [2002, 0, -286, -88, 66, 64, -14, -56, -14, 64, 66, -88, -286, 0, 2002, 8008],
  [1430, -572, -286, 88, 110, -20, -70, 0, 70, 20, -110, -88, 286, 572, -1430, -11440],
  [0, -858, 0, 198, 0, -90, 0, 70, 0, -90, 0, 198, 0, -858, 0, 12870],
  [-1430, -572, 286, 88, -110, -20, 70, 0, -70, 20, 110, -88, -286, 572, 1430, -11440],
  [-2002, 0, 286, -88, -66, 64, 14, -56, 14, 64, -66, -88, 286, 0, -2002, 8008],
  [-1638, 364, 78, -120, 34, 36, -42, 0, 42, -36, -34, 120, -78, -364, 1638, -4368],
  [-910, 364, -78, -36, 50, -20, -14, 28, -14, -20, 50, -36, -78, 364, -910, 1820],
  [-350, 196, -90, 24, 10, -20, 14, 0, -14, 20, -10, -24, 90, -196, 350, -560],
  [-90, 64, -42, 24, -10, 0, 6, -8, 6, 0, -10, 24, -42, 64, -90, 120],
  [-14, 12, -10, 8, -6, 4, -2, 0, 2, -4, 6, -8, 10, -12, 14, -16],
  [-1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
]

private def get16 (m : List Int) (i : Nat) : Int :=
  match m[i - 1]? with | some v => v | none => 0

private def getKraw16 (w j : Nat) : Int :=
  match kraw16Mat[w - 1]? with
  | some row => get16 row j
  | none => 0

private theorem getKraw16_eq :
    allFinN 16 (fun wi => allFinN 16 fun ji =>
      getKraw16 (wi.val + 1) (ji.val + 1) == kraw2_16 (wi.val + 1) (ji.val + 1)) = true := by
  decide

private theorem getKraw16_val {w j : Nat} (hw1 : 1 ≤ w) (hw2 : w ≤ 16) (hj1 : 1 ≤ j) (hj2 : j ≤ 16) :
    getKraw16 w j = kraw2_16 w j := by
  have h1 := allFinN_sound 16 _ getKraw16_eq ⟨w - 1, by omega⟩
  have h2 := allFinN_sound 16 _ h1 ⟨j - 1, by omega⟩
  have hw' : w - 1 + 1 = w := by omega
  have hj' : j - 1 + 1 = j := by omega
  simp only [hw', hj', beq_iff_eq] at h2
  exact h2

/-- Universal integer Farkas dual soundness theorem for binary CSS `[[16, 4, 5]]` MacWilliams LP.
    Given ANY `(rX, rZ)` and integer dual `(aX, aZ, u, v)` passing `checkCssFarkasDual`,
    NO binary CSS code `(CX, CZ)` with `dim C_X = rX`, `dim C_Z = rZ`, `d_X ≥ 5`, `d_Z ≥ 5` exists! -/
def checkCssFarkasDual (rX rZ : Nat) (aX aZ : Int) (u v : List Int) : Bool :=
  (u.length == 16) && (v.length == 16) &&
  (allFinN 12 fun k => (get16 u (k.val + 5) ≥ 0) && (get16 v (k.val + 5) ≥ 0)) &&
  (allFinN 16 fun ji =>
    let j := ji.val + 1
    let cX := aX + sum1to16 (fun w => get16 v w * getKraw16 w j) - Int.ofNat (2 ^ rZ) * get16 u j
    let cZ := aZ + sum1to16 (fun w => get16 u w * getKraw16 w j) - Int.ofNat (2 ^ rX) * get16 v j
    (cX ≤ 0) && (cZ ≤ 0)) &&
  (Int.ofNat (2 ^ rX - 1) * aX + Int.ofNat (2 ^ rZ - 1) * aZ -
    sum1to16 (fun w => (get16 u w + get16 v w) * Int.ofNat (binomNat 16 w)) > 0)

theorem css_macwilliams_farkas_unsat (rX rZ : Nat) (aX aZ : Int) (u v : List Int)
    (hcert : checkCssFarkasDual rX rZ aX aZ u v = true)
    (CX CZ : Nat → Int)
    (hNonnegX : ∀ w, 1 ≤ w → w ≤ 16 → CX w ≥ 0)
    (hNonnegZ : ∀ w, 1 ≤ w → w ≤ 16 → CZ w ≥ 0)
    (hSumX : sum1to16 CX = Int.ofNat (2 ^ rX - 1))
    (hSumZ : sum1to16 CZ = Int.ofNat (2 ^ rZ - 1))
    (hMacX : ∀ w, 1 ≤ w → w ≤ 16 →
      sum1to16 (fun j => kraw2_16 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w ≥ -Int.ofNat (binomNat 16 w))
    (hMacXeq : ∀ w, 1 ≤ w → w ≤ 4 →
      sum1to16 (fun j => kraw2_16 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w = -Int.ofNat (binomNat 16 w))
    (hMacZ : ∀ w, 1 ≤ w → w ≤ 16 →
      sum1to16 (fun j => kraw2_16 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w ≥ -Int.ofNat (binomNat 16 w))
    (hMacZeq : ∀ w, 1 ≤ w → w ≤ 4 →
      sum1to16 (fun j => kraw2_16 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w = -Int.ofNat (binomNat 16 w)) :
    False := by
  unfold checkCssFarkasDual at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨_, _⟩, huv⟩, hc⟩, hrhs⟩
  have hupos : ∀ w, 5 ≤ w → w ≤ 16 → get16 u w ≥ 0 := by
    intro w hw1 hw2
    have hk := allFinN_sound 12 _ huv ⟨w - 5, by omega⟩
    have hw' : w - 5 + 5 = w := by omega
    simp only [hw', Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.1
  have hvpos : ∀ w, 5 ≤ w → w ≤ 16 → get16 v w ≥ 0 := by
    intro w hw1 hw2
    have hk := allFinN_sound 12 _ huv ⟨w - 5, by omega⟩
    have hw' : w - 5 + 5 = w := by omega
    simp only [hw', Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.2
  have hcX : ∀ j, 1 ≤ j → j ≤ 16 →
      aX + sum1to16 (fun w => get16 v w * kraw2_16 w j) - Int.ofNat (2 ^ rZ) * get16 u j ≤ 0 := by
    intro j hj1 hj2
    have hk := allFinN_sound 16 _ hc ⟨j - 1, by omega⟩
    have hj' : j - 1 + 1 = j := by omega
    simp only [hj', Bool.and_eq_true, decide_eq_true_eq] at hk
    have hkeq : sum1to16 (fun w => get16 v w * getKraw16 w j) =
        sum1to16 (fun w => get16 v w * kraw2_16 w j) := by
      unfold sum1to16
      suffices hs : ∀ m, m ≤ 16 → sumRangeInt m (fun i => get16 v (i + 1) * getKraw16 (i + 1) j) =
          sumRangeInt m (fun i => get16 v (i + 1) * kraw2_16 (i + 1) j) by exact hs 16 (Nat.le_refl 16)
      intro m hm
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRangeInt, ih (Nat.le_trans (Nat.le_succ k) hm),
          getKraw16_val (by omega) hm hj1 hj2]
    rw [← hkeq]; exact hk.1
  have hcZ : ∀ j, 1 ≤ j → j ≤ 16 →
      aZ + sum1to16 (fun w => get16 u w * kraw2_16 w j) - Int.ofNat (2 ^ rX) * get16 v j ≤ 0 := by
    intro j hj1 hj2
    have hk := allFinN_sound 16 _ hc ⟨j - 1, by omega⟩
    have hj' : j - 1 + 1 = j := by omega
    simp only [hj', Bool.and_eq_true, decide_eq_true_eq] at hk
    have hkeq : sum1to16 (fun w => get16 u w * getKraw16 w j) =
        sum1to16 (fun w => get16 u w * kraw2_16 w j) := by
      unfold sum1to16
      suffices hs : ∀ m, m ≤ 16 → sumRangeInt m (fun i => get16 u (i + 1) * getKraw16 (i + 1) j) =
          sumRangeInt m (fun i => get16 u (i + 1) * kraw2_16 (i + 1) j) by exact hs 16 (Nat.le_refl 16)
      intro m hm
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRangeInt, ih (Nat.le_trans (Nat.le_succ k) hm),
          getKraw16_val (by omega) hm hj1 hj2]
    rw [← hkeq]; exact hk.2
  have h1 := sum1to16_nonpos hNonnegX hcX
  have h2 := sum1to16_nonpos hNonnegZ hcZ
  have hlbX := sum1to16_ge_rhs hMacX hMacXeq hupos
  have hlbZ := sum1to16_ge_rhs hMacZ hMacZeq hvpos
  have hIdX : sum1to16 (fun j =>
      (aX + sum1to16 (fun w => get16 v w * kraw2_16 w j) - Int.ofNat (2 ^ rZ) * get16 u j) * CX j) =
      aX * sum1to16 CX +
      sum1to16 (fun w => get16 v w * sum1to16 (fun j => kraw2_16 w j * CX j)) -
      sum1to16 (fun w => get16 u w * (Int.ofNat (2 ^ rZ) * CX w)) := by
    have hsplit1 : sum1to16 (fun j =>
        (aX + sum1to16 (fun w => get16 v w * kraw2_16 w j) - Int.ofNat (2 ^ rZ) * get16 u j) * CX j) =
        sum1to16 (fun j => aX * CX j) +
        sum1to16 (fun j => sum1to16 (fun w => get16 v w * kraw2_16 w j) * CX j) +
        sum1to16 (fun j => -(Int.ofNat (2 ^ rZ) * get16 u j * CX j)) := by
      rw [← sum1to16_add, ← sum1to16_add]
      congr 1; funext j
      rw [Int.sub_mul, Int.add_mul]
      omega
    have hsub1 : sum1to16 (fun j => -(Int.ofNat (2 ^ rZ) * get16 u j * CX j)) =
        -sum1to16 (fun w => get16 u w * (Int.ofNat (2 ^ rZ) * CX w)) := by
      have hfn : (fun j => -(Int.ofNat (2 ^ rZ) * get16 u j * CX j)) =
          (fun w => (-1 : Int) * (get16 u w * (Int.ofNat (2 ^ rZ) * CX w))) := by
        funext j
        have hc : Int.ofNat (2 ^ rZ) * get16 u j = get16 u j * Int.ofNat (2 ^ rZ) := Int.mul_comm _ _
        have hn : (-1 : Int) * (get16 u j * (Int.ofNat (2 ^ rZ) * CX j)) =
            -(get16 u j * (Int.ofNat (2 ^ rZ) * CX j)) := by
          rw [Int.neg_mul, Int.one_mul]
        rw [hn, ← Int.mul_assoc, ← hc]
      rw [hfn, sum1to16_mul_left]; omega
    have hmid1 : sum1to16 (fun j => sum1to16 (fun w => get16 v w * kraw2_16 w j) * CX j) =
        sum1to16 (fun w => get16 v w * sum1to16 (fun j => kraw2_16 w j * CX j)) := by
      have hL : (fun j => sum1to16 (fun w => get16 v w * kraw2_16 w j) * CX j) =
          (fun j => sum1to16 (fun w => get16 v w * (kraw2_16 w j * CX j))) := by
        funext j
        rw [Int.mul_comm _ (CX j), ← sum1to16_mul_left (CX j)]
        congr 1; funext w
        rw [Int.mul_comm (CX j), Int.mul_assoc]
      rw [hL, sum1to16_swap]
      congr 1; funext w
      rw [← sum1to16_mul_left (get16 v w)]
    rw [hsplit1, sum1to16_mul_left, hmid1, hsub1]
    omega
  have hIdZ : sum1to16 (fun j =>
      (aZ + sum1to16 (fun w => get16 u w * kraw2_16 w j) - Int.ofNat (2 ^ rX) * get16 v j) * CZ j) =
      aZ * sum1to16 CZ +
      sum1to16 (fun w => get16 u w * sum1to16 (fun j => kraw2_16 w j * CZ j)) -
      sum1to16 (fun w => get16 v w * (Int.ofNat (2 ^ rX) * CZ w)) := by
    have hsplit2 : sum1to16 (fun j =>
        (aZ + sum1to16 (fun w => get16 u w * kraw2_16 w j) - Int.ofNat (2 ^ rX) * get16 v j) * CZ j) =
        sum1to16 (fun j => aZ * CZ j) +
        sum1to16 (fun j => sum1to16 (fun w => get16 u w * kraw2_16 w j) * CZ j) +
        sum1to16 (fun j => -(Int.ofNat (2 ^ rX) * get16 v j * CZ j)) := by
      rw [← sum1to16_add, ← sum1to16_add]
      congr 1; funext j
      rw [Int.sub_mul, Int.add_mul]
      omega
    have hsub2 : sum1to16 (fun j => -(Int.ofNat (2 ^ rX) * get16 v j * CZ j)) =
        -sum1to16 (fun w => get16 v w * (Int.ofNat (2 ^ rX) * CZ w)) := by
      have hfn : (fun j => -(Int.ofNat (2 ^ rX) * get16 v j * CZ j)) =
          (fun w => (-1 : Int) * (get16 v w * (Int.ofNat (2 ^ rX) * CZ w))) := by
        funext j
        have hc : Int.ofNat (2 ^ rX) * get16 v j = get16 v j * Int.ofNat (2 ^ rX) := Int.mul_comm _ _
        have hn : (-1 : Int) * (get16 v j * (Int.ofNat (2 ^ rX) * CZ j)) =
            -(get16 v j * (Int.ofNat (2 ^ rX) * CZ j)) := by
          rw [Int.neg_mul, Int.one_mul]
        rw [hn, ← Int.mul_assoc, ← hc]
      rw [hfn, sum1to16_mul_left]; omega
    have hmid2 : sum1to16 (fun j => sum1to16 (fun w => get16 u w * kraw2_16 w j) * CZ j) =
        sum1to16 (fun w => get16 u w * sum1to16 (fun j => kraw2_16 w j * CZ j)) := by
      have hL : (fun j => sum1to16 (fun w => get16 u w * kraw2_16 w j) * CZ j) =
          (fun j => sum1to16 (fun w => get16 u w * (kraw2_16 w j * CZ j))) := by
        funext j
        rw [Int.mul_comm _ (CZ j), ← sum1to16_mul_left (CZ j)]
        congr 1; funext w
        rw [Int.mul_comm (CZ j), Int.mul_assoc]
      rw [hL, sum1to16_swap]
      congr 1; funext w
      rw [← sum1to16_mul_left (get16 u w)]
    rw [hsplit2, sum1to16_mul_left, hmid2, hsub2]
    omega
  have hcomb : sum1to16 (fun w => get16 u w * (sum1to16 (fun j => kraw2_16 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w)) +
      sum1to16 (fun w => get16 v w * (sum1to16 (fun j => kraw2_16 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w)) ≥
      sum1to16 (fun w => get16 u w * -Int.ofNat (binomNat 16 w)) +
      sum1to16 (fun w => get16 v w * -Int.ofNat (binomNat 16 w)) := by
    omega
  have hrewU : sum1to16 (fun w => get16 u w * (sum1to16 (fun j => kraw2_16 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w)) =
      sum1to16 (fun w => get16 u w * sum1to16 (fun j => kraw2_16 w j * CZ j)) -
      sum1to16 (fun w => get16 u w * (Int.ofNat (2 ^ rZ) * CX w)) := by
    have hfn : (fun w => get16 u w * (sum1to16 (fun j => kraw2_16 w j * CZ j) - Int.ofNat (2 ^ rZ) * CX w)) =
        (fun w => get16 u w * sum1to16 (fun j => kraw2_16 w j * CZ j) + (-1 : Int) * (get16 u w * (Int.ofNat (2 ^ rZ) * CX w))) := by
      funext w
      rw [Int.mul_sub, Int.neg_mul, Int.one_mul]
      rfl
    rw [hfn, sum1to16_add, sum1to16_mul_left]; omega
  have hrewV : sum1to16 (fun w => get16 v w * (sum1to16 (fun j => kraw2_16 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w)) =
      sum1to16 (fun w => get16 v w * sum1to16 (fun j => kraw2_16 w j * CX j)) -
      sum1to16 (fun w => get16 v w * (Int.ofNat (2 ^ rX) * CZ w)) := by
    have hfn : (fun w => get16 v w * (sum1to16 (fun j => kraw2_16 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w)) =
        (fun w => get16 v w * sum1to16 (fun j => kraw2_16 w j * CX j) + (-1 : Int) * (get16 v w * (Int.ofNat (2 ^ rX) * CZ w))) := by
      funext w
      rw [Int.mul_sub, Int.neg_mul, Int.one_mul]
      rfl
    rw [hfn, sum1to16_add, sum1to16_mul_left]; omega
  have hrhsSum : sum1to16 (fun w => get16 u w * -Int.ofNat (binomNat 16 w)) +
      sum1to16 (fun w => get16 v w * -Int.ofNat (binomNat 16 w)) =
      -sum1to16 (fun w => (get16 u w + get16 v w) * Int.ofNat (binomNat 16 w)) := by
    rw [← sum1to16_add]
    have hfn : (fun w => get16 u w * -Int.ofNat (binomNat 16 w) + get16 v w * -Int.ofNat (binomNat 16 w)) =
        (fun w => (-1 : Int) * ((get16 u w + get16 v w) * Int.ofNat (binomNat 16 w))) := by
      funext w
      rw [Int.add_mul, Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.one_mul]
      omega
    rw [hfn, sum1to16_mul_left]; omega
  rw [hSumX] at hIdX
  rw [hSumZ] at hIdZ
  rw [hrewU, hrewV, hrhsSum] at hcomb
  have hmulcomm1 : aX * Int.ofNat (2 ^ rX - 1) = Int.ofNat (2 ^ rX - 1) * aX := Int.mul_comm _ _
  have hmulcomm2 : aZ * Int.ofNat (2 ^ rZ - 1) = Int.ofNat (2 ^ rZ - 1) * aZ := Int.mul_comm _ _
  omega

private theorem cssCert0 :
    checkCssFarkasDual 0 12 (-1000) (-242)
      [-10, -16, 5, 4, 8, 7, 8, 7, 8, 7, 8, 8, 8, 5, 3, 0]
      [-1000, -1000, -1000, -644, 0, 0, 0, 2, 0, 25, 0, 0, 189, 0, 0, 0] = true := by decide

private theorem cssCert1 :
    checkCssFarkasDual 1 11 (-1000) (-552)
      [-31, -42, 12, 11, 22, 18, 21, 18, 19, 19, 20, 23, 21, 19, 10, 0]
      [-1000, -1000, -1000, -1000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0] = true := by decide

private theorem cssCert2 :
    checkCssFarkasDual 2 10 (-1000) (-442)
      [-4, -65, 13, -4, 12, 10, 8, 10, 8, 7, 13, 7, 15, 6, 0, 0]
      [-1000, -1000, -426, -451, 0, 0, 0, 0, 0, 0, 0, 0, 141, 0, 0, 0] = true := by decide

private theorem cssCert3 :
    checkCssFarkasDual 3 9 (-1000) (-427)
      [-144, -92, -34, -10, 7, 11, 11, 6, 3, 0, 2, 10, 24, 46, 76, 119]
      [-1000, -1000, -336, -174, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0] = true := by decide

private theorem cssCert4 :
    checkCssFarkasDual 4 8 (-1000) (-350)
      [0, -134, 0, -32, 0, 0, 0, 0, 0, 0, 0, 26, 0, 98, 0, 230]
      [-265, -248, -51, -48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = true := by decide

private theorem cssCert5 :
    checkCssFarkasDual 5 7 (-21) (-25)
      [-10, -6, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]
      [0, -6, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] = true := by decide

private theorem cssCert6 :
    checkCssFarkasDual 6 6 (-400) (-150)
      [-45, -25, -10, -4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 70]
      [-160, -96, -32, -16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 80] = true := by decide

/-- Combining `css_macwilliams_farkas_unsat` with `cssCert0..cssCert6`:
    For EVERY `rX ≤ 6` (`rZ = 12 - rX`, and symmetrically `rX ≥ 6`), NO binary CSS
    `[[16, 4, 5]]` weight enumerator `(CX, CZ)` exists — ruling out pure, asymmetric,
    AND degenerate CSS codes! -/
theorem css_16_4_5_all_splits_impossible (rX : Nat) (hrX : rX ≤ 6)
    (CX CZ : Nat → Int)
    (hNonnegX : ∀ w, 1 ≤ w → w ≤ 16 → CX w ≥ 0)
    (hNonnegZ : ∀ w, 1 ≤ w → w ≤ 16 → CZ w ≥ 0)
    (hSumX : sum1to16 CX = Int.ofNat (2 ^ rX - 1))
    (hSumZ : sum1to16 CZ = Int.ofNat (2 ^ (12 - rX) - 1))
    (hMacX : ∀ w, 1 ≤ w → w ≤ 16 →
      sum1to16 (fun j => kraw2_16 w j * CZ j) - Int.ofNat (2 ^ (12 - rX)) * CX w ≥ -Int.ofNat (binomNat 16 w))
    (hMacXeq : ∀ w, 1 ≤ w → w ≤ 4 →
      sum1to16 (fun j => kraw2_16 w j * CZ j) - Int.ofNat (2 ^ (12 - rX)) * CX w = -Int.ofNat (binomNat 16 w))
    (hMacZ : ∀ w, 1 ≤ w → w ≤ 16 →
      sum1to16 (fun j => kraw2_16 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w ≥ -Int.ofNat (binomNat 16 w))
    (hMacZeq : ∀ w, 1 ≤ w → w ≤ 4 →
      sum1to16 (fun j => kraw2_16 w j * CX j) - Int.ofNat (2 ^ rX) * CZ w = -Int.ofNat (binomNat 16 w)) :
    False := by
  match rX with
  | 0 => exact css_macwilliams_farkas_unsat 0 12 (-1000) (-242) _ _ cssCert0 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 1 => exact css_macwilliams_farkas_unsat 1 11 (-1000) (-552) _ _ cssCert1 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 2 => exact css_macwilliams_farkas_unsat 2 10 (-1000) (-442) _ _ cssCert2 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 3 => exact css_macwilliams_farkas_unsat 3 9 (-1000) (-427) _ _ cssCert3 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 4 => exact css_macwilliams_farkas_unsat 4 8 (-1000) (-350) _ _ cssCert4 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 5 => exact css_macwilliams_farkas_unsat 5 7 (-21) (-25) _ _ cssCert5 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | 6 => exact css_macwilliams_farkas_unsat 6 6 (-400) (-150) _ _ cssCert6 CX CZ hNonnegX hNonnegZ hSumX hSumZ hMacX hMacXeq hMacZ hMacZeq
  | k + 7 => omega

end Qua.Wave4QuantumCert
