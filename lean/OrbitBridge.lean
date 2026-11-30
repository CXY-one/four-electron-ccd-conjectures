import CCDIncidence
import OrbitRanks
import Mathlib.Tactic.FinCases

/-! The seven virtual spin orbitals are numbered 0,...,6. Pairs, triples and
quadruples use increasing lexicographic order. The volume form evaluates to
+1 on (0,1,2,3,4,5,6). `complementQuad k` is the quadruple complement of
triple k. The row/column convention for `flattenMatrix` is the convention
of the action on column vectors. -/
namespace CCDOrbitBridge
open CCDIncidence FourElectronCCD
open CCDOrbitRanks (wedgeSign pairs triples)

set_option maxHeartbeats 0
set_option maxRecDepth 120000

/-- The increasing four-element subsets of the seven physical virtual orbitals. -/
def quads : List (List Nat) := [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 2, 6], [0, 1, 3, 4], [0, 1, 3, 5], [0, 1, 3, 6], [0, 1, 4, 5], [0, 1, 4, 6], [0, 1, 5, 6], [0, 2, 3, 4], [0, 2, 3, 5], [0, 2, 3, 6], [0, 2, 4, 5], [0, 2, 4, 6], [0, 2, 5, 6], [0, 3, 4, 5], [0, 3, 4, 6], [0, 3, 5, 6], [0, 4, 5, 6], [1, 2, 3, 4], [1, 2, 3, 5], [1, 2, 3, 6], [1, 2, 4, 5], [1, 2, 4, 6], [1, 2, 5, 6], [1, 3, 4, 5], [1, 3, 4, 6], [1, 3, 5, 6], [1, 4, 5, 6], [2, 3, 4, 5], [2, 3, 4, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]]

/-- The six local pairs in a given quadruple, expressed in the ambient pair basis. -/
def localPair_eleven (j : Fin 35) (k : Pair) : Fin 21 :=
  (![![0, 1, 2, 6, 7, 11],
     ![0, 1, 3, 6, 8, 12],
     ![0, 1, 4, 6, 9, 13],
     ![0, 1, 5, 6, 10, 14],
     ![0, 2, 3, 7, 8, 15],
     ![0, 2, 4, 7, 9, 16],
     ![0, 2, 5, 7, 10, 17],
     ![0, 3, 4, 8, 9, 18],
     ![0, 3, 5, 8, 10, 19],
     ![0, 4, 5, 9, 10, 20],
     ![1, 2, 3, 11, 12, 15],
     ![1, 2, 4, 11, 13, 16],
     ![1, 2, 5, 11, 14, 17],
     ![1, 3, 4, 12, 13, 18],
     ![1, 3, 5, 12, 14, 19],
     ![1, 4, 5, 13, 14, 20],
     ![2, 3, 4, 15, 16, 18],
     ![2, 3, 5, 15, 17, 19],
     ![2, 4, 5, 16, 17, 20],
     ![3, 4, 5, 18, 19, 20],
     ![6, 7, 8, 11, 12, 15],
     ![6, 7, 9, 11, 13, 16],
     ![6, 7, 10, 11, 14, 17],
     ![6, 8, 9, 12, 13, 18],
     ![6, 8, 10, 12, 14, 19],
     ![6, 9, 10, 13, 14, 20],
     ![7, 8, 9, 15, 16, 18],
     ![7, 8, 10, 15, 17, 19],
     ![7, 9, 10, 16, 17, 20],
     ![8, 9, 10, 18, 19, 20],
     ![11, 12, 13, 15, 16, 18],
     ![11, 12, 14, 15, 17, 19],
     ![11, 13, 14, 16, 17, 20],
     ![12, 13, 14, 18, 19, 20],
     ![15, 16, 17, 18, 19, 20]] : Fin 35 → Fin 6 → Fin 21) j k

/-- The positions of the local pair 01,02,03,12,13,23 inside a quadruple. -/
def localPositions (k : Pair) : List Nat := (![[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]] : Pair → List Nat) k

theorem localPair_eleven_spec : ∀ (j : Fin 35) (k : Pair),
    pairs[(localPair_eleven j k).val]! = (localPositions k).map (fun t => (quads[j.val]!)[t]!) := by
  decide +kernel

/-- Index of the unique complementary quadruple and the orientation of the complement. -/
def complementQuad (k : Fin 35) : Fin 35 := ⟨34-k.val, by omega⟩
def dualSign (k : Fin 35) : ℤ := wedgeSign (triples[k.val]! ++ quads[(complementQuad k).val]!)

theorem complementQuad_spec : ∀ k : Fin 35,
    quads[(complementQuad k).val]! = (List.range 7).filter (fun a => !(triples[k.val]!.contains a)) := by
  decide +kernel

/-- Local coefficient of two basis pair excitations in an increasing quadruple. -/
private def coeff (j : Fin 35) (p q : Fin 21) : ℤ :=
  let a := fun k => if localPair_eleven j k = q then (1 : ℤ) else 0
  let b := fun k => if localPair_eleven j k = p then (1 : ℤ) else 0
  a 0*b 5 - a 1*b 4 + a 2*b 3 + a 3*b 2 - a 4*b 1 + a 5*b 0

private theorem local_entry {K : Type*} [Field K] (j : Fin 35) (p q : Fin 21) :
    localWedge localPair_eleven (Pi.single q (1 : K)) (Pi.single p 1) j = (coeff j p q : K) := by
  simp [localWedge, coeff, wedge, Pi.single_apply, apply_ite Int.cast, eq_comm]

/-- Entrywise identity of the two orientation conventions for all virtual pairs and triples.
Both sides are small integers. Checking the structure constants is independent of the field. -/
theorem basis_orientation : ∀ (k : Fin 35) (p q : Fin 21),
    dualSign k * coeff (complementQuad k) p q =
      wedgeSign (triples[k.val]! ++ pairs[p.val]! ++ pairs[q.val]!) := by
  decide +kernel

/-- Coordinates of vol(tau ∧ ·) for an arbitrary trivector with coefficients c. -/
def volumeDual {K : Type*} [Field K] (c : Fin 35 → K) (j : Fin 35) : K :=
  ∑ k, c k * dualSign k * (if j = complementQuad k then 1 else 0)

/-- The exterior pairing of this same trivector against basis pairs. -/
def exteriorFlatten {K : Type*} [Field K] (c : Fin 35 → K) : Matrix (Fin 21) (Fin 21) K :=
  fun p q => ∑ k, c k * wedgeSign (triples[k.val]! ++ pairs[p.val]! ++ pairs[q.val]!)

theorem matrix_bridge {K : Type*} [Field K] (c : Fin 35 → K) :
    flattenMatrix localPair_eleven (volumeDual c) = exteriorFlatten c := by
  ext p q
  simp only [flattenMatrix, CCDIncidence.flatten, volumeDual, exteriorFlatten, local_entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← basis_orientation k p q, Int.cast_mul]
  simp [mul_ite, ite_mul, mul_assoc]

/-- The input format of the nine orbit certificates is a sum of basis trivectors. -/
def basisAlpha {K : Type*} [Field K] (k : Fin 35) (j : Fin 35) : K :=
  (if j = complementQuad k then dualSign k else 0 : ℤ)

def listAlpha {K : Type*} [Field K] (ks : List (Fin 35)) (j : Fin 35) : K :=
  (ks.map (fun k => basisAlpha k j)).sum

/-- Bridge from the actual sparse integer format of `CCDOrbitRanks.flatten`, extended to K. -/
theorem sparse_matrix_bridge {K : Type*} [Field K] [CharZero K] (ks : List (Fin 35)) :
    flattenMatrix localPair_eleven (listAlpha ks) =
      (CCDOrbitRanks.flatten (ks.map (fun k => triples[k.val]!))).map (Rat.castHom K) := by
  ext p q
  induction ks with
  | nil => simp [flattenMatrix, CCDIncidence.flatten, listAlpha, CCDOrbitRanks.flatten, Matrix.map_apply]
  | cons k ks ih =>
    change (∑ j, (basisAlpha k j + listAlpha ks j) * localWedge localPair_eleven (Pi.single q 1) (Pi.single p 1) j) = _
    simp_rw [add_mul, Finset.sum_add_distrib]
    change _ + flattenMatrix localPair_eleven (listAlpha ks) p q = _
    rw [ih]
    simp [CCDOrbitRanks.flatten, Matrix.map_apply, basisAlpha, local_entry, apply_ite Int.cast, ite_mul,
      ← Int.cast_mul, basis_orientation k p q]

/-- Orbit II through X, with each sparse basis index pointing to `CCDOrbitRanks.triples`. -/
def orbitIndices : Fin 9 → List (Fin 35) := ![[0], [0, 9], [1, 6, 17], [0, 31], [0, 9, 14], [2, 7, 11, 15], [5, 22, 4], [2, 26, 8, 21], [0, 31, 11, 23, 30]]

def orbitRank : Fin 9 → Nat := ![6,10,12,12,15,15,16,18,21]

theorem physical_ranks {K : Type*} [Field K] [CharZero K] (i : Fin 9) :
    (flattenMatrix localPair_eleven (listAlpha (orbitIndices i) (K := K))).rank = orbitRank i := by
  rw [sparse_matrix_bridge]
  fin_cases i
  · exact CCDOrbitRanks.flatten2_rank_map (Rat.castHom K)
  · exact CCDOrbitRanks.flatten3_rank_map (Rat.castHom K)
  · exact CCDOrbitRanks.flatten4_rank_map (Rat.castHom K)
  · exact CCDOrbitRanks.flatten5_rank_map (Rat.castHom K)
  · exact CCDOrbitRanks.flatten6_rank_map (Rat.castHom K)
  · exact CCDOrbitRanks.flatten7_rank_map (Rat.castHom K)
  · exact CCDOrbitRanks.flatten8_rank_map (Rat.castHom K)
  · exact CCDOrbitRanks.flatten9_rank_map (Rat.castHom K)
  · exact CCDOrbitRanks.flatten10_rank_map (Rat.castHom K)

/-- In the sparse orbit format, the original CCD amplitude constraints have the expected kernel. -/
theorem original_annihilator {K : Type*} [Field K] [CharZero K] (ks : List (Fin 35))
    (A : Fin 3 → Fin 21 → K) :
    (∀ B : Fin 3 → Fin 21 → K, (∑ j, listAlpha ks j *
      (exponential (doubleBlock A B localPair_eleven j)).quad) = 0) ↔
    ∀ h, A h ∈ LinearMap.ker
      ((CCDOrbitRanks.flatten (ks.map (fun k => triples[k.val]!))).map (Rat.castHom K)).mulVecLin := by
  rw [fixed_alpha_incidence, sparse_matrix_bridge]

theorem original_fiber_dimensions {K : Type*} [Field K] [CharZero K] (i : Fin 9) :
    Module.finrank K (Fin 3 → LinearMap.ker
      (flattenMatrix localPair_eleven (listAlpha (orbitIndices i) (K := K))).mulVecLin) =
      3 * (21 - orbitRank i) := by rw [fixed_alpha_fiber_dimension, physical_ranks]

#print axioms localPair_eleven_spec
#print axioms complementQuad_spec
#print axioms basis_orientation
#print axioms matrix_bridge
#print axioms sparse_matrix_bridge
#print axioms physical_ranks
#print axioms original_annihilator
#print axioms original_fiber_dimensions
end CCDOrbitBridge
