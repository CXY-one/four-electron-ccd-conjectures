import CCDDegrees
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Matrix.Rank

/-! Coordinate version of the flattening incidence for four-electron CCD.
`localPair J` lists the six virtual pairs, in lexicographic order, belonging
to the ordered virtual quadruple J. The formulas hold for every such indexing
map, including the physical case (21 virtual pairs and 35 quadruples).
-/
namespace CCDIncidence
open FourElectronCCD

variable {K : Type*} [Field K] [CharZero K] {b s : Nat}

def localWedge (localPair : Fin s → Pair → Fin b) (u v : Fin b → K) (j : Fin s) : K :=
  FourElectronCCD.wedge (fun k => u (localPair j k)) (fun k => v (localPair j k))

def doubleBlock (A B : Fin 3 → Fin b → K) (localPair : Fin s → Pair → Fin b)
    (j : Fin s) : Pair → Pair → K :=
  fun p k => (![A 0, A 1, A 2, B 2, -B 1, B 0] p) (localPair j k)

theorem exponential_wedge_sum (A B : Fin 3 → Fin b → K) (localPair : Fin s → Pair → Fin b)
    (j : Fin s) : (exponential (doubleBlock A B localPair j)).quad =
      ∑ h : Fin 3, localWedge localPair (A h) (B h) j := by
  rw [(original_quadruple (doubleBlock A B localPair j)).2.2]
  simp [doubleBlock, localWedge, FourElectronCCD.wedge, Fin.sum_univ_succ]
  ring

omit [CharZero K] in
theorem localWedge_basis (localPair : Fin s → Pair → Fin b) (u v : Fin b → K) (j : Fin s) :
    localWedge localPair u v j =
      ∑ p : Fin b, localWedge localPair u (Pi.single p 1) j * v p := by
  classical
  simp [localWedge, FourElectronCCD.wedge, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Pi.single_apply, mul_assoc, mul_ite, ite_mul, Finset.mul_sum]

def flatten (localPair : Fin s → Pair → Fin b) (alpha : Fin s → K) (u : Fin b → K)
    (p : Fin b) : K := ∑ j : Fin s, alpha j * localWedge localPair u (Pi.single p 1) j

theorem exponential_dual_identity (A B : Fin 3 → Fin b → K)
    (localPair : Fin s → Pair → Fin b) (alpha : Fin s → K) :
    (∑ j, alpha j * (exponential (doubleBlock A B localPair j)).quad) =
      ∑ h, ∑ p, flatten localPair alpha (A h) p * B h p := by
  simp_rw [exponential_wedge_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp_rw [localWedge_basis localPair (A h) (B h), Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [flatten, Finset.sum_mul]

theorem exponential_annihilator_iff (A : Fin 3 → Fin b → K)
    (localPair : Fin s → Pair → Fin b) (alpha : Fin s → K) :
    (∀ B : Fin 3 → Fin b → K, (∑ j, alpha j * (exponential (doubleBlock A B localPair j)).quad) = 0)
       ↔ ∀ h p, flatten localPair alpha (A h) p = 0 := by
  classical
  simp_rw [exponential_dual_identity]
  constructor
  · intro hall h p
    specialize hall (fun k q => if k = h ∧ q = p then 1 else 0)
    simpa [mul_ite, ite_and] using hall
  · intro hz B
    simp [hz]

def wedgeMatrix (localPair : Fin s → Pair → Fin b) (A : Fin 3 → Fin b → K) :
    Matrix (Fin s) (Fin 3 × Fin b) K :=
  fun j hp => localWedge localPair (A hp.1) (Pi.single hp.2 1) j

def flattenMatrix (localPair : Fin s → Pair → Fin b) (alpha : Fin s → K) :
    Matrix (Fin b) (Fin b) K := fun p q => flatten localPair alpha (Pi.single q 1) p

omit [CharZero K] in
theorem localWedge_comm (localPair : Fin s → Pair → Fin b) (u v : Fin b → K) (j : Fin s) :
    localWedge localPair u v j = localWedge localPair v u j := by
  unfold localWedge FourElectronCCD.wedge
  ring

omit [CharZero K] in
theorem flatten_matrix_apply (localPair : Fin s → Pair → Fin b) (alpha : Fin s → K) (u : Fin b → K) :
    (flattenMatrix localPair alpha).mulVecLin u = flatten localPair alpha u := by
  funext p
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, flattenMatrix, flatten, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [localWedge_comm localPair u (Pi.single p 1), localWedge_basis localPair (Pi.single p 1) u,
      Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [localWedge_comm localPair (Pi.single p 1) (Pi.single q 1), mul_assoc]

theorem fixed_alpha_incidence (A : Fin 3 → Fin b → K)
    (localPair : Fin s → Pair → Fin b) (alpha : Fin s → K) :
    (∀ B : Fin 3 → Fin b → K, (∑ j, alpha j * (exponential (doubleBlock A B localPair j)).quad) = 0)
       ↔ ∀ h, A h ∈ LinearMap.ker (flattenMatrix localPair alpha).mulVecLin := by
  rw [exponential_annihilator_iff]
  simp only [LinearMap.mem_ker, flatten_matrix_apply, funext_iff, Pi.zero_apply]

omit [CharZero K] in
theorem fixed_alpha_fiber_dimension (localPair : Fin s → Pair → Fin b) (alpha : Fin s → K) :
    Module.finrank K (Fin 3 → LinearMap.ker (flattenMatrix localPair alpha).mulVecLin) =
      3 * (b - (flattenMatrix localPair alpha).rank) := by
  have hr : (flattenMatrix localPair alpha).rank +
      Module.finrank K (LinearMap.ker (flattenMatrix localPair alpha).mulVecLin) = b := by
    simpa [Matrix.rank, Module.finrank_pi] using
      (flattenMatrix localPair alpha).mulVecLin.finrank_range_add_finrank_ker
  have hk : Module.finrank K (LinearMap.ker (flattenMatrix localPair alpha).mulVecLin) =
      b - (flattenMatrix localPair alpha).rank := by omega
  rw [Module.finrank_pi_fintype]
  simp [hk, Nat.nsmul_eq_mul]

theorem original_linear_fiber (localPair : Fin s → Pair → Fin b) (A B : Fin 3 → Fin b → K) :
    (wedgeMatrix localPair A).mulVecLin (fun hp => B hp.1 hp.2) =
      fun j => (exponential (doubleBlock A B localPair j)).quad := by
  funext j
  rw [exponential_wedge_sum]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, wedgeMatrix]
  apply Finset.sum_congr rfl
  intro h _
  exact (localWedge_basis localPair (A h) (B h) j).symm

omit [CharZero K] in
theorem wedge_fiber_rank_nullity (localPair : Fin s → Pair → Fin b) (A : Fin 3 → Fin b → K) :
    (wedgeMatrix localPair A).rank + Module.finrank K (LinearMap.ker (wedgeMatrix localPair A).mulVecLin)
        = 3 * b := by
  simpa [Matrix.rank, Module.finrank_pi, Fintype.card_prod] using
    (wedgeMatrix localPair A).mulVecLin.finrank_range_add_finrank_ker

#print axioms exponential_wedge_sum
#print axioms localWedge_basis
#print axioms exponential_dual_identity
#print axioms exponential_annihilator_iff
#print axioms original_linear_fiber
#print axioms wedge_fiber_rank_nullity
#print axioms localWedge_comm
#print axioms flatten_matrix_apply
#print axioms fixed_alpha_incidence
#print axioms fixed_alpha_fiber_dimension
end CCDIncidence
