import RealWitnessAlgebra
import RealRoots

/-! A totally real symmetric instance of the normalized projected CCS equations on Gr(2,4). -/

namespace RealWitness

structure Point (K : Type*) where
  energy : K
  a : K
  b : K
  c : K
  d : K
  z : K

/-- Shift the energy and all five independent coordinates along a vector, before
imposing any equations. The reference coordinate stays equal to one. -/
def shift {K : Type*} [Field K] (p v : Point K) (s : K) : Point K :=
  ⟨p.energy+s*v.energy,p.a+s*v.a,p.b+s*v.b,p.c+s*v.c,p.d+s*v.d,p.z+s*v.z⟩

def residual {K : Type*} [Field K] (p : Point K) : Fin 6 → K :=
  ![L0 p.energy p.a p.b p.c p.d p.z, L1 p.energy p.a p.b p.c p.d p.z,
    L2 p.energy p.a p.b p.c p.d p.z, L3 p.energy p.a p.b p.c p.d p.z,
    L4 p.energy p.a p.b p.c p.d p.z, p.z - (p.a*p.d+p.b*p.c)]

/-- Vanishing of the directional derivative of all six original residuals.
Each residual is quadratic, so its linear coefficient is recovered by the odd
part along the line. The next lemma checks the linearity of that odd part. -/
def InJacobianKernel {K : Type*} [Field K] (p v : Point K) : Prop :=
  ∀ i, residual (shift p v 1) i - residual (shift p v (-1)) i = 0

theorem odd_residual_is_linear {K : Type*} [Field K] (p v : Point K) (s : K) (i : Fin 6) :
    residual (shift p v s) i - residual (shift p v (-s)) i =
      s*(residual (shift p v 1) i - residual (shift p v (-1)) i) := by
  fin_cases i <;> simp [residual,shift,L0,L1,L2,L3,L4] <;> ring

theorem tangent_iff_kernel {K : Type*} [Field K] [CharZero K] (p v : Point K) :
    Tangent p.energy p.a p.b p.c p.d p.z v.energy v.a v.b v.c v.d v.z ↔
      InJacobianKernel p v := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩ i
    fin_cases i <;> simp [residual,shift,L0,L1,L2,L3,L4]
    · linear_combination 2*h0
    · linear_combination 2*h1
    · linear_combination 2*h2
    · linear_combination 2*h3
    · linear_combination 2*h4
    · linear_combination 2*h5
  · intro h
    have h0 := h (0 : Fin 6)
    have h1 := h (1 : Fin 6)
    have h2 := h (Fin.succ (1 : Fin 5))
    have h3 := h (Fin.succ (Fin.succ (1 : Fin 4)))
    have h4 := h (Fin.succ (Fin.succ (Fin.succ (1 : Fin 3))))
    have h5 := h (Fin.succ (Fin.succ (Fin.succ (Fin.succ (1 : Fin 2)))))
    simp only [residual,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_one,
      shift,L0,L1,L2,L3,L4] at h0 h1 h2 h3 h4 h5
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · linear_combination (1/2:K)*h0
    · linear_combination (1/2:K)*h1
    · linear_combination (1/2:K)*h2
    · linear_combination (1/2:K)*h3
    · linear_combination (1/2:K)*h4
    · linear_combination (1/2:K)*h5

def complexify (p : Point ℝ) : Point ℂ :=
  ⟨p.energy,p.a,p.b,p.c,p.d,p.z⟩

def IsCCPoint {K : Type*} [Field K] (p : Point K) : Prop :=
  ProjectedMatrix p.energy p.a p.b p.c p.d p.z

def chartPoint {K : Type*} [Field K] (t : K) : Point K :=
  ⟨t,Y1 t/R t,Y2 t/R t,Y3 t/R t,Y4 t/R t,Z t/R t⟩

theorem point_iff {K : Type*} [Field K] [CharZero K] (p : Point K) :
    IsCCPoint p ↔ F p.energy = 0 ∧ p = chartPoint p.energy := by
  rcases p with ⟨t,a,b,c,d,z⟩
  simp only [IsCCPoint, chartPoint, matrix_iff, projected_iff, Point.mk.injEq,
    true_and]

theorem jacobian_kernel_trivial {K : Type*} [Field K] [CharZero K]
    (p v : Point K) (hp : IsCCPoint p) (hv : InJacobianKernel p v) :
    v = ⟨0,0,0,0,0,0⟩ := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := tangent_zero ((matrix_iff _ _ _ _ _ _).1 hp)
    ((tangent_iff_kernel p v).2 hv)
  cases v
  simp_all

theorem chartPoint_complexify (t : ℝ) : complexify (chartPoint t) = chartPoint (t : ℂ) := by
  simp [complexify, chartPoint, R, Y1,Y2,Y3,Y4,Z]

/-- All normalized complex projected CC points are the nine distinct real points displayed
by this finite indexing. At each point the augmented Jacobian has trivial kernel. -/
theorem symmetric_all_real_nondegenerate :
    ∃ points : Fin 9 → Point ℝ, Function.Injective points ∧
      (∀ i, IsCCPoint (points i)) ∧
      (∀ p : Point ℂ, IsCCPoint p ↔ ∃ i, p = complexify (points i)) ∧
      (∀ (p : Point ℂ), IsCCPoint p → ∀ h va vb vc vd vz : ℂ,
        Tangent p.energy p.a p.b p.c p.d p.z h va vb vc vd vz →
        h=0 ∧ va=0 ∧ vb=0 ∧ vc=0 ∧ vd=0 ∧ vz=0) := by
  obtain ⟨roots,hi,hreal,hall⟩ := nineRealRoots
  let points : Fin 9 → Point ℝ := fun i => chartPoint (roots i)
  refine ⟨points, ?_, ?_, ?_, ?_⟩
  · intro i j eq
    exact hi (congrArg Point.energy eq)
  · intro i
    exact (point_iff _).2 ⟨hreal i, rfl⟩
  · intro p
    constructor
    · intro hp
      obtain ⟨hf,hp'⟩ := (point_iff _).1 hp
      obtain ⟨i,he⟩ := (hall p.energy).1 hf
      exact ⟨i, hp'.trans ((congrArg chartPoint he).trans (chartPoint_complexify _).symm)⟩
    · rintro ⟨i,rfl⟩
      change IsCCPoint (complexify (chartPoint (roots i)))
      rw [chartPoint_complexify]
      exact (point_iff _).2 ⟨(hall _).2 ⟨i,rfl⟩,rfl⟩
  · intro p hp h va vb vc vd vz ht
    exact tangent_zero ((matrix_iff _ _ _ _ _ _).1 hp) ht

#print axioms twiceH_symmetric
#print axioms matrix_iff
#print axioms projected_iff
#print axioms tangent_zero
#print axioms jacobian_kernel_trivial
#print axioms symmetric_all_real_nondegenerate

end RealWitness

