import RealPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose

namespace RealWitness

noncomputable section

/-- Rational endpoints of the nine sign-changing intervals, in increasing order. -/
def lower : Fin 9 → ℝ := ![-33/2, -68/5, -94/11, -16/3, -2/7, -1/22, 53/9, 28/3, 454/35]
def upper : Fin 9 → ℝ := ![-214/13, -95/7, -17/2, -69/13, -1/4, 0, 59/10, 187/20, 13]

private theorem isolated (i : Fin 9) : ∃ x ∈ Set.Ioo (lower i) (upper i), F x = 0 := by
  have hf : Continuous (F (K := ℝ)) := by unfold F; fun_prop
  have hab : lower i ≤ upper i := by fin_cases i <;> norm_num [lower, upper, Matrix.cons_val]
  have hs : (F (lower i) < 0 ∧ 0 < F (upper i)) ∨ (F (upper i) < 0 ∧ 0 < F (lower i)) := by
    fin_cases i <;> norm_num [F, lower, upper, Matrix.cons_val]
  rcases hs with hs | hs
  · exact intermediate_value_Ioo hab hf.continuousOn hs
  · exact intermediate_value_Ioo' hab hf.continuousOn hs

private def energyPoly : Polynomial ℂ :=
  let X := Polynomial.X (R := ℂ)
  X^9 + 16*X^8 - 296*X^7 - 4589*X^6 + 24776*X^5 + 360666*X^4 -
  515036*X^3 - 7456845*X^2 - 2206789*X - 56688

private theorem eval_energyPoly (z : ℂ) : energyPoly.eval z = F z := by
  simp [energyPoly, F, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow]

private theorem energyPoly_nonzero : energyPoly ≠ 0 := by
  intro h
  have hv := eval_energyPoly 0
  rw [h] at hv
  norm_num [F] at hv

private theorem energyPoly_degree : energyPoly.natDegree ≤ 9 := by
  unfold energyPoly
  dsimp only
  compute_degree!

/-- Every complex root is represented by exactly one of the nine disjoint rational intervals. -/
theorem nineRealRoots_isolated : ∃ r : Fin 9 → ℝ, Function.Injective r ∧
    (∀ i, r i ∈ Set.Ioo (lower i) (upper i) ∧ F (r i) = 0) ∧
    (∀ z : ℂ, F z = 0 ↔ ∃ i, z = (r i : ℂ)) := by
  classical
  choose r hi hF using isolated
  have sep (i : Fin 8) : upper i.castSucc ≤ lower i.succ := by
    fin_cases i <;> norm_num [lower, upper, Matrix.cons_val, Fin.castSucc, Fin.castAdd,
      Fin.castLE, Fin.succ]
  have incr : StrictMono r := Fin.strictMono_iff_lt_succ.mpr fun i =>
    lt_trans (lt_of_lt_of_le (hi i.castSucc).2 (sep i)) (hi i.succ).1
  have cF (i : Fin 9) : F (r i : ℂ) = 0 := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) (hF i)
    simpa [F] using h
  let c : Fin 9 → ℂ := fun i => (r i : ℂ)
  have inj : Function.Injective c := fun i j hc => incr.injective (Complex.ofReal_injective hc)
  let S := Finset.univ.image c
  have sub : S ⊆ energyPoly.roots.toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots energyPoly_nonzero).mpr
    change energyPoly.eval (c i) = 0
    rw [eval_energyPoly]
    exact cF i
  have cardS : S.card = 9 := by simp [S, Finset.card_image_of_injective _ inj]
  have eqS : S = energyPoly.roots.toFinset := Finset.eq_of_subset_of_card_le sub (by
    rw [cardS]
    exact energyPoly.roots.toFinset_card_le.trans ((Polynomial.card_roots' _).trans energyPoly_degree))
  refine ⟨r, incr.injective, fun i => ⟨hi i, hF i⟩, ?_⟩
  intro z
  constructor
  · intro hz
    have hr : z ∈ energyPoly.roots.toFinset := by
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots energyPoly_nonzero).mpr
      exact (eval_energyPoly z).trans hz
    rw [← eqS] at hr
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hr
    exact ⟨i, he.symm⟩
  · rintro ⟨i, rfl⟩
    exact cF i

theorem nineRealRoots : ∃ r : Fin 9 → ℝ, Function.Injective r ∧
    (∀ i, F (r i) = 0) ∧ (∀ z : ℂ, F z = 0 ↔ ∃ i, z = (r i : ℂ)) := by
  obtain ⟨r, h₁, h₂, h₃⟩ := nineRealRoots_isolated
  exact ⟨r, h₁, fun i => (h₂ i).2, h₃⟩

#print axioms nineRealRoots_isolated
#print axioms nineRealRoots

end
end RealWitness
