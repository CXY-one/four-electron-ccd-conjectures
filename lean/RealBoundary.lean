import RealWitnessAlgebra
import RealWitness
import Mathlib.Algebra.MvPolynomial.CommRing

namespace RealWitness
section
variable {K : Type*} [Field K] [CharZero K]

/-- Five original retained rows at reference coefficient zero, in the signed Plücker
basis (12,23,24,13,−14,34). The last equation is the homogeneous Plücker quadric. -/
def BoundaryRows (t a b c d z : K) : Prop :=
  8*a-6*b+4*c+8*d-z=0 ∧ (t-5)*a+4*b+4*z=0 ∧ 4*a+(t+2)*b+2*z=0 ∧
    (t-4)*c+4*d-3*z=0 ∧ 4*c+(t+5)*d+4*z=0 ∧ a*d+b*c=0

private def p (t : K) := t^2-3*t-26
private def q (t : K) := t^2+t-36
private def rdet (t : K) := t^4+38*t^3-105*t^2-534*t-624

theorem boundary_rows_zero {t a b c d z : K} (h : BoundaryRows t a b c d z) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ z=0 := by
  obtain ⟨h0,h1,h2,h3,h4,hq⟩ := h
  have ha : p t*a = (-4*t)*z := by unfold p; linear_combination (t+2)*h1-4*h2
  have hb : p t*b = (26-2*t)*z := by unfold p; linear_combination (t-5)*h2-4*h1
  have hc : q t*c = (3*t+31)*z := by unfold q; linear_combination (t+5)*h3-4*h4
  have hd : q t*d = (4-4*t)*z := by unfold q; linear_combination (t-4)*h4-4*h3
  have hr : rdet t*z=0 := by
    unfold rdet
    simp only [p,q] at ha hb hc hd
    linear_combination -(t^2-3*t-26)*(t^2+t-36)*h0 + 8*(t^2+t-36)*ha -
      6*(t^2+t-36)*hb + 4*(t^2-3*t-26)*hc + 8*(t^2-3*t-26)*hd
  have hJ : (10*t^2+806)*z^2=0 := by
    linear_combination (p t)*(q t)*hq - ((q t)*d)*ha - ((-4*t)*z)*hd -
      ((q t)*c)*hb - ((26-2*t)*z)*hc
  have hz : z=0 := by
    by_contra hn
    have rd := (mul_eq_zero.mp hr).resolve_right hn
    have jd := (mul_eq_zero.mp hJ).resolve_right (pow_ne_zero _ hn)
    have cert : (281000*t+1119950)*(rdet t) +
        (-28100*t^3-1179795*t^2+959550*t+121856352)*(10*t^2+806)=97517370912 := by
      unfold rdet; ring
    rw [rd,jd] at cert
    norm_num at cert
  subst z
  simp only [mul_zero, add_zero, sub_zero] at ha hb hc hd h0 h1 h2 h3 h4
  by_cases hp : p t=0
  · have cert : (-2*t-7)*(p t)+(2*t-1)*(q t)=218 := by unfold p q; ring
    have hqn : q t ≠ 0 := by intro hv; rw [hp,hv] at cert; norm_num at cert
    have hzc := (mul_eq_zero.mp hc).resolve_left hqn
    have hzd := (mul_eq_zero.mp hd).resolve_left hqn
    subst c; subst d
    have hz1 : (3*t+1)*a=0 := by linear_combination 3*h1 + 2*h0
    have zc : (3*t-10)*(3*t+1)-9*p t=224 := by unfold p; ring
    have za : a=0 := by
      have hnew : (224:K)*a=0 := by linear_combination (3*t-10)*hz1 - 9*a*hp - a*zc
      exact (mul_eq_zero.mp hnew).resolve_left (by norm_num)
    subst a
    have zb : b=0 := by linear_combination (1/4:K)*h1
    exact ⟨rfl,zb,rfl,rfl,rfl⟩
  · have hza := (mul_eq_zero.mp ha).resolve_left hp
    have hzb := (mul_eq_zero.mp hb).resolve_left hp
    subst a; subst b
    have hz1 : (t-6)*c = 0 := by linear_combination h3 - (1/2:K)*h0
    have zc : (t+7)*(t-6)-q t = -6 := by unfold q; ring
    have zcc : c=0 := by
      have hnew : (-6:K)*c=0 := by linear_combination (t+7)*hz1 - hc - c*zc
      exact (mul_eq_zero.mp hnew).resolve_left (by norm_num)
    subst c
    have zd : d=0 := by linear_combination (1/4:K)*h3
    exact ⟨rfl,rfl,rfl,zd,rfl⟩

#print axioms boundary_rows_zero

/-- The same boundary statement, with the retained rows computed from the original matrix. -/
theorem homogeneous_projection_has_no_boundary (t a b c d z : K)
    (h : let w : Fin 6 → K := ![0,a,b,c,d,z]
         ∀ i : Fin 5, 2*t*w i.castSucc = ∑ j : Fin 6, ((twiceH i.castSucc j : ℤ) : K)*w j)
    (hquad : a*d+b*c=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ z=0 := by
  apply boundary_rows_zero (t := t)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  rw [show (2 : Fin 5).castSucc = (2 : Fin 6) from rfl] at h2
  rw [show (3 : Fin 5).castSucc = (3 : Fin 6) from rfl] at h3
  rw [show (4 : Fin 5).castSucc = (4 : Fin 6) from rfl] at h4
  rw [show (2 : Fin 6) = Fin.succ (1 : Fin 5) from rfl] at h2
  rw [show (3 : Fin 6) = Fin.succ (Fin.succ (1 : Fin 4)) from rfl] at h3
  rw [show (4 : Fin 6) = Fin.succ (Fin.succ (Fin.succ (1 : Fin 3))) from rfl] at h4
  simp only [Fin.sum_univ_succ, twiceH, Matrix.cons_val_succ, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h2 h3 h4
  norm_num [Fin.sum_univ_succ, twiceH] at h0 h1 h2 h3 h4
  refine ⟨?_,?_,?_,?_,?_,hquad⟩
  · linear_combination h0
  · linear_combination (1/2:K)*h1
  · linear_combination (1/2:K)*h2
  · linear_combination (1/2:K)*h3
  · linear_combination (1/2:K)*h4

#print axioms homogeneous_projection_has_no_boundary

private def combine (x : Fin 5 → K) (w : Fin 6 → K) : Fin 5 ⊕ Fin 6 → K := Sum.elim x w

/-- Common zero locus of every polynomial vanishing on the independently scaled normalized
graph chart. This is the algebraic closure of the parametrized affine bicone. -/
def GraphClosure (x : Fin 5 → K) (w : Fin 6 → K) : Prop :=
  ∀ f : MvPolynomial (Fin 5 ⊕ Fin 6) K,
    (∀ (s t : K) (v : Fin 5 → K), v 0=1 →
      MvPolynomial.eval (combine (fun i => s*v i)
        (fun j => t*(if j.val<5 then v ⟨j.val%5, Nat.mod_lt _ (by decide)⟩
          else v 1*v 4+v 2*v 3))) f=0) → MvPolynomial.eval (combine x w) f=0

private noncomputable def xp (i : Fin 5) : MvPolynomial (Fin 5 ⊕ Fin 6) K := MvPolynomial.X (.inl i)
private noncomputable def wp (i : Fin 6) : MvPolynomial (Fin 5 ⊕ Fin 6) K := MvPolynomial.X (.inr i)

omit [CharZero K] in
private theorem graph_relations {x : Fin 5 → K} {w : Fin 6 → K} (hg : GraphClosure x w) :
    (∀ i j : Fin 5, x i*w j.castSucc=x j*w i.castSucc) ∧
    x 0*w 5=x 1*w 4+x 2*w 3 ∧ w 0*w 5=w 1*w 4+w 2*w 3 := by
  constructor
  · intro i j
    have h := hg (xp i*wp j.castSucc-xp j*wp i.castSucc) (by
      intro s t v _
      simp [xp,wp,combine,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,i.isLt,j.isLt]
      ring)
    simpa [xp,wp,combine,sub_eq_zero] using h
  constructor
  · have h := hg (xp 0*wp 5-(xp 1*wp 4+xp 2*wp 3)) (by
      intro s t v hv
      simp only [xp,wp,MvPolynomial.eval_sub,MvPolynomial.eval_mul,MvPolynomial.eval_add,
        MvPolynomial.eval_X,combine,Sum.elim_inl,Sum.elim_inr]
      change (s*v 0)*(t*(v 1*v 4+v 2*v 3))-((s*v 1)*(t*v 4)+(s*v 2)*(t*v 3))=0
      rw [hv]; ring)
    simpa [xp,wp,combine,sub_eq_zero] using h
  · have h := hg (wp 0*wp 5-(wp 1*wp 4+wp 2*wp 3)) (by
      intro s t v hv
      simp only [wp,MvPolynomial.eval_sub,MvPolynomial.eval_mul,MvPolynomial.eval_add,
        MvPolynomial.eval_X,combine,Sum.elim_inr]
      change (t*v 0)*(t*(v 1*v 4+v 2*v 3))-((t*v 1)*(t*v 4)+(t*v 2)*(t*v 3))=0
      rw [hv]; ring)
    simpa [wp,combine,sub_eq_zero] using h

def retainedH (w : Fin 6 → K) (i : Fin 5) : K :=
  ∑ j : Fin 6, ((twiceH i.castSucc j : ℤ) : K)*w j

/-- A solution of the original rank-one minors on the projective graph always has a
nonzero reference coordinate. Nonzero source and target representatives are explicit. -/
theorem graph_projection_has_no_boundary {x : Fin 5 → K} {w : Fin 6 → K}
    (hx : x ≠ 0) (hw : w ≠ 0) (hg : GraphClosure x w)
    (hm : ∀ i j : Fin 5, retainedH w i*x j=retainedH w j*x i) : w 0 ≠ 0 := by
  obtain ⟨cross,mixed,pl⟩ := graph_relations hg
  have hx' : ∃ k, x k ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨k,hk⟩ := hx'
  by_contra hzero
  by_cases hz : w k.castSucc=0
  · have first (i : Fin 5) : w i.castSucc=0 := by
      have he := cross k i
      rw [hz,mul_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hk
    have h1 : w 1=0 := first 1
    have h2 : w 2=0 := first 2
    have h3 : w 3=0 := first 3
    have h4 : w 4=0 := first 4
    have h5 : w 5 ≠ 0 := by
      intro hf
      apply hw
      funext i
      fin_cases i <;> first | exact hzero | exact h1 | exact h2 | exact h3 | exact h4 | exact hf
    have xzero : x 0=0 := by simpa [h3,h4,h5] using mixed
    have r0 : retainedH w 0=w 5 := by
      norm_num [retainedH,twiceH,Fin.sum_univ_succ,hzero,h1,h2,h3,h4]
      change -(4*w 3)+(-(8*w 4)+w 5)=w 5
      rw [h3,h4]; ring
    have impossible := hm 0 k
    rw [xzero,mul_zero,r0] at impossible
    exact (mul_ne_zero h5 hk) impossible
  · let t := retainedH w k / (2*w k.castSucc)
    have he (i : Fin 5) : 2*t*w i.castSucc = retainedH w i := by
      dsimp [t]
      have hprod : (retainedH w k*w i.castSucc)*x k = (retainedH w i*w k.castSucc)*x k := by
        linear_combination (retainedH w k)*(cross k i) - (w k.castSucc)*(hm i k)
      have hcancel := mul_right_cancel₀ hk hprod
      field_simp [hz]
      linear_combination 2*hcancel
    have eqw : w = ![0,w 1,w 2,w 3,w 4,w 5] := by
      funext i
      fin_cases i <;> first | exact hzero | rfl
    have hq' : w 1*w 4+w 2*w 3=0 := by simpa [hzero] using pl.symm
    have hmat : let v : Fin 6 → K := ![0,w 1,w 2,w 3,w 4,w 5]
                ∀ i : Fin 5, 2*t*v i.castSucc = retainedH v i := by
      change ∀ i : Fin 5, 2*t*(![0,w 1,w 2,w 3,w 4,w 5] : Fin 6 → K) i.castSucc = _
      rw [←eqw]
      exact he
    obtain ⟨h1,h2,h3,h4,h5⟩ := homogeneous_projection_has_no_boundary t _ _ _ _ _ hmat hq'
    apply hw
    funext i
    fin_cases i <;> first | exact hzero | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

#print axioms graph_projection_has_no_boundary

/-- Normalize the Plücker representative and recover the unique energy in the reference
row. The graph equations are exactly the nine real points after this normalization. -/
theorem projected_graph_points_real : ∃ points : Fin 9 → Point ℝ,
    Function.Injective points ∧ (∀ i, IsCCPoint (points i)) ∧
    ∀ (x : Fin 5 → ℂ) (w : Fin 6 → ℂ), x ≠ 0 → w ≠ 0 → GraphClosure x w →
      (∀ i j : Fin 5, retainedH w i*x j=retainedH w j*x i) →
      w 0 ≠ 0 ∧ ∃ i, (⟨retainedH w 0/(2*w 0),w 1/w 0,w 2/w 0,w 3/w 0,
        w 4/w 0,w 5/w 0⟩ : Point ℂ) = complexify (points i) := by
  obtain ⟨points,hinj,hs,hall,_⟩ := symmetric_all_real_nondegenerate
  refine ⟨points,hinj,hs,?_⟩
  intro x w hx hw hg hm
  have hu := graph_projection_has_no_boundary hx hw hg hm
  obtain ⟨cross,_,pl⟩ := graph_relations hg
  have hx0 : x 0 ≠ 0 := by
    intro hz
    apply hx
    funext i
    have h := cross i 0
    change x i * w 0 = x 0 * w i.castSucc at h
    rw [hz,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hu
  refine ⟨hu, (hall _).mp ?_⟩
  let t := retainedH w 0/(2*w 0)
  have he (i : Fin 5) : 2*t*w i.castSucc=retainedH w i := by
    have cr := cross 0 i
    change x 0*w i.castSucc=x i*w 0 at cr
    have prod : (retainedH w 0*w i.castSucc)*x 0=(retainedH w i*w 0)*x 0 := by
      linear_combination (retainedH w 0)*cr-(w 0)*(hm i 0)
    have cancel := mul_right_cancel₀ hx0 prod
    dsimp [t]
    field_simp [hu]
    linear_combination 2*cancel
  have wn : (![1,w 1/w 0,w 2/w 0,w 3/w 0,w 4/w 0,w 5/w 0] : Fin 6 → ℂ) =
      fun j => w j/w 0 := by
    funext j
    fin_cases j <;> first | exact (div_self hu).symm | rfl
  change ProjectedMatrix t (w 1/w 0) (w 2/w 0) (w 3/w 0) (w 4/w 0) (w 5/w 0)
  constructor
  · rw [wn]
    intro i
    simp only [div_eq_mul_inv, ←mul_assoc, ←Finset.sum_mul]
    exact congrArg (fun z => z*(w 0)⁻¹) (he i)
  · field_simp [hu]
    linear_combination (w 0)*pl

#print axioms projected_graph_points_real

/-- Each normalized projected solution itself gives nonzero representatives satisfying
the original graph vanishing ideal and all projection minors. -/
theorem chart_projected_graph {t a b c d z : K} (h : ProjectedMatrix t a b c d z) :
    let x : Fin 5 → K := ![1,a,b,c,d]
    let w : Fin 6 → K := ![1,a,b,c,d,z]
    x ≠ 0 ∧ w ≠ 0 ∧ GraphClosure x w ∧
    (∀ i j : Fin 5, retainedH w i*x j = retainedH w j*x i) := by
  obtain ⟨rows,hq⟩ := h
  let x : Fin 5 → K := ![1,a,b,c,d]
  let w : Fin 6 → K := ![1,a,b,c,d,z]
  change x ≠ 0 ∧ w ≠ 0 ∧ GraphClosure x w ∧ _
  have hx0 : x 0=1 := rfl
  have hw0 : w 0=1 := rfl
  have same (i : Fin 5) : w i.castSucc=x i := by fin_cases i <;> rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro he; have ha := congrFun he 0; change x 0=0 at ha; rw [hx0] at ha; exact one_ne_zero ha
  · intro he; have ha := congrFun he 0; change w 0=0 at ha; rw [hw0] at ha; exact one_ne_zero ha
  · intro f hf
    have hval := hf 1 1 x hx0
    have eqtarget : (fun j : Fin 6 => if j.val<5 then x ⟨j.val%5, Nat.mod_lt _ (by decide)⟩
          else x 1*x 4+x 2*x 3)=w := by
      funext i
      fin_cases i <;> first | rfl | exact hq.symm
    simpa only [one_mul,eqtarget] using hval
  · intro i j
    have rr (k : Fin 5) : 2*t*w k.castSucc=retainedH w k := rows k
    rw [←rr i,←rr j,same i,same j]
    ring

#print axioms chart_projected_graph
end
end RealWitness
