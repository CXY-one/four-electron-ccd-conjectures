"""Generate exact integer elimination and tangent certificates for Lean's kernel.

All identities are proved by `ring` or `linear_combination` over arbitrary
characteristic-zero fields. SymPy proposes certificates; Lean verifies them.
"""
from pathlib import Path

import sympy as s


HERE = Path(__file__).resolve().parent
t = s.Symbol('t')
A = s.Matrix([[8,-6,4,8,-1],[t-5,4,0,0,4],[4,t+2,0,0,2],
              [0,0,t-4,4,-3],[0,0,4,t+5,4]])
b = s.Matrix([-2*t,-4,3,-2,-4])
B = -A.adjugate()
R = -A.det(method='domain-ge')
Y = (B*b).applyfunc(s.expand)
F = ((R*Y[4]-Y[0]*Y[3]-Y[1]*Y[2])/2).expand()
names = ['R','Y1','Y2','Y3','Y4','Z']
vars_ = 'a b c d z'.split(); tang = 'va vb vc vd vz'.split()
res = [f'L{i}' for i in range(5)]


def lean(p):
    return str(s.expand(p)).replace('**','^')


def lc(coeffs, hyps):
    return ' + '.join(f'({lean(v)}) * {h}' for v,h in zip(coeffs,hyps) if v!=0)


def emit():
    out=['''import RealPolynomial

/-!
The orthonormal signed Plücker basis is (12,23,24,13,−14,34). On the normalized
chart the six coordinates are (1,a,b,c,d,z), with z=a*d+b*c.
Rows L0,...,L4 are the reference and four singles projections of (tI−H)ψ.
Row zero is multiplied by 2 to use integer coefficients.
-/
namespace RealWitness

section
variable {K : Type*} [Field K] [CharZero K]

/-- Twice the signed symmetric Hamiltonian, in the declared basis. -/
def twiceH : Fin 6 → Fin 6 → ℤ :=
  ![![0,-8,6,-4,-8,1], ![-8,10,-8,0,0,-8], ![6,-8,-4,0,0,-4],
    ![-4,0,0,8,-8,6], ![-8,0,0,-8,-10,-8], ![1,-8,-4,6,-8,0]]

theorem twiceH_symmetric (i j : Fin 6) : twiceH i j = twiceH j i := by
  fin_cases i <;> fin_cases j <;> decide

def L0 (t a b c d z : K) : K := 2*t + 8*a - 6*b + 4*c + 8*d - z
def L1 (t a b c d z : K) : K := (t-5)*a + 4*b + 4*z + 4 + 0*c + 0*d
def L2 (t a b c d z : K) : K := 4*a + (t+2)*b + 2*z - 3 + 0*c + 0*d
def L3 (t a b c d z : K) : K := (t-4)*c + 4*d - 3*z + 2 + 0*a + 0*b
def L4 (t a b c d z : K) : K := 4*c + (t+5)*d + 4*z + 4 + 0*a + 0*b

/-- The normalized Plücker equation and the five original projected rows. -/
def Projected (t a b c d z : K) : Prop :=
  L0 t a b c d z = 0 ∧ L1 t a b c d z = 0 ∧ L2 t a b c d z = 0 ∧
  L3 t a b c d z = 0 ∧ L4 t a b c d z = 0 ∧ z = a*d+b*c

/-- The original projected rows computed directly from the Hamiltonian matrix. -/
def ProjectedMatrix (t a b c d z : K) : Prop :=
  let w : Fin 6 → K := ![1,a,b,c,d,z]
  (∀ i : Fin 5, 2*t*w i.castSucc = ∑ j : Fin 6, ((twiceH i.castSucc j : ℤ) : K)*w j) ∧
    z = a*d + b*c

theorem matrix_iff (t a b c d z : K) : ProjectedMatrix t a b c d z ↔ Projected t a b c d z := by
  simp only [ProjectedMatrix, Projected]
  constructor
  · rintro ⟨h,hq⟩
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
    refine ⟨?_,?_,?_,?_,?_,hq⟩
    · unfold L0; linear_combination h0
    · unfold L1; linear_combination (1/2:K)*h1
    · unfold L2; linear_combination (1/2:K)*h2
    · unfold L3; linear_combination (1/2:K)*h3
    · unfold L4; linear_combination (1/2:K)*h4
  · rintro ⟨h0,h1,h2,h3,h4,hq⟩
    refine ⟨?_,hq⟩
    intro i
    unfold L0 L1 L2 L3 L4 at *
    fin_cases i <;> norm_num [Fin.sum_univ_succ, twiceH]
    · linear_combination h0
    · linear_combination 2*h1
    · linear_combination 2*h2
    · linear_combination 2*h3
    · linear_combination 2*h4
''']
    for n,p in zip(names,[R,*Y]):out.append(f'def {n} (t : K) : K := {lean(p)}\n')
    out.append(f'def Fprime (t : K) : K := {lean(s.diff(F,t))}\n')
    out.append('''theorem constraint_identity (t : K) :
    R t * Z t - Y1 t * Y4 t - Y2 t * Y3 t = 2 * F t := by
  unfold R Z Y1 Y2 Y3 Y4 F; ring
''')
    for n,p in [('R',R),('Fprime',s.diff(F,t))]:
        u,v,g=s.gcdex(F,p,t);assert g==1
        den=s.ilcm(*[s.denom(i) for i in s.Poly(u,t).all_coeffs()+s.Poly(v,t).all_coeffs()]);u,v=s.expand(den*u),s.expand(den*v)
        out.append(f'''theorem {n}_ne_of_root (t : K) (h : F t = 0) : {n} t ≠ 0 := by
  intro h'{n}
  have certificate : ({lean(u)})*F t + ({lean(v)})*{n} t = {den} := by
    unfold F {n}; ring
  rw [h,h'{n}] at certificate
  norm_num at certificate
''')
    out.append('''omit [CharZero K] in
private theorem forward_coordinates {t a b c d z : K}
    (h0 : L0 t a b c d z = 0) (h1 : L1 t a b c d z = 0)
    (h2 : L2 t a b c d z = 0) (h3 : L3 t a b c d z = 0) (h4 : L4 t a b c d z = 0) :
    R t*a=Y1 t ∧ R t*b=Y2 t ∧ R t*c=Y3 t ∧ R t*d=Y4 t ∧ R t*z=Z t := by
  simp only [L0,L1,L2,L3,L4] at h0 h1 h2 h3 h4
  refine ⟨?_,?_,?_,?_,?_⟩
''')
    for i,n in enumerate(names[1:]):out.append(f'  · unfold R {n}; linear_combination {lc(B.row(i),[f"h{j}" for j in range(5)])}\n')
    out.append('''theorem projected_iff {t a b c d z : K} : Projected t a b c d z ↔
    F t = 0 ∧ a=Y1 t/R t ∧ b=Y2 t/R t ∧ c=Y3 t/R t ∧ d=Y4 t/R t ∧ z=Z t/R t := by
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,hq⟩
    obtain ⟨ha,hb,hc,hd,hz⟩ := forward_coordinates h0 h1 h2 h3 h4
    have hf := constraint_identity t
    rw [←ha,←hb,←hc,←hd,←hz,hq] at hf
    have he : F t = 0 := by linear_combination -(1/2:K)*hf
    have hn := R_ne_of_root t he
    refine ⟨he, (eq_div_iff hn).2 ?_,(eq_div_iff hn).2 ?_,(eq_div_iff hn).2 ?_,
      (eq_div_iff hn).2 ?_,(eq_div_iff hn).2 ?_⟩ <;> first | simpa [mul_comm] using ha | simpa [mul_comm] using hb | simpa [mul_comm] using hc | simpa [mul_comm] using hd | simpa [mul_comm] using hz
  · rintro ⟨hf,rfl,rfl,rfl,rfl,rfl⟩
    have hn := R_ne_of_root t hf
    refine ⟨?_,?_,?_,?_,?_,?_⟩
''')
    for i in range(5):out.append(f'    · unfold L{i}; field_simp [hn]; simp only [R,Y1,Y2,Y3,Y4,Z]; ring\n')
    out.append('''    · have identity := constraint_identity t
      rw [hf] at identity
      field_simp [hn]
      linear_combination (R t) * identity

/-- Kernel of the differential, in the augmented coordinates (energy, four singles, double).
The five rows and the Plücker constraint are their exact first-order coefficient equations. -/
def Tangent (t a b c d z h va vb vc vd vz : K) : Prop :=
  2*h + 8*va - 6*vb + 4*vc + 8*vd - vz = 0 ∧
  h*a + (t-5)*va + 4*vb + 4*vz = 0 ∧
  h*b + 4*va + (t+2)*vb + 2*vz = 0 ∧
  h*c + (t-4)*vc + 4*vd - 3*vz = 0 ∧
  h*d + 4*vc + (t+5)*vd + 4*vz = 0 ∧ vz = va*d+a*vd+vb*c+b*vc + 0*z

theorem tangent_zero {t a b c d z h va vb vc vd vz : K}
    (hs : Projected t a b c d z) (ht : Tangent t a b c d z h va vb vc vd vz) :
    h=0 ∧ va=0 ∧ vb=0 ∧ vc=0 ∧ vd=0 ∧ vz=0 := by
  obtain ⟨hf,ha,hb,hc,hd,hz⟩ := projected_iff.mp hs
  have hn := R_ne_of_root t hf
  have hprime := Fprime_ne_of_root t hf
  obtain ⟨k0,k1,k2,k3,k4,kq⟩ := ht
  simp only [zero_mul, add_zero] at kq
  have ha' := (eq_div_iff hn).1 ha
  have hb' := (eq_div_iff hn).1 hb
  have hc' := (eq_div_iff hn).1 hc
  have hd' := (eq_div_iff hn).1 hd
''')
    # Multiplying tangent equations by R, then substituting R*a_i=Y_i.
    tangrows=[]
    coeffs=['ha\'','hb\'','hc\'','hd\'']
    for i in range(5):
        Ai=' + '.join(f'({lean(c0)})*{w}' for c0,w in zip(A.row(i),tang) if c0!=0)
        hi= '2 * R t' if i==0 else f'Y{i} t'
        out.append(f'  have dr{i} : R t * ({Ai}) + h * ({hi}) = 0 := by\n    linear_combination (R t)*k{i}'+(f" - h*{coeffs[i-1]}" if i else '')+'\n')
    # Coefficient formula: R^2 v_i = h*(R Y_i' - R' Y_i).
    for i, name in enumerate(tang):
        m=s.expand(R*s.diff(Y[i],t)-s.diff(R,t)*Y[i]);
        out.append(f'  have d{i} : R t^2 * {name} = h*({lean(m)}) := by\n    simp only [R,Y1,Y2,Y3,Y4] at dr0 dr1 dr2 dr3 dr4 ⊢\n    linear_combination {lc(B.row(i),[f"dr{j}" for j in range(5)])}\n')
    out.append('''  have dq : (R t) * vz = va * Y4 t + Y1 t * vd + vb * Y3 t + Y2 t * vc := by
    linear_combination (R t)*kq + va*hd' + vd*ha' + vb*hc' + vc*hb'
''')
    rp=lean(s.diff(R,t))
    out.append(f'''  have isolation : 2*h*(R t * Fprime t - 2*({rp})*F t) = 0 := by
    simp only [R,Y1,Y2,Y3,Y4,Z,F,Fprime] at d0 d1 d2 d3 d4 dq ⊢
    linear_combination ({lean(R)})^2 * dq - ({lean(R)})*d4 + ({lean(Y[3])})*d0 + ({lean(Y[0])})*d3 + ({lean(Y[2])})*d1 + ({lean(Y[1])})*d2
  rw [hf] at isolation
  have vh : h = 0 := by
    simp [hn,hprime] at isolation
    exact isolation
  rw [vh] at d0 d1 d2 d3 d4
  exact ⟨vh, by simpa [hn] using d0, by simpa [hn] using d1, by simpa [hn] using d2,
    by simpa [hn] using d3, by simpa [hn] using d4⟩

end
end RealWitness
''')
    source='\n'.join(out)
    return source.replace('import RealPolynomial','import RealPolynomial\nimport Mathlib.Data.Matrix.Notation\nimport Mathlib.Algebra.BigOperators.Fin\nimport Mathlib.Tactic.FinCases')


if __name__=='__main__':
    target=HERE.parent/'lean'/'RealWitnessAlgebra.lean'
    target.write_text(emit(),encoding='utf-8')
