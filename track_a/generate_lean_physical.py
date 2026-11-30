"""Generate the physical two-pair witness using the same checked Cramer identities.

Both model-specific Hamiltonian rows and tangent rows are derived from one
specified integer matrix. Every emitted certificate is checked by Lean 4.
"""
from pathlib import Path

import sympy as s

import generate_lean_witness as w


def main():
    t=w.t
    H=s.Matrix([[0,-3,4,-4,-1,0],[-3,7,2,4,0,-1],[4,2,-5,0,4,-4],
                [-4,4,0,7,2,4],[-1,0,4,2,3,-3],[0,-1,-4,4,-3,0]])
    K=t*s.eye(5)-H[:5,:5]; g=H[:5,5]
    w.A=K[:,1:].row_join(-g);w.b=-K[:,0];w.R=w.A.det(method='domain-ge')
    w.B=w.A.adjugate();w.Y=(w.B*w.b).applyfunc(s.expand)
    w.F=(w.R*w.Y[4]-w.Y[0]*w.Y[3]-w.Y[1]*w.Y[2]).expand()
    txt=w.emit().replace('RealPolynomial','PhysicalPolynomial').replace('RealWitness','PhysicalCCD')
    txt=txt.replace('The orthonormal signed Plücker basis is (12,23,24,13,−14,34). On the normalized','The seniority-zero determinant basis is (12,23,24,13,14,34). On the normalized')
    txt=txt.replace('four singles projections','four pair-transfer projections').replace('Row zero is multiplied by 2 to use integer coefficients.','All six-by-six Hamiltonian entries are integers.')
    txt=txt.replace('Twice the signed symmetric Hamiltonian, in the declared basis.','Physical pair-transfer Hamiltonian, in the declared determinant basis.').replace('twiceH','hamiltonian')
    hl='!['+', '.join('!['+','.join(str(int(v)) for v in row)+']' for row in H.tolist())+']'
    a=txt.index('  ![![0,');b=txt.index('\n\ntheorem',a);txt=txt[:a]+'  '+hl+txt[b:]
    variables=s.symbols('a b c d z'); vv=s.symbols('va vb vc vd vz');dot=s.Symbol('h')
    L=w.A*s.Matrix(variables)-w.b
    for i in range(5):
        # Include each formal parameter in the syntactic body to match the row interface.
        raw=L[i].expand(); expr=w.lean(raw)+' '+ ' '.join('+ 0*'+str(x) for x in variables if x not in raw.free_symbols)
        a=txt.index(f'def L{i} '); b=txt.index('\n',a)
        txt=txt[:a]+f'def L{i} (t a b c d z : K) : K := {expr}'+txt[b:]
    txt=txt.replace('2*t*w','t*w').replace('linear_combination (1/2:K)*h','linear_combination h').replace('linear_combination 2*h','linear_combination h')
    txt=txt.replace('= 2 * F t','= F t').replace('linear_combination -(1/2:K)*hf','linear_combination -hf')
    a=txt.index('  2*h +');b=txt.index('\n\ntheorem tangent_zero',a)
    dL=(w.A*s.Matrix(vv)+(w.A.diff(t)*s.Matrix(variables)-w.b.diff(t))*dot)
    txt=txt[:a]+'  '+' ∧\n  '.join(w.lean(p)+' = 0' for p in dL)+' ∧ vz = va*d+a*vd+vb*c+b*vc + 0*z'+txt[b:]
    txt=txt.replace('h * (2 * R t)','h * (R t)').replace('isolation : 2*h*','isolation : h*')
    a=txt.index('theorem matrix_iff');txt=txt[:a]+EXCITATION+txt[a:]
    txt=txt.replace('theorem matrix_iff','omit [CharZero K] in\ntheorem matrix_iff').replace('theorem constraint_identity','omit [CharZero K] in\ntheorem constraint_identity')
    for i in range(5):
        old=f'    · unfold L{i}; field_simp [hn]; simp only [R,Y1,Y2,Y3,Y4,Z]; ring'
        new=f'''    · apply (mul_left_cancel₀ hn : R t * _ = R t * _ → _)
      have h1 := div_mul_cancel₀ (Y1 t) hn
      have h2 := div_mul_cancel₀ (Y2 t) hn
      have h3 := div_mul_cancel₀ (Y3 t) hn
      have h4 := div_mul_cancel₀ (Y4 t) hn
      have h5 := div_mul_cancel₀ (Z t) hn
      unfold L{i}
      have iden : {w.lc(w.A.row(i),['Y1 t','Y2 t','Y3 t','Y4 t','Z t'])} = ({w.lean(w.b[i])})*R t := by
        simp only [R,Y1,Y2,Y3,Y4,Z]; ring
      linear_combination iden + {w.lc(w.A.row(i),[f'h{j}' for j in range(1,6)])}'''
        txt=txt.replace(old,new)
    txt=txt.replace('import PhysicalPolynomial','import PhysicalRoots')
    txt=txt.replace('end\nend PhysicalCCD',CLOSURE+'\n'+boundary()+'\nend\n'+MAIN+'\nend PhysicalCCD')
    target=Path(__file__).resolve().parent.parent/'lean'/'PhysicalCCD.lean';target.write_text(txt,encoding='utf8')


def boundary():
    t=w.t
    vars_=s.symbols('a b c d z'); v=s.Matrix(vars_)
    P=w.A[1:,:4]; C=P.adjugate(); minor=P.det(method='domain-ge')
    nums=(-C*w.A[1:,4]).applyfunc(s.expand)
    N=(nums[0]*nums[3]+nums[1]*nums[2]).expand()
    lines=['''/-- Finite-energy homogeneous projected equations at reference coefficient zero. -/
def Boundary (t a b c d z : K) : Prop :=
  '''+' ∧\n  '.join(w.lean(x)+'=0' for x in [*w.A*v,vars_[0]*vars_[3]+vars_[1]*vars_[2]])+'\n',
           'theorem physical_homogeneous_boundary_zero {t a b c d z : K} (h : Boundary t a b c d z) :\n    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ z=0 := by\n  obtain ⟨h0,h1,h2,h3,h4,hq⟩ := h\n']
    for i,x in enumerate(vars_):
        lines.append(f'  have d{i} : R t*{x}=0 := by\n    unfold R; linear_combination {w.lc(w.B.row(i),[f"h{j}" for j in range(5)])}\n')
    lines.append('  by_cases hr : R t = 0\n  ·\n')
    for i,x in enumerate(vars_[:4]):
        lines.append(f'    have k{i} : ({w.lean(minor)})*{x}=({w.lean(nums[i])})*z := by\n      linear_combination {w.lc(C.row(i),[f"h{j}" for j in range(1,5)])}\n')
    lines.append(f'''    have kn : ({w.lean(N)})*z^2=0 := by
      linear_combination ({w.lean(minor)})^2*hq - ({w.lean(minor)})*d*k0 - ({w.lean(nums[0])})*z*k3 - ({w.lean(minor)})*c*k1 - ({w.lean(nums[1])})*z*k2
''')
    for tag,p in [('m',minor),('n',N)]:
        u,vv,g=s.gcdex(w.R,p,t);assert g==1
        den=s.ilcm(*[s.denom(i) for i in s.Poly(u,t).all_coeffs()+s.Poly(vv,t).all_coeffs()]);u,vv=s.expand(den*u),s.expand(den*vv)
        lines.append(f'''    have {tag}nz : ({w.lean(p)} : K) ≠ 0 := by
      intro hh
      have cert : ({w.lean(u)})*R t + ({w.lean(vv)})*({w.lean(p)}) = {den} := by unfold R; ring
      rw [hr,hh] at cert
      norm_num at cert
''')
    lines.append('''    have hz2 : z^2=0 := (mul_eq_zero.mp kn).resolve_left nnz
    have hz : z=0 := by simpa using hz2
    exact ⟨by simpa [mnz,hz] using k0,by simpa [mnz,hz] using k1,
      by simpa [mnz,hz] using k2,by simpa [mnz,hz] using k3,hz⟩
  · exact ⟨by simpa [hr] using d0,by simpa [hr] using d1,by simpa [hr] using d2,
      by simpa [hr] using d3,by simpa [hr] using d4⟩
#print axioms physical_homogeneous_boundary_zero
''');return ''.join(lines)


EXCITATION='''/-- Actions on the reference, the four possible single pair transfers, and the
unique double pair transfer. Factors from independent transfers commute. -/
def pairExcite (a b c d : K) (u : Fin 6 → K) : Fin 6 → K :=
  ![0, a*u 0,b*u 0,c*u 0,d*u 0,a*u 4+b*u 3+c*u 2+d*u 1]

def refVector : Fin 6 → K := ![1,0,0,0,0,0]

omit [CharZero K] in
theorem excite_cubed (a b c d : K) (u : Fin 6 → K) :
    pairExcite a b c d (pairExcite a b c d (pairExcite a b c d u)) = 0 := by
  funext i; fin_cases i <;> simp [pairExcite,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail]

def expPair (a b c d : K) (u : Fin 6 → K) : Fin 6 → K :=
  fun i => u i + pairExcite a b c d u i + pairExcite a b c d (pairExcite a b c d u) i / 2

theorem ket_formula (a b c d : K) :
    expPair a b c d refVector = ![1,a,b,c,d,a*d+b*c] := by
  funext i; fin_cases i <;> simp [expPair,refVector,pairExcite,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four,Matrix.vecHead,Matrix.vecTail]; ring

def actH (u : Fin 6 → K) : Fin 6 → K := fun i => ∑ j, ((hamiltonian i j : ℤ) : K)*u j

/-- Energy row and four residuals of exp(-T) H exp(T) applied to the reference. -/
def Original (t a b c d : K) : Prop :=
  let w := expPair (-a) (-b) (-c) (-d) (actH (expPair a b c d refVector))
  w 0=t ∧ w 1=0 ∧ w 2=0 ∧ w 3=0 ∧ w 4=0

omit [CharZero K] in
theorem inverse_projected (a b c d : K) (w : Fin 6 → K) :
    let v := expPair (-a) (-b) (-c) (-d) w
    v 0 = w 0 ∧ v 1 = w 1-a*w 0 ∧ v 2 = w 2-b*w 0 ∧
    v 3 = w 3-c*w 0 ∧ v 4 = w 4-d*w 0 := by
  simp [expPair,pairExcite,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,
    Matrix.vecHead,Matrix.vecTail]; ring_nf; trivial

'''

CLOSURE='''
theorem original_iff (t a b c d : K) : Original t a b c d ↔ Projected t a b c d (a*d+b*c) := by
  let u := actH (![1,a,b,c,d,a*d+b*c] : Fin 6 → K)
  have inv := inverse_projected a b c d u
  obtain ⟨h0,h1,h2,h3,h4⟩ := inv
  simp only [Original, ket_formula]
  change (expPair (-a) (-b) (-c) (-d) u 0=t ∧ expPair (-a) (-b) (-c) (-d) u 1=0 ∧
    expPair (-a) (-b) (-c) (-d) u 2=0 ∧ expPair (-a) (-b) (-c) (-d) u 3=0 ∧
    expPair (-a) (-b) (-c) (-d) u 4=0) ↔ _
  rw [h0,h1,h2,h3,h4]
  have u0 : u 0 = -3*a+4*b-4*c-d := by simp [u,actH,hamiltonian,Fin.sum_univ_succ]; ring
  have u1 : u 1 = -3+7*a+2*b+4*c-(a*d+b*c) := by simp [u,actH,hamiltonian,Fin.sum_univ_succ]; ring
  have u2 : u 2 = 4+2*a-5*b+4*d-4*(a*d+b*c) := by
    change u (Fin.succ (1 : Fin 5)) = _
    simp only [u,actH,Fin.sum_univ_succ,hamiltonian,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_one]
    norm_num; ring
  have u3 : u 3 = -4+4*a+7*c+2*d+4*(a*d+b*c) := by
    change u (Fin.succ (Fin.succ (1 : Fin 4))) = _
    simp only [u,actH,Fin.sum_univ_succ,hamiltonian,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_one]
    norm_num; ring
  have u4 : u 4 = -1+4*b+2*c+3*d-3*(a*d+b*c) := by
    change u (Fin.succ (Fin.succ (Fin.succ (1 : Fin 3)))) = _
    simp only [u,actH,Fin.sum_univ_succ,hamiltonian,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_one]
    norm_num; ring
  rw [u0,u1,u2,u3,u4]
  simp only [Projected,L0,L1,L2,L3,L4,and_true]
  constructor
  · rintro ⟨e,ha,hb,hc,hd⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · linear_combination -e
    · linear_combination -ha - a*e
    · linear_combination -hb - b*e
    · linear_combination -hc - c*e
    · linear_combination -hd - d*e
  · rintro ⟨e,ha,hb,hc,hd⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · linear_combination -e
    · linear_combination -ha + a*e
    · linear_combination -hb + b*e
    · linear_combination -hc + c*e
    · linear_combination -hd + d*e

end
end PhysicalCCD
'''.removesuffix('end\nend PhysicalCCD\n')


MAIN='''
structure Point (K : Type*) where
  energy : K
  a : K
  b : K
  c : K
  d : K

def fromEnergy {K : Type*} [Field K] (t : K) : Point K :=
  ⟨t,Y1 t/R t,Y2 t/R t,Y3 t/R t,Y4 t/R t⟩

def Solution {K : Type*} [Field K] (p : Point K) : Prop :=
  Original p.energy p.a p.b p.c p.d

theorem original_solution_iff {K : Type*} [Field K] [CharZero K] (p : Point K) :
    Solution p ↔ F p.energy=0 ∧ p=fromEnergy p.energy := by
  rcases p with ⟨e,a,b,c,d⟩
  change Original e a b c d ↔ _
  rw [original_iff]
  constructor
  · intro hp
    obtain ⟨hf,h1,h2,h3,h4,_⟩ := projected_iff.mp hp
    refine ⟨hf,?_⟩
    simp [fromEnergy,h1,h2,h3,h4]
  · rintro ⟨hf,he⟩
    simp only [fromEnergy, Point.mk.injEq, true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    have hp : Projected e (Y1 e/R e) (Y2 e/R e) (Y3 e/R e) (Y4 e/R e) (Z e/R e) :=
      projected_iff.mpr ⟨hf,rfl,rfl,rfl,rfl,rfl⟩
    have hz := hp.2.2.2.2.2
    rwa [←hz]

/-- The original two-pair similarity-transformed projective equations have exactly
two distinct real (energy, amplitude) tuples. Every complex solution is regular. -/
theorem physical_two_real :
    (∃ x : Fin 2 → Point ℝ, Function.Injective x ∧
        ∀ p : Point ℝ, Solution p ↔ ∃ i, p=x i) ∧
    (∀ p : Point ℂ, Solution p → ∀ h va vb vc vd vz : ℂ,
      Tangent p.energy p.a p.b p.c p.d (p.a*p.d+p.b*p.c) h va vb vc vd vz →
      h=0 ∧ va=0 ∧ vb=0 ∧ vc=0 ∧ vd=0 ∧ vz=0) := by
  obtain ⟨r,hinj,hr⟩ := exactlyTwoReal
  constructor
  · refine ⟨fun i => fromEnergy (r i),?_,?_⟩
    · intro i j h
      exact hinj (congrArg Point.energy h)
    · intro p
      constructor
      · intro hp
        obtain ⟨hf,hcoord⟩ := (original_solution_iff p).1 hp
        obtain ⟨i,he⟩ := (hr p.energy).1 hf
        exact ⟨i,hcoord.trans (congrArg fromEnergy he)⟩
      · rintro ⟨i,rfl⟩
        exact (original_solution_iff _).2 ⟨(hr _).2 ⟨i,rfl⟩,rfl⟩
  · intro p hp h va vb vc vd vz ht
    exact tangent_zero ((original_iff _ _ _ _ _).1 hp) ht

#print axioms excite_cubed
#print axioms ket_formula
#print axioms hamiltonian_symmetric
#print axioms original_iff
#print axioms projected_iff
#print axioms original_solution_iff
#print axioms tangent_zero
#print axioms physical_two_real
'''


if __name__=='__main__':main()
