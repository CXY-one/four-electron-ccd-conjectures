"""Certify the fold parameter isolator and the Bézout obstruction in Lean.

The generated Bézout identity certifies necessity of the obstruction. The
converse and the quadratic fold coefficient are proved in fold_boundary.py.
"""
from pathlib import Path
import json

import sympy as s


HERE=Path(__file__).resolve().parent
T,E=s.symbols('t e'); y=s.Symbol('y')


def fmt(p):
    return str(p).replace('**','^')


def bern(f,a,b,body,tag):
    zz=s.Poly(f.subs(T,a+(b-a)*y),y);coeff=zz.all_coeffs()[::-1];n=zz.degree()
    cs=[sum(s.binomial(n-i,k-i)*coeff[i] for i in range(k+1)) for k in range(n+1)]
    assert min(cs)>0
    # Bernstein (u+v)^n, u=t-a,v=b-t. Coefficient strictly larger than 0,
    # leftover 1 from every control point yields a strictly positive lower bound.
    m=min(cs); cs=[v-m*s.binomial(n,k) for k,v in enumerate(cs)]
    if min(cs)<0:
        m=min(v/s.binomial(n,k) for k,v in enumerate([p+m*s.binomial(n,k) for k,p in enumerate(cs)]));
        cs=[sum(s.binomial(n-i,k-i)*coeff[i] for i in range(k+1))-m*s.binomial(n,k) for k in range(n+1)]
    scalar=s.ilcm(*[s.denom(v) for v in [*cs,m,(b-a)**n,m*(b-a)**n]])
    terms=' + '.join(f'{int(v*scalar)}*(t-({fmt(a)}))^{k}*(({fmt(b)})-t)^{n-k}' for k,v in enumerate(cs) if v)
    lhs=f'({fmt(scalar*(b-a)**n)})*({body})'
    return f'''private theorem {tag} (t : ℝ) (ha : ({fmt(a)}:ℝ) ≤ t) (hb : t ≤ ({fmt(b)}:ℝ)) : 0 < {body} := by
  have hl : 0 ≤ t-({fmt(a)}) := sub_nonneg.mpr ha
  have hr : 0 ≤ ({fmt(b)})-t := sub_nonneg.mpr hb
  have iden : {lhs} = {int(scalar*m*(b-a)**n)} + {terms} := by
    simp only [Delta,DeltaPrime,quartic]; ring
  have hh : 0 < {lhs} := by rw [iden]; positivity
  linarith only [hh]
'''


def main():
    obj=json.loads((HERE/'fold_boundary.json').read_text(encoding='utf8'))
    parse=lambda n:s.sympify(obj[n],locals={'E':E,'T':T})
    D,Q,P=map(parse,['simple_degree16','quartic_squared','energy_eliminant']);DP=s.diff(D,T);PE=s.diff(P,E)
    out=['''import PhysicalPolynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace PhysicalFold
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
''']
    for name,x in [('Delta',D),('DeltaPrime',DP),('quartic',Q)]:out.append(f'def {name} (t : ℝ) : ℝ := {fmt(x)}\n')
    for name,x in [('energy',P),('energySlope',PE)]:out.append(f'def {name} (e t : ℝ) : ℝ := {fmt(x)}\n')
    z=s.Symbol('s');rem=s.cancel((P.subs(E,E+z)-P-z*PE)/z**2)
    out.append(f'''private def remainder (e t s : ℝ) := {fmt(rem)}
theorem energy_slope_coefficient (e t s : ℝ) :
    energy (e+s) t = energy e t + s*energySlope e t + s^2*remainder e t s := by
  unfold energy energySlope remainder; ring
''')
    dd=s.Poly(D,T).all_coeffs(); term=f'(idd.pow {len(dd)-1}).const_mul ({int(dd[0])}:ℝ)'
    for i,c in enumerate(dd[1:],start=1):
        n=len(dd)-1-i;rhs=f'((idd.pow {n}).const_mul ({abs(int(c))}:ℝ))' if n else f'(hasDerivAt_const t ({abs(int(c))}:ℝ))'
        term=f'({term}).'+('add ' if c>0 else 'sub ')+rhs
    out.append(f'''private theorem delta_slope (t : ℝ) : deriv Delta t = DeltaPrime t := by
  have idd : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id t
  have hh := {term}
  convert hh.deriv using 1
  · apply congrArg (fun f : ℝ → ℝ => deriv f t)
    funext x; unfold Delta; ring
  · unfold DeltaPrime; ring
''')
    out.extend([bern(-DP,s.Integer(7),s.Rational(15,2),'-(DeltaPrime t)','decreasing'),bern(-D,s.Rational(15,2),s.Integer(8),'-(Delta t)','negative'),bern(Q,s.Integer(7),s.Integer(8),'quartic t','quartic_pos')])
    out.append('''theorem unique_fold_factor : ∃ tau : ℝ, tau ∈ Set.Ioo (631/86) (1240/169) ∧
    Delta tau=0 ∧ (∀ t ∈ Set.Icc (7:ℝ) 8, Delta t=0 ↔ t=tau) ∧
    (∀ t ∈ Set.Icc (7:ℝ) 8, quartic t ≠ 0) := by
  have cont : Continuous Delta := by unfold Delta; fun_prop
  obtain ⟨tau,ht,hz⟩ := intermediate_value_Ioo' (a:=(631/86:ℝ)) (b:=(1240/169:ℝ))
    (by norm_num) cont.continuousOn (show 0 ∈ Set.Ioo (Delta (1240/169)) (Delta (631/86)) by
      constructor <;> norm_num [Delta])
  have hmono : StrictAntiOn Delta (Set.Icc (7:ℝ) (15/2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) cont.continuousOn fun x hx => by
      have hh := interior_subset hx
      rw [delta_slope]; linarith only [decreasing x hh.1 hh.2]
  have ht' : tau ∈ Set.Icc (7:ℝ) (15/2) := by constructor <;> linarith [ht.1,ht.2]
  refine ⟨tau,ht,hz,?_,fun t h => ne_of_gt (quartic_pos t h.1 h.2)⟩
  intro t h
  constructor
  · intro hr
    by_cases hc : t ≤ 15/2
    · exact hmono.injOn ⟨h.1,hc⟩ ht' (hr.trans hz.symm)
    · have hh := negative t (le_of_not_ge hc) h.2
      linarith only [hh,hr]
  · rintro rfl; exact hz
''')
    dom=s.QQ.frac_field(T); f=s.Poly(P,E,domain=dom);u,v,_=s.gcdex(f,f.diff());den=D*Q**2
    up=s.Poly(sum(s.cancel(c*den)*E**k for (k,),c in u.terms()),E,T,domain=s.QQ)
    vp=s.Poly(sum(s.cancel(c*den)*E**k for (k,),c in v.terms()),E,T,domain=s.QQ)
    factor=s.ilcm(*[s.denom(k) for k in up.coeffs()+vp.coeffs()]);U=(factor*up.as_expr()).expand();V=(factor*vp.as_expr()).expand()
    for n,v in [('certU',U),('certV',V)]:out.append(f'private def {n} (e t : ℝ) : ℝ := {fmt(v)}\n')
    out.append(f'''theorem energy_bezout (e t : ℝ) :
    certU e t * energy e t + certV e t * energySlope e t = {factor}*(quartic t)^2*Delta t := by
  unfold certU certV energy energySlope quartic Delta; ring

theorem collision_parameter_unique : ∃ tau : ℝ, tau ∈ Set.Ioo (631/86) (1240/169) ∧
    Delta tau=0 ∧ ∀ (e t : ℝ), t∈Set.Icc (7:ℝ) 8 → energy e t=0 → energySlope e t=0 → t=tau := by
  obtain ⟨tau,ht,hd,hu,hq⟩ := unique_fold_factor
  refine ⟨tau,ht,hd,?_⟩
  intro e t h hr hs
  have hb := energy_bezout e t
  rw [hr,hs] at hb
  have hl : ({factor}:ℝ)*(quartic t)^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (hq t h))
  apply (hu t h).1
  apply (mul_eq_zero.mp _).resolve_left hl
  simpa using hb.symm

#print axioms energy_slope_coefficient
#print axioms unique_fold_factor
#print axioms energy_bezout
#print axioms collision_parameter_unique
end
end PhysicalFold
''');target=HERE.parent/'lean'/'FoldParameter.lean';target.write_text('\n'.join(out),encoding='utf8')


if __name__=='__main__':main()
