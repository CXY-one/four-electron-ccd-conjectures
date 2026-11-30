"""Generate exact interval certificates (Bernstein basis) for the two-real-root witness.
The produced Lean file verifies every coefficient identity by ring normalization.
"""
from fractions import Fraction as Q
from math import comb,lcm
from pathlib import Path

P=Path(__file__).resolve().parents[1]/'lean'/'PhysicalRoots.lean'
coeff=list(reversed([-13,312,13,-40262,154881,1089956,-7174245,10160586,2527236]))
deriv=[i*c for i,c in enumerate(coeff) if i]

def bern(c,a,b):
    n=len(c)-1
    sh=[sum(v*comb(j,i)*a**(j-i)*(b-a)**i for j,v in enumerate(c) if i<=j) for i in range(n+1)]
    return [sum(kv*comb(k,i)/comb(n,i) for i,kv in enumerate(sh) if i<=k)*comb(n,k)/(b-a)**n for k in range(n+1)]

def lean(x):
    return str(x.numerator) if x.denominator==1 else f'({x.numerator}/{x.denominator})'

def tail(c,at,left):
    return [sum(v*comb(j,i)*at**(j-i) for j,v in enumerate(c) if i<=j)*((-1)**i if left else 1) for i in range(len(c))]

def cert(name,op,c,sign,lo,hi):
    n=len(c)-1;tail_side=lo is None or hi is None
    c=[q*sign for q in c]
    if tail_side:
        at=lo if hi is None else hi
        b=tail(c,at,lo is None); form=f'(x-{lean(at)})' if hi is None else f'({lean(at)}-x)'; monos=[f'{form}^{k}' if k else '1' for k in range(n+1)]
    else:
        b=bern(c,lo,hi);monos=[f'(x - {lean(lo)})^{i}*({lean(hi)}-x)^{n-i}' for i in range(n+1)]
    den=lcm(*[Q(x).denominator for x in b]);bc=[int(den*a) for a in b];assert all(i>0 for i in bc),b
    cond=(f' (ha : {lean(lo)} < x)' if lo is not None else '')+(f' (hb : x < {lean(hi)})' if hi is not None else '')
    lines=[f'private theorem {name} (x : ℝ){cond} : '+(f'0 < {op} x' if sign==1 else f'{op} x < 0')+' := by']
    if lo is not None:lines.append(f'  have hL : 0 < x - {lean(lo)} := sub_pos.mpr ha')
    if hi is not None:lines.append(f'  have hR : 0 < {lean(hi)}-x := sub_pos.mpr hb')
    expr=' + '.join(f'{v}*{m}' for v,m in zip(bc,monos))
    signexpr=(f'{op} x' if sign==1 else f'(-{op} x)')
    lines.extend([f'  have ident : {den}*{signexpr} = {expr} := by unfold {op}; ring',f'  have pos : 0 < {den}*{signexpr} := by rw [ident]; positivity', '  linarith only [pos]'])
    return '\n'.join(lines)+'\n'

split=[Q(-9),Q(-253,32),Q(-109,16),Q(-37,8),Q(-1,4),Q(-1,5),Q(5,2),Q(26,5),Q(21,4),Q(14)]
intro='''import PhysicalPolynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Data.Matrix.Notation

namespace PhysicalCCD
noncomputable section

private def slope (x : ℝ) := -104*x^7+2184*x^6+78*x^5-201310*x^4+
  619524*x^3+3269868*x^2-14348490*x+10160586

private theorem Fcont : Continuous (F (K:=ℝ)) := by unfold F; fun_prop

private theorem Fslope (x : ℝ) : deriv (F (K:=ℝ)) x=slope x := by
  have idd : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have c (k : ℝ) := hasDerivAt_const x k
  have h := (((((((((idd.pow 8).const_mul (-13)).add ((idd.pow 7).const_mul 312)).add
    ((idd.pow 6).const_mul 13)).sub ((idd.pow 5).const_mul 40262)).add
    ((idd.pow 4).const_mul 154881)).add ((idd.pow 3).const_mul 1089956)).sub
    ((idd.pow 2).const_mul 7174245)).add (idd.const_mul 10160586)).add (c 2527236)
  convert h.deriv using 1; unfold slope; ring
'''
out=[intro]; sides=[None]+split+[None];
for i,(a,b) in enumerate(zip(sides,sides[1:])):
    if i in (5,8): out.append(cert(f'sign{i}','slope',deriv,+1 if i==5 else -1,a,b))
    else: out.append(cert(f'sign{i}','F',coeff,+1 if i in (6,7) else -1,a,b))
local='''private theorem root_location (x : ℝ) (h : F x=0) :
    x ∈ Set.Ioo (-1/4) (-1/5) ∨ x ∈ Set.Ioo (26/5) (21/4) := by'''
for i,a in enumerate(split):
    b=split[i-1] if i else None
    local+=f'\n  rcases lt_trichotomy x ({lean(a)}:ℝ) with y | y | h{i}\n'
    if i in (5,8):local+='  · '+('left' if i==5 else 'right')+f'; exact ⟨h{i-1},y⟩\n'
    else: local+=f'  · have v := sign{i} x '+(f'h{i-1} ' if i else '')+'y\n    rw [h] at v; exact (lt_irrefl _ v).elim\n'
    local+=f'  · rw [y] at h; norm_num [F] at h'
local+='\n  have v := sign10 x h9\n  rw [h] at v; exact (lt_irrefl _ v).elim\n'
out.extend([local,'''/-- The integral two-pair witness attains the lower bound of two real energies. -/
theorem exactlyTwoReal : ∃ r : Fin 2 → ℝ, Function.Injective r ∧
    ∀ e : ℝ, F e=0 ↔ ∃ i, e=r i := by
  obtain ⟨u,hu,Fu⟩ := intermediate_value_Ioo (a:=(-1/4:ℝ)) (b:=(-1/5:ℝ))
    (by norm_num) Fcont.continuousOn (show 0∈Set.Ioo (F (-1/4:ℝ)) (F (-1/5:ℝ)) by
      constructor <;> norm_num [F])
  obtain ⟨v,hv,Fv⟩ := intermediate_value_Ioo' (a:=(26/5:ℝ)) (b:=(21/4:ℝ))
    (by norm_num) Fcont.continuousOn (show 0∈Set.Ioo (F (21/4:ℝ)) (F (26/5:ℝ)) by
      constructor <;> norm_num [F])
  have inc : StrictMonoOn (F (K:=ℝ)) (Set.Ioo (-1/4) (-1/5)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) Fcont.continuousOn fun x hx => by
      have hh := interior_subset hx
      rw [Fslope]; exact sign5 _ hh.1 hh.2
  have dec : StrictAntiOn (F (K:=ℝ)) (Set.Ioo (26/5) (21/4)) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _) Fcont.continuousOn fun x hx => by
      have hh := interior_subset hx
      rw [Fslope]; exact sign8 _ hh.1 hh.2
  have sep : u ≠ v := ne_of_lt (lt_trans hu.2 (lt_trans (by norm_num : (-1/5:ℝ)<26/5) hv.1))
  refine ⟨![u,v], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val]
  · intro e
    constructor
    · intro he
      obtain h | h := root_location e he
      · exact ⟨0,inc.injOn h hu (he.trans Fu.symm)⟩
      · exact ⟨1,dec.injOn h hv (he.trans Fv.symm)⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> first | exact Fu | exact Fv

#print axioms exactlyTwoReal
end
end PhysicalCCD
''']);P.write_text('\n'.join(out),encoding='utf8')
