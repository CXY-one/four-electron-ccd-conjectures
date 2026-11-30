"""Exact physical pCCD fold in the d1 in [7,8] slice (Python 3.10, SymPy).

Integer eliminant from the original six-state pair Hamiltonian. A single
irreducible degree-16 parameter root marks the fold; no path tracking required.
"""
import json
from pathlib import Path

import sympy as s


def main():
    E,T = s.symbols('E T')
    K = E*s.eye(5)-s.Matrix([[0,-3,4,-4,-1],[-3,T,2,4,0],
                              [4,2,-5,0,4],[-4,4,0,7,2],[-1,0,4,2,3]])
    g = s.Matrix([0,-1,-4,4,-3]); D = K.det(method='domain-ge')
    Y = []
    for i in range(5):
        M = K.copy(); M[:,i] = g; Y.append(M.det(method='domain-ge'))
    F = s.expand(Y[0]*D - Y[1]*Y[4] - Y[2]*Y[3]); FE = s.diff(F,E)
    assert s.Poly(F,E).LC()==-13
    disc = s.discriminant(F,E)
    scalar,factors = s.factor_list(disc)
    (quartic,m),(Delta,n) = sorted(factors, key=lambda f: s.degree(f[0],T))
    assert (s.degree(quartic,T),m,s.degree(Delta,T),n)==(4,2,16,1)
    Delta = s.Poly(Delta,T,domain=s.QQ)
    assert Delta.is_irreducible and Delta.count_roots(7,8)==1
    assert s.Poly(quartic,T).count_roots(7,8)==0
    interval = (s.Rational(631,86),s.Rational(1240,169))
    assert Delta.count_roots(*interval)==1 and Delta.eval(interval[0])*Delta.eval(interval[1])<0
    for e0 in (7,8): assert disc.subs(T,e0)!=0
    exclusions = {}
    for name,poly in [('Res_E(F,r)',Y[0]),('Res_E(F,D)',D),('disc_E(D)',None)]:
        eq = s.resultant(F,poly,E) if poly is not None else s.discriminant(D,E)
        cf,facts = s.factor_list(eq)
        assert cf!=0 and all(s.Poly(p,T).count_roots(7,8)==0 for p,k in facts)
        exclusions[name] = [(str(p),k) for p,k in facts]
    num = [s.Poly(F.subs(T,V),E).count_roots(-s.oo,s.oo) for V in [7,8]]
    assert num==[2,4]
    chain = s.subresultants(F,FE,E)
    last = s.Poly(chain[-2],E)
    assert last.degree()==1 and s.rem(chain[-1],Delta.as_expr(),T)==0
    a,b = [s.Poly(c,T,domain=s.QQ) % Delta for c in last.all_coeffs()]
    assert a.gcd(Delta).degree()==0
    # E*=-b/a in the field Q[T]/Delta. Homogenized Horner evaluation avoids
    # rational functions, their giant coefficient growth and numerical zero tests.
    def at_critical(P):
        coefs = s.Poly(P,E).all_coeffs(); y = s.Poly(0,T,domain=s.QQ)
        power = s.Poly(1,T,domain=s.QQ)
        for c in coefs:
            y=(y*(-b)+s.Poly(c,T,domain=s.QQ)*power)%Delta; power=power*a%Delta
        return y
    assert at_critical(F).is_zero and at_critical(FE).is_zero
    for p in (s.diff(F,E,2),s.diff(F,T)):
        assert at_critical(p).gcd(Delta).degree()==0
    # T''(E*) = -F_EE/F_T, the sign is also implied by the direction 2->4.
    ret={'fixed':{'b':[-3,4,-4,-1],'occupied':4,'virtual':2,'d2_d3_d4':[-5,7,3]},
         'energy_eliminant':str(F),'discriminant_constant':str(scalar),
         'quartic_squared':str(quartic),'simple_degree16':str(Delta.as_expr()),
         'parameter_isolator':list(map(str,interval)), 'endpoint_real_counts':list(map(int,num)),
         'real_counts_on_open_sides':[2,4],'distinct_real_on_fold':3,
         'excluded_resultant_factors':exclusions,'subresultant_degrees_E':[int(s.degree(z,E)) for z in chain],
         'linear_subresultant_A_mod_Delta':str(a.as_expr()),'linear_subresultant_B_mod_Delta':str(b.as_expr()),
         'critical_point':'E*=-B(T*)/A(T*); A(T*) != 0',
         'derivative_tests':'F=F_E=0, F_EE and F_T nonzero in Q[T]/Delta by homogeneous Horner and gcd'}
    Path(__file__).with_name('fold_boundary.json').write_text(json.dumps(ret,indent=2),encoding='utf8')
    print('one simple parameter discriminant root in',interval,'degree',Delta.degree(),
          'real roots before/at/after:',(2,3,4),'Jacobian fold checks passed')


if __name__=='__main__':
    main()
