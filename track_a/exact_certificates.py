"""Exact four-orbital real-root chambers and a symmetric CCS(2,4) witness.

Run with Python 3.10 and SymPy. No numerical root solver is used here.
"""
import json
from pathlib import Path

import sympy as s

from probe_energy import polynomial

HERE = Path(__file__).resolve().parent
E = s.Symbol('E')


def certificate(matrix, coupling):
    K = E * s.eye(5) - matrix
    D = s.Poly(K.det(method='domain-ge'), E, domain=s.QQ)
    Y = []
    for j in range(5):
        replaced = K.copy()
        replaced[:, j] = coupling
        Y.append(s.Poly(replaced.det(method='domain-ge'), E, domain=s.QQ))
    F = D*Y[0] - Y[1]*Y[4] - Y[2]*Y[3]
    F = F.clear_denoms(convert=True)[1].primitive()[1]
    assert D.discriminant() != 0
    assert s.gcd(D,F).degree() == s.gcd(Y[0],F).degree() == s.gcd(F.diff(),F).degree() == 0
    # Explicitly mirrored Cramer's rule K*Y = D*g.
    Ye = s.Matrix([z.as_expr() for z in Y])
    assert (K*Ye - D.as_expr()*coupling).applyfunc(s.expand) == s.zeros(5,1)
    intervals = F.intervals(eps=s.Rational(1,20))
    signs = [(int(s.sign(F.eval(lo))),int(s.sign(F.eval(hi)))) for ((lo,hi),mult) in intervals]
    assert all(a*b < 0 for a,b in signs)
    sturm = F.sturm()
    sign_plus = [int(s.sign(p.LC())) for p in sturm]
    sign_minus = [(-1)**p.degree()*sign for p,sign in zip(sturm,sign_plus)]
    def variations(seq):
        return sum(a!=b for a,b in zip(seq,seq[1:]))
    nreal = variations(sign_minus) - variations(sign_plus)
    assert nreal == len(intervals) == F.count_roots(-s.oo,s.oo)
    return {'degree':F.degree(), 'coefficients':list(map(int,F.all_coeffs())),
            'number_real':int(nreal), 'sturm_signs_minus':sign_minus, 'sturm_signs_plus':sign_plus,
            'isolators':[[str(a),str(b)] for (a,b),_ in intervals], 'endpoint_signs':signs}


def main():
    data = json.loads((HERE / 'scan.json').read_text(encoding='utf-8'))
    results = {}
    for count, z in data['exact_examples'].items():
        f, _, M, c = polynomial(z['diagonal'],z['b'],z['occupied'],z['virtual'])
        rec = certificate(s.Matrix(M.tolist()), s.Matrix(c.tolist()))
        assert rec['degree']==8 and rec['number_real']==int(count) and list(map(int,f))==z['coeffs']
        results['pCCD_'+count] = rec
    z = data['exact_examples']['8']
    _, _, M, c = polynomial(z['diagonal'],z['b'],z['occupied'],z['virtual'])
    g = s.Matrix(c.tolist()); g[0] = s.Rational(1,2)
    M = s.Matrix(M.tolist())
    rec = certificate(M,g)
    assert rec['number_real']==rec['degree']==9
    H = M.row_join(g).col_join(g.T.row_join(s.zeros(1,1)))
    # W=(p12,p23,p24,p13,-p14,p34) makes W0*W5 = W1*W4 + W2*W3.
    S = s.diag(1,1,1,1,-1,1)
    Hpl = S*H*S
    assert Hpl == Hpl.T
    rec['basis'] = ['p12','p23','p24','p13','p14','p34']
    rec['symmetric_matrix'] = [[str(v) for v in row] for row in Hpl.tolist()]
    results['CCS_symmetric_9'] = rec
    (HERE / 'exact_certificates.json').write_text(json.dumps(results,indent=2),encoding='utf-8')
    for label,z in results.items():
        print(label,'degree',z['degree'],'real',z['number_real'],'sturm(-inf)',z['sturm_signs_minus'],'sturm(+inf)',z['sturm_signs_plus'])


if __name__=='__main__':
    main()
