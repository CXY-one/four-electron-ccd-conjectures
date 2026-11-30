"""Two pairs in four orbitals. Exact Krylov cofactor polynomial, seeded scan.

Basis (12,23,24,13,14,34). x=(1->3,1->4,2->3,2->4).
Inputs: diagonal differences, transfer matrix between occupied/virtual orbitals,
occupied/occupied and virtual/virtual transfer integrals. All are integers.
"""
import argparse
import json
from itertools import product
from pathlib import Path

import numpy as np
import sympy as s


def polynomial(diagonal, b, occupied, virtual):
    a, b2, c, d = b
    # Keep all arithmetic on small bounded integer inputs in int64.
    M = np.zeros((5, 5), dtype=np.int64)
    M[0, 1:] = M[1:, 0] = b
    M[1:, 1:] = np.array([[diagonal[0], virtual, occupied, 0],
                           [virtual, diagonal[1], 0, occupied],
                           [occupied, 0, diagonal[2], virtual],
                           [0, occupied, virtual, diagonal[3]]])
    v = np.array([0, d, c, b2, a], dtype=np.int64)
    identity = np.eye(5, dtype=np.int64)
    C = identity.copy()
    p, y = [1], [v]
    for k in range(1, 6):
        V = M @ C
        assert np.trace(V) % k == 0
        p.append(-int(np.trace(V)) // k)
        C = V + p[-1] * identity
        if k < 5:
            y.append(C @ v)
    assert np.all(C == 0)
    r, x1, x2, x3, x4 = np.array(y).T
    f = np.convolve(r[1:], p) - np.convolve(x1, x4) - np.convolve(x2, x3)
    return np.trim_zeros(f, 'f'), r, M, v


def scan(samples, seed):
    rng = np.random.default_rng(seed)
    counts, examples = {}, {}
    E = s.symbols('E')
    for _ in range(samples):
        h = rng.integers(-7, 8, size=4).tolist()
        b = rng.integers(-4, 5, size=4).tolist()
        o, v = rng.integers(-4, 5, size=2).tolist()
        f, r, _, _ = polynomial(h, b, o, v)
        if len(f) != 9:
            continue
        roots = np.roots(f)
        if min(abs(x-y) for i,x in enumerate(roots) for y in roots[i+1:]) < .0001:
            continue
        count = int(np.count_nonzero(abs(roots.imag) < 1e-6))
        counts[count] = counts.get(count,0)+1
        if count not in examples:
            F = s.Poly.from_list(list(map(int, f)), E)
            R = s.Poly.from_list(list(map(int, r)), E)
            if s.gcd(F,R).degree() != 0 or s.gcd(F,F.diff()).degree() != 0:
                continue
            example = dict(diagonal=h, b=b, occupied=o, virtual=v, coeffs=list(map(int,f)))
            exact_count = F.count_roots(-s.oo,s.oo)
            assert exact_count == count
            examples[count] = example
    return dict(seed=seed, samples=samples, numeric_histogram=counts, exact_examples=examples)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--samples', type=int, default=10000)
    p.add_argument('--seed', type=int, default=1904)
    p.add_argument('--out', type=Path, default=Path(__file__).with_name('scan.json'))
    args = p.parse_args()
    data = scan(args.samples, args.seed)
    print(data)
    args.out.write_text(json.dumps(data,indent=2),encoding='utf-8')
