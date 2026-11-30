"""Exact ranks for the GL(7,C) trivectors I--X in Djokovic's Table I.

Dualize tau by a fixed volume form. F[p,q]=vol(tau wedge p wedge q).
The column (i,j) of the other matrix is E_ij.tau in the ordered wedge basis.
"""
import itertools
import json
from pathlib import Path

import sympy as sp


FORMS = ["", "123", "123 145", "124 135 236", "123 456", "123 145 167",
         "125 136 147 234", "134 256 127", "125 346 137 247",
         "123 456 147 257 367"]


def wedge_sign(indices):
    if len(set(indices)) < len(indices):
        return 0
    return (-1) ** sum(x > y for i, x in enumerate(indices) for y in indices[i + 1:])


def inspect(form):
    dim = 7
    tau = [tuple(int(x) - 1 for x in part) for part in form.split()]
    pairs = list(itertools.combinations(range(dim), 2))
    triples = list(itertools.combinations(range(dim), 3))
    pairing = sp.Matrix([[sum(wedge_sign(t + a + b) for t in tau) for b in pairs]
                         for a in pairs])
    tangent = sp.zeros(len(triples), dim * dim)
    for j in range(dim):
        for i in range(dim):
            for t in tau:
                if j not in t:
                    continue
                new = tuple(i if k == j else k for k in t)
                sign = wedge_sign(new)
                if sign:
                    tangent[triples.index(tuple(sorted(new))), dim * j + i] += sign
    rank, orbit_dim = pairing.rank(), tangent.rank()
    assert orbit_dim <= 3 * rank
    return {"trivector": form, "flattening_rank": rank, "affine_orbit_dimension": orbit_dim}


if __name__ == "__main__":
    text = json.dumps([inspect(form) for form in FORMS], indent=2) + "\n"
    Path(__file__).with_suffix('.json').write_text(text, encoding="utf8")
    print(text)
