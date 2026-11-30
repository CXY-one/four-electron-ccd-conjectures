"""Find exact smooth spanning points in the hyperplane component of the n=12 zero fiber."""
from itertools import combinations
import json
import math
import random
from pathlib import Path
from flint import fmpz_mat

rng = random.Random(1112)
pairs = list(combinations(range(7), 2))
quads = list(combinations(range(7), 4))
triples = list(combinations(range(7), 3))

def wedge_map(blocks, inputs, outputs, source_pairs=pairs):
    matrix = fmpz_mat(len(outputs), len(inputs)*len(blocks))
    for h, block in enumerate(blocks):
        for p, coef in zip(source_pairs,block):
            if not coef: continue
            for j,q in enumerate(inputs):
                word = p+q
                if len(set(word))!=len(word):continue
                row=outputs.index(tuple(sorted(word)))
                matrix[row,len(inputs)*h+j] += coef*(-1)**sum(v>w for k,v in enumerate(word) for w in word[k+1:])
    return matrix

def find():
    for attempt in range(50):
        A=[[rng.choice([-2,-1,0,1,2]) for p in pairs] for j in range(3)]
        L=wedge_map(A,pairs,quads);ker,dim=L.nullspace()
        if dim!=28: continue
        coeffs=fmpz_mat([[rng.choice([-2,-1,1,2]) if i<dim else 0] for i in range(63)]);vect=ker*coeffs
        divisor=math.gcd(*(int(vect[i,0]) for i in range(63)))
        B=[[int(vect[i*21+j,0])//divisor for j in range(21)] for i in range(3)]
        M=wedge_map(A+B,[(i,) for i in range(7)],triples)
        print(attempt, L.rank(),M.rank(),flush=True)
        if M.rank()==35:
            assert (L*vect).is_zero()
            contraction = fmpz_mat(21,7)
            for h,block in enumerate(A):
                for (i,j),v in zip(pairs,block):
                    contraction[7*h+i,j]=v
                    contraction[7*h+j,i]=-v
            assert contraction.rank()==7
            assert wedge_map(A,[(i,) for i in range(7)],triples).rank()==21
            assert (L*fmpz_mat([[v] for block in B for v in block])).is_zero()
            companion = rng.sample(list(range(1,85)), 84)
            A8 = [companion[i*28:(i+1)*28] for i in range(3)]
            L8 = wedge_map(A8, list(combinations(range(8),2)), list(combinations(range(8),4)), list(combinations(range(8),2)))
            assert L8.rank()==70
            return {'A':A,'B':B,'internal_rank':35,'transverse_rank':35,'full_rank_A8': A8, 'rank_L8':70}
    raise ValueError('no full transverse derivative found')

if __name__=='__main__':Path(__file__).with_name('hyperplane_point.json').write_text(json.dumps(find(),indent=2))
