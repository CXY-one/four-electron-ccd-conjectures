"""Exact wedge pairing and orbit dimensions for Antonyan--Oeding's 94 nilpotent orbits."""
from itertools import combinations
from pathlib import Path
import json

from flint import fmpz_mat

HERE = Path(__file__).resolve().parent
PAIRS = list(combinations(range(1, 9), 2))
FOURS = list(combinations(range(1, 9), 4))
FULL = set(range(1,9))


def sign(word):
    if len(set(word)) < len(word):
        return 0
    return (-1) ** sum(x > y for j,x in enumerate(word) for y in word[j+1:])


def wedge_and_action(terms):
    tau = {tuple(map(int,w)): c for c,w in terms}
    def entry(a,b):
        if set(a)&set(b):
            return 0
        n = tuple(sorted(FULL.difference(a+b)))
        return tau.get(n,0) * sign(n+a+b)
    wedge = fmpz_mat([[entry(a,b) for b in PAIRS] for a in PAIRS])
    action = fmpz_mat(70,64)
    for current, c in tau.items():
        for pos,old in enumerate(current):
            for new in range(1,9):
                word=current[:pos]+(new,)+current[pos+1:]
                sg=sign(word)
                if sg:
                    action[FOURS.index(tuple(sorted(word))), 8*(old-1)+new-1] += c*sg
    return wedge,action


def main():
    data=json.loads((HERE/'nilpotent_normal_forms.json').read_text(encoding='utf8'))
    rows=[]
    for rec in data:
        wedge,act=wedge_and_action(rec['terms'])
        r,t=map(int,(wedge.rank(),act.rank()))
        assert t == rec['source_dimension'], (rec['id'],t,rec['source_dimension'])
        rows.append(dict(id=rec['id'],rank=r,orbit_dimension=t,margin=3*r-t))
    print('orbit count',len(rows), 'negative margins', [x for x in rows if x['margin']<0], 'zeros', [x for x in rows if x['margin']==0])
    (HERE/'nilpotent_ranks.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8')

if __name__ == '__main__':
    main()
