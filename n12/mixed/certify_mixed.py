"""Exact certificates for all Cartan parameters and two critical nilpotent tangent spaces.

Usage: python n12/mixed/certify_mixed.py [--write-lean]
The only classification input here is Antonyan §3.1's seven Cartan vectors
and Oeding's nilpotent representatives 14 and 17. All indices below are
zero-based in lexicographic exterior-power bases.
"""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import argparse
import json
import sympy as sp

HERE=Path(__file__).resolve().parent
PAIRS=list(combinations(range(8),2))
FOURS=list(combinations(range(8),4))
CARTAN=('12345678','13576824','15628437','16834752','18457263','14762385','17283546')
G=sp.Matrix([[-1,-1,-1,-1,-1,-1,-1],[-1,-1,1,-1,1,1,1],[-1,1,-1,1,1,1,-1],
             [-1,1,1,1,-1,-1,1],[1,-1,-1,1,-1,1,1],[1,-1,1,1,1,-1,-1],
             [1,1,-1,-1,1,-1,1],[1,1,1,-1,-1,1,-1]])
CRITICAL={14:('1245','1346','1357','2367'),17:('1234','1256','1357','2367','4567')}

def exterior_sign(seq):
    if len(set(seq))!=len(seq):return 0
    return (-1)**sum(x>y for i,x in enumerate(seq) for y in seq[i+1:])

def indices(term):return tuple(int(x)-1 for x in term)

def flatten(terms):return sp.Matrix([[sum(exterior_sign(t+a+b) for t in terms) for b in PAIRS] for a in PAIRS])

def cartan():
    mats=[flatten([indices(s[:4]),indices(s[4:])]) for s in CARTAN]
    weights=sp.Matrix.vstack(*[(G.row(i)+G.row(j))/2 for i,j in PAIRS]);assert len(set(map(tuple,weights.tolist())))==28
    assert G.T*G==8*sp.eye(7) and sp.ones(1,8)*G==sp.zeros(1,7)
    combined=sum((3**k*f for k,f in enumerate(mats)), sp.zeros(28))
    # Each eigenvalue is distinct because its signed ternary digits form a unique word.
    eigs={v:z[0] for v,m,z in combined.eigenvects() if m==1};U=sp.Matrix.hstack(*(eigs[sum(3**k*weights[i,k] for k in range(7))] for i in range(28)))
    assert all(m*U==U*sp.diag(*weights.col(i)) for i,m in enumerate(mats))
    assert U.T*U==4*sp.eye(28)
    return U,weights

def partitions(n,smallest=1):
    if n==0:yield []
    for head in range(smallest,n+1):
        for tail in partitions(n-head,head):yield [head,*tail]

def cartan_dimension_table():
    cases=[]
    for z in range(9):
        for parts in partitions(8-z):
            for neg in product(*(range(k//2+1) for k in parts)):
                zeros=z*(z-1)//2+sum(a*(m-a) for m,a in zip(parts,neg))
                dim=len(parts)-any(2*a!=m for m,a in zip(parts,neg))
                cases.append((28-zeros,dim))
    return len(cases),[max(d for t,d in cases if t<=r) for r in range(29)]

def tangent(terms):
    F=flatten([indices(t) for t in terms]);vectors=F.nullspace();K=sp.Matrix.hstack(*vectors)
    labels=list(combinations_with_replacement(range(K.cols),2)); rows=[]
    for i,j in labels:
        v=[0]*70
        for h,p in enumerate(PAIRS):
            for l,q in enumerate(PAIRS):
                s=exterior_sign(p+q)
                if K[h,i] and K[l,j] and s:v[FOURS.index(tuple(sorted(p+q)))]+=s*K[h,i]*K[l,j]
        rows.append(v)
    B=sp.Matrix(rows); chosen=B.T.rref()[1]; cols=B[list(chosen),:].rref()[1];N=B[list(chosen),list(cols)];assert N.rows==N.cols==28 and abs(N.det())==1
    assert F*K==sp.zeros(28,14) and all(x in [-1,0,1] for x in K)
    return K,[labels[i] for i in chosen],[FOURS[i] for i in cols],N.inv(),N

def lean(x):
    if isinstance(x,(list,tuple)):return '['+', '.join(lean(i) for i in x)+']'
    return str(x)

def pair_list(items):return '['+', '.join(f'({a}, {b})' for a,b in items)+']'

def matrix(name,m):return f'def {name} : Matrix (Fin {m.rows}) (Fin {m.cols}) ℤ := readMatrix {lean(m.tolist())}\n'

PRELUDE='''import NilpotentTwelveBasic

namespace N12Cartan
open NilpotentTwelve
set_option maxHeartbeats 0
set_option maxRecDepth 150000

private def readMatrix {m n : Nat} (x : List (List ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j => (x[i.val]!).getD j.val 0
'''
COMPUTE='''  ext i j
  revert i j
  simp only [Matrix.mul_apply, Fin.sum_univ_eq_sum_range, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  decide +kernel
'''
PATTERN='''
/-- Enumerate all ordered sign classes with a total of `n` nonzero labels.
A class `(m,a)` has size m and a minority of a labels, 0 ≤ 2a ≤ m.
The recursion permits all class orderings; repetition does not affect the bound. -/
def classes : Nat → Nat → List (List (Nat × Nat))
  | 0, n => if n=0 then [[]] else []
  | fuel+1, n => if n=0 then [[]] else
      (List.range n).flatMap fun j => (List.range ((j+1)/2+1)).flatMap fun a =>
        (classes fuel (n-(j+1))).map fun tail => (j+1,a)::tail

-- Counting zero Cartan eigenvalues amongst the 28 pair sums.
def zerosFor (z : Nat) (l : List (Nat × Nat)) : Nat :=
  z*(z-1)/2 + (l.map fun p => p.2*(p.1-p.2)).sum

def dimFor (l : List (Nat × Nat)) : Nat :=
  l.length - (if l.any (fun p => 2*p.2 != p.1) then 1 else 0)

def bound (r : Nat) : Nat :=
  if r < 12 then 0 else if r < 18 then 1 else if r < 22 then 2 else
  if r < 24 then 3 else if r < 26 then 4 else if r < 27 then 5 else if r < 28 then 6 else 7

private theorem enumeration : ∀ z : Fin 9,
    (classes 8 (8-z.val)).all (fun l => decide (dimFor l ≤ bound (28-zerosFor z l))) = true := by
  decide +kernel

/-- Any abstract class list with the physical multiplicity restrictions occurs in the enumeration. -/
theorem classes_complete (l : List (Nat × Nat)) (n fuel : Nat)
    (hs : (l.map Prod.fst).sum = n) (hf : n ≤ fuel)
    (hm : ∀ p ∈ l, 0 < p.1 ∧ 2*p.2 ≤ p.1) : l ∈ classes fuel n := by
  induction l generalizing n fuel with
  | nil => subst n; cases fuel <;> simp [classes]
  | cons p tail ih =>
    rcases p with ⟨m,a⟩
    have ha := hm (m,a) (by simp)
    simp only at ha
    cases m with
    | zero => omega
    | succ k =>
      have e : k+1+(tail.map Prod.fst).sum = n := hs
      cases fuel with
      | zero => omega
      | succ fuel =>
        have hn : n ≠ 0 := by omega
        simp only [classes, hn, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_map]
        refine ⟨k, by omega, a, by omega, tail, ?_, rfl⟩
        apply ih
        · omega
        · omega
        · intro p hp; exact hm p (by simp [hp])

theorem any_pattern_bound (z : Fin 9) (l : List (Nat × Nat))
    (hs : (l.map Prod.fst).sum = 8-z.val)
    (hm : ∀ p ∈ l, 0 < p.1 ∧ 2*p.2 ≤ p.1) : dimFor l ≤ bound (28-zerosFor z l) := by
  have h := List.all_eq_true.mp (enumeration z) l (classes_complete l _ _ hs (by omega) hm)
  simpa using h
'''

def generate(U,W):
    src=PRELUDE + matrix('coordinateChange',G)+matrix('eigenvectors',U)
    forms=[]
    for p in CARTAN:
        forms.append('['+', '.join(f'({lean(indices(t))}, 1)' for t in [p[:4],p[4:]])+']')
    src+='def cartanForms : List (List (List Nat × Int)) := ['+', '.join(forms)+']\n'
    src+='''def pairWeight (i : Fin 28) (k : Fin 7) : ℤ :=
  let p := pairs[i.val]!
  coordinateChange ⟨(p[0]!) % 8, Nat.mod_lt _ (by decide)⟩ k +
    coordinateChange ⟨(p[1]!) % 8, Nat.mod_lt _ (by decide)⟩ k

/-- The signed Cartan coordinates span the trace-zero hyperplane. -/
theorem coordinate_orthogonal : coordinateChange.transpose * coordinateChange = (8 : ℤ) • 1 := by
'''+COMPUTE+'''theorem coordinate_trace : ∀ k : Fin 7, ∑ i, coordinateChange i k = 0 := by
  intro k
  unfold coordinateChange readMatrix
  simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]
  revert k
  decide +kernel

theorem eigenvectors_orthogonal : eigenvectors.transpose * eigenvectors = (4 : ℤ) • 1 := by
'''+COMPUTE
    # Cache the actual exterior matrices by a single evaluation per entry first.
    flat_blocks=[flatten([indices(p[:4]),indices(p[4:])]).tolist() for p in CARTAN]
    src+='private def flatData : List (List (List ℤ)) := '+lean(flat_blocks)+'\n'
    src+='''private theorem flat_correct (k : Fin 7) : flatten cartanForms[k.val]! = readMatrix (flatData[k.val]!) := by
  ext i j
  revert k i j
  decide +kernel

/-- In the same integral eigenbasis, twice each eigenvalue is the sum of its two sign rows. -/
theorem simultaneous_eigenbasis (k : Fin 7) :
    (2 : ℤ) • (flatten cartanForms[k.val]! * eigenvectors) =
      eigenvectors * Matrix.diagonal (fun i => pairWeight i k) := by
  rw [flat_correct]
  ext i j
  revert k i j
  simp only [Matrix.mul_apply, Fin.sum_univ_eq_sum_range, Matrix.smul_apply, smul_eq_mul]
  decide +kernel
'''
    src+=PATTERN
    src+='''
-- Sparse bivectors are lists of (basis index, coefficient). The following functions
-- evaluate an exterior product directly, without searching for pivot columns in Lean.
def sparseColumn (v : List (Nat × ℤ)) (i : Nat) : ℤ :=
  (v.map fun p => if p.1 == i then p.2 else 0).sum

def wedgeCoeff (t : List Nat) (u v : List (Nat × ℤ)) : ℤ :=
  (u.map fun a => (v.map fun b =>
    let ij := pairs[a.1]! ++ pairs[b.1]!
    if ij.all (fun x => t.contains x) then a.2 * b.2 * wedgeSign ij else 0).sum).sum
'''
    for n,terms in CRITICAL.items():
        K,pivs,cols,R,N=tangent(terms)
        sparse=['['+', '.join(f'({j},{K[j,i]})' for j in range(28) if K[j,i])+']' for i in range(K.cols)]
        src+=f'\ndef basis{n} : List (List (Nat × ℤ)) := ['+', '.join(sparse)+']\n'
        src+=f'def kernel{n} : Matrix (Fin 28) (Fin 14) ℤ := fun i j => sparseColumn basis{n}[j.val]! i.val\n'
        src+=f'private def products{n} : List (Nat × Nat) := '+pair_list(pivs)+'\n'
        src+=f'private def columns{n} : List (List Nat) := '+lean(cols)+'\n'
        src+=f'def tangentMinor{n} : Matrix (Fin 28) (Fin 28) ℤ := fun i j =>\n  let p := products{n}[i.val]!\n  wedgeCoeff columns{n}[j.val]! basis{n}[p.1]! basis{n}[p.2]!\n'
        src+=matrix(f'inverse{n}',R)+matrix(f'table{n}',N)+matrix(f'flat{n}',flatten([indices(t) for t in terms]))
        src+=f'''theorem kernel_certificate{n} : flatten orbit{n} * kernel{n} = 0 := by
  have h : flatten orbit{n} = flat{n} := by ext i j; revert i j; decide +kernel
  rw [h]
'''+COMPUTE
        src+=f'''theorem tangent_minor_invertible{n} : tangentMinor{n} * inverse{n} = 1 := by
  have h : tangentMinor{n} = table{n} := by ext i j; revert i j; decide +kernel
  rw [h]
'''+COMPUTE
    for name in ['coordinate_orthogonal','coordinate_trace','eigenvectors_orthogonal','simultaneous_eigenbasis','classes_complete','any_pattern_bound','kernel_certificate14','tangent_minor_invertible14','kernel_certificate17','tangent_minor_invertible17']:src+=f'#print axioms {name}\n'
    src+='end N12Cartan\n'
    (HERE.parents[1]/'lean'/'N12Cartan.lean').write_text(src,encoding='utf8')

def main():
    p=argparse.ArgumentParser();p.add_argument('--write-lean',action='store_true');args=p.parse_args()
    U,W=cartan();count,k=cartan_dimension_table();assert k==[0]*12+[1]*6+[2]*4+[3]*2+[4]*2+[5,6,7]
    data={'sign_rows':[list(map(int,row)) for row in G.tolist()],'cartan_forms':CARTAN,'multiplicity_patterns':count,'cartan_dimension_bounds':k,'tangent_cases':{}}
    nil=json.loads((HERE.parent/'nilpotent'/'nilpotent_ranks.json').read_text(encoding='utf8'))
    assert sorted(c['id'] for c in nil)==list(range(1,95))
    data['nilcone_dimension_bounds']=[max([0]+[c['orbit_dimension'] for c in nil if c['rank']<=r]) for r in range(29)]
    assert all(data['nilcone_dimension_bounds'][r]+k[r]<3*r for r in range(1,24) if r!=14)
    assert sorted(c['id'] for c in nil if c['rank']<=14 and c['orbit_dimension']>=41)==[14,17]
    assert data['nilcone_dimension_bounds'][14]==42 and k[14]==1
    for n,terms in CRITICAL.items():
        K,pivs,cols,R,N=tangent(terms);data['tangent_cases'][n]={'flat_rank':28-K.cols,'tangent_wedge_minor_size':R.rows,'tangent_wedge_minor_det':str(N.det())}
    (HERE/'mixed_certificate.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8');print(count,k,data['tangent_cases'])
    if args.write_lean:generate(U,W)

if __name__=='__main__':main()
