"""Build a sparse integer right inverse for an actual CCD wedge slice on C^7."""
from itertools import combinations
from pathlib import Path
import sympy as sp

ROOT=Path(__file__).resolve().parent.parent
pairs=list(combinations(range(7),2))
fours=list(combinations(range(7),4))
forms=[[(2,5),(1,4),(2,3)],[(1,2),(2,3),(3,5)],[(0,5),(4,6),(1,3)]]

def wedge_vector(a,b):
    t=a+b
    if len(set(t))<4:
        return {}
    return {fours.index(tuple(sorted(t))):(-1)**sum(x>y for i,x in enumerate(t) for y in t[i+1:])}

M=sp.zeros(35,63)
for j,support in enumerate(forms):
    for a in support:
        for i,b in enumerate(pairs):
            for row,v in wedge_vector(a,b).items(): M[row,21*j+i]+=v
_,pivot=M.rref(); assert len(pivot)==35
B=M[:,list(pivot)].inv(); assert all(z in (-1,0,1) for z in B)
R=sp.zeros(63,35)
for i,j in enumerate(pivot): R[j,:]=B[i,:]
assert M*R==sp.eye(35)

def lean(t):
    if isinstance(t,(tuple,list)):return '['+', '.join(map(lean,t))+']'
    return str(t)

head='''import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic.NormNum

namespace FourElectronSlice

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Indices are zero-based and the basis of each exterior power is increasing. -/
'''
head+=f'private def pairs : List (List ℕ) := {lean(pairs)}\nprivate def fours : List (List ℕ) := {lean(fours)}\n'
head+=f'def support : List (List (List ℕ)) := {lean(forms)}\n'
head+='''
private def wedgeEntry (row p q : List ℕ) : ℤ :=
  if p.any (fun a => q.contains a) || !(p++q).all (fun a => row.contains a) then 0
  else (-1 : ℤ) ^ ((p.map (fun a => (q.filter (· < a)).length)).sum)

/-- The coefficient matrix of B ↦ ∑ₕ Aₕ ∧ Bₕ for the displayed three forms. -/
def L : Matrix (Fin 35) (Fin 63) ℤ := fun i j =>
  (support[j.val / 21]!.map (fun p => wedgeEntry fours[i.val]! p pairs[j.val % 21]!)).sum
'''
head+=f'private def inverseRows : List (List ℤ) := {lean(R.tolist())}\n'
head+='''def rightInverse : Matrix (Fin 63) (Fin 35) ℤ := fun i j => (inverseRows[i.val]!).getD j.val 0

theorem right_inverse_identity : L * rightInverse = 1 := by
  ext i j
  revert i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_eq_sum_range]
  decide +kernel

/-- The wedge map at this rational A is split surjective over any commutative ring. -/
theorem right_inverse_over (K : Type*) [CommRing K] :
    L.map (Int.castRingHom K) * rightInverse.map (Int.castRingHom K) = 1 := by
  have h := congrArg (fun m : Matrix (Fin 35) (Fin 35) ℤ => m.map (Int.castRingHom K)) right_inverse_identity
  change (L * rightInverse).map (Int.castRingHom K) = (1 : Matrix (Fin 35) (Fin 35) ℤ).map (Int.castRingHom K) at h
  rw [Matrix.map_mul, Matrix.map_one (Int.castRingHom K) (map_zero _) (map_one _)] at h
  exact h

#print axioms right_inverse_identity
#print axioms right_inverse_over
end FourElectronSlice
'''
(ROOT/'lean/CCDSlice.lean').write_text(head,encoding='utf8')
print('rank',len(pivot),'nonzero entries of the integral right inverse',sum(z!=0 for z in R))
