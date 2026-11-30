"""Write the common Lean definitions and check Oeding's list of representatives."""
import json,itertools
from pathlib import Path
base=Path(__file__).resolve().parent
out=base.parents[1]/'lean'/'NilpotentTwelveBasic.lean'
rows=json.loads((base/'nilpotent_normal_forms.json').read_text())
assert len(rows)==94
s='''import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic.NormNum

namespace NilpotentTwelve

/-- Exterior basis indices are increasing, zero-based lists. The 28 bivectors follow
lexicographic order. The matrix uses vol(tau ∧ e_p ∧ e_q). -/
def pairs : List (List Nat) := '''+str(list(map(list,itertools.combinations(range(8),2))))+'''

def wedgeSign : List Nat → Int
  | [] => 1
  | a :: t => if a ∈ t then 0 else (-1 : Int) ^ (t.filter (· < a)).length * wedgeSign t

def flatten (tau : List (List Nat × Int)) : Matrix (Fin 28) (Fin 28) ℤ :=
  fun i j => (tau.map (fun (t, c) => c * wedgeSign (t ++ pairs[i.val]! ++ pairs[j.val]!))).sum

'''
for row in rows:
 terms=', '.join('('+str([int(k)-1 for k in b])+', '+str(a)+')' for a,b in row['terms']);s+=f'def orbit{row["id"]} : List (List Nat × Int) := [{terms}]\n'
s+='\nend NilpotentTwelve\n';out.write_text(s,encoding='utf8')
