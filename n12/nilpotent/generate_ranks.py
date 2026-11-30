"""Generate sparse pivot reconstructions and certificates for all nilpotent flattenings."""
from pathlib import Path
import json
import sympy as sp
from rank_table import build
from nilpotent_ranks import wedge_and_action

ROOT=Path(__file__).resolve().parents[2]
ROWS=json.loads(Path(__file__).with_name('nilpotent_normal_forms.json').read_text())
BASIS=range(28)

def column(matrix,col,labels):
    return '['+', '.join(f'({i}, {matrix[k,col]})' for k,i in enumerate(labels) if matrix[k,col])+']'


def emit(rec):
    m = sp.Matrix(wedge_and_action(rec['terms'])[0].tolist()); piv = m.rref()[1]
    c = m[:,list(piv)]; r=len(piv);rows=c.T.rref()[1];inv=c[list(rows),:].inv()
    d=sp.ilcm(*[x.q for x in inv]);u=d*inv; b=u*m[list(rows),:]
    assert (c*b==m*d and u*c[list(rows),:]==sp.eye(r)*d)
    k=rec['id'];s=f'''\nprivate def pivot{k} : Fin {r} → Fin 28 := ![{', '.join(map(str,piv))}]\nprivate def split{k} : Fin 28 → List (Fin {r} × ℤ) := ![{', '.join(column(b,j,range(r)) for j in BASIS)}]\nprivate def inverse{k} : Fin {r} → List (Fin 28 × ℤ) := ![{', '.join(column(u.T,j,rows) for j in range(r))}]\n'''
    s+=f'''private theorem checked{k} :
    (∀ i j, sparseApply (split{k} j) (fun l => flat{k} i (pivot{k} l)) = ({d} : ℤ) * flat{k} i j) ∧
    (∀ i j, sparseApply (inverse{k} i) (fun l => flat{k} l (pivot{k} j)) = if i = j then ({d} : ℤ) else 0) := by
  decide +kernel

theorem rank{k} {{K : Type*}} [Field K] [CharZero K] :
    ((flatten orbit{k}).map (Int.castRingHom K)).rank = {r} := by
  rw [matrix{k}]; exact sparse_rank flat{k} pivot{k} split{k} inverse{k} {d} (by decide) checked{k}.1 checked{k}.2
#print axioms rank{k}
'''
    wrapper=f'''private def flatData{k} : List (List ℤ) := {str(m.tolist())}
private def flat{k} : Matrix (Fin 28) (Fin 28) ℤ := fun i j => (flatData{k}[i.val]!).getD j.val 0
private theorem matrix{k} : flatten orbit{k} = flat{k} := by
  ext i j; revert i j; decide +kernel
'''
    return wrapper+s


def main():
    ids=list(range(1,95))
    header='import NilpotentTwelveRanks\n\nnamespace NilpotentTwelve\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    def wrap(ids): return header+''.join(emit(ROWS[k-1]) for k in ids)+'\nend NilpotentTwelve\n'
    modules=[]
    for offset in range(0,94,16):
        name=f'NilpotentTwelveBlock{offset//16+1}';modules.append(name)
        (ROOT/'lean'/f'{name}.lean').write_text(wrap(ids[offset:offset+16]),encoding='utf8')
    (ROOT/'lean'/'NilpotentTwelve.lean').write_text(build(modules,ROWS),encoding='utf8')

if __name__=='__main__':main()
