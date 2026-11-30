"""Generate Lean's finite lookup and bounded-dimension implication for Table 10."""
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent

def build(modules, reps):
    ranks=json.loads((HERE/'nilpotent_ranks.json').read_text(encoding='utf8'))
    assert [r['id'] for r in ranks]==[r['id'] for r in reps]==list(range(1,95))
    def vec(v):return '!['+', '.join(map(str,v))+']'
    bounds=[max([0]+[r['orbit_dimension'] for r in ranks if r['rank']<=k]) for k in range(29)]
    s=''.join(f'import {module}\n' for module in modules)+'\nimport Mathlib.Tactic.FinCases\n\nnamespace NilpotentTwelve\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'
    s+='def listedOrbit : Fin 94 → List (List Nat × Int) := '+vec(f'orbit{r["id"]}' for r in ranks)+'\n'
    s+='def listedRank : Fin 94 → ℕ := '+vec(r['rank'] for r in ranks)+'\n'
    s+='def tableOrbitDimension : Fin 94 → ℕ := '+vec(r['source_dimension'] for r in reps)+'\n'
    s+='def nullconeDimensionBound : Fin 29 → ℕ := '+vec(bounds)+'\n\n'
    s+='''/-- The dimensions in this lookup are external orbit dimensions, checked independently
by FLINT from the infinitesimal action. All 94 pairing ranks entering the implication
are derived from the original exterior pairing in Lean. Index 0 is Oeding's orbit 1. -/
theorem allPairingRanks {K : Type*} [Field K] [CharZero K] (i : Fin 94) :
    ((flatten (listedOrbit i)).map (Int.castRingHom K)).rank = listedRank i := by
  fin_cases i
'''
    for r in ranks: s+=f'  · exact rank{r["id"]}\n'
    s+='''theorem table_rank_cutoff {K : Type*} [Field K] [CharZero K] (i : Fin 94) (r : Fin 29)
    (h : ((flatten (listedOrbit i)).map (Int.castRingHom K)).rank ≤ r.val) :
    tableOrbitDimension i ≤ nullconeDimensionBound r := by
  rw [allPairingRanks] at h
  have t : ∀ (x : Fin 94) (y : Fin 29), listedRank x ≤ y.val →
      tableOrbitDimension x ≤ nullconeDimensionBound y := by decide +kernel
  exact t i r h

#print axioms allPairingRanks
#print axioms table_rank_cutoff
end NilpotentTwelve
'''
    return s
