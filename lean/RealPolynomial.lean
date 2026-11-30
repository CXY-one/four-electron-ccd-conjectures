import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace RealWitness

/-- Primitive energy eliminant in the signed Plücker chart. -/
def F {K : Type*} [Field K] [CharZero K] (t : K) : K :=
  t^9 + 16*t^8 - 296*t^7 - 4589*t^6 + 24776*t^5 + 360666*t^4 -
  515036*t^3 - 7456845*t^2 - 2206789*t - 56688

end RealWitness
