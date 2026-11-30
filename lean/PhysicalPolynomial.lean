import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace PhysicalCCD

/-- Energy eliminant for the two-pair, four-orbital sharpness Hamiltonian. -/
def F {K : Type*} [Field K] (t : K) : K :=
  -13*t^8+312*t^7+13*t^6-40262*t^5+154881*t^4+1089956*t^3-
    7174245*t^2+10160586*t+2527236

end PhysicalCCD
