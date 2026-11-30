import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace FourElectronCCD

/-- Increasing two-index determinants in four ordered orbitals: 12,13,14,23,24,34. -/
abbrev Pair := Fin 6

def complement : Pair → Pair := ![5,4,3,2,1,0]

def orientation {K : Type*} [Ring K] : Pair → K := ![1,-1,1,1,-1,1]

/-- Coefficients relevant to one ordered quadruple of virtual orbitals. -/
structure State (K : Type*) where
  ref : K
  double : Pair → Pair → K
  quad : K

variable {K : Type*} [Field K] [CharZero K]

def reference : State K := ⟨1, fun _ _ => 0, 0⟩

/-- Apply a doubles excitation to determinant coefficients. To reach the
selected quadruple, the occupied and virtual labels must each be complements. -/
def excite (D : Pair → Pair → K) (u : State K) : State K :=
  ⟨0, fun p q => u.ref * D p q,
   ∑ p : Pair, ∑ q : Pair, orientation p * orientation q *
     D p q * u.double (complement p) (complement q)⟩

/-- Reference-normalized exponential, in the four-hole sector. -/
def exponential (D : Pair → Pair → K) : State K :=
  let r : State K := reference
  let t := excite D r
  let tt := excite D t
  ⟨r.ref + t.ref + tt.ref / 2, fun i j => r.double i j + t.double i j + tt.double i j / 2,
   r.quad + t.quad + tt.quad / 2⟩

def wedge (a b : Pair → K) : K :=
  a 0*b 5 - a 1*b 4 + a 2*b 3 + a 3*b 2 - a 4*b 1 + a 5*b 0

omit [CharZero K] in
theorem triple_excitation_vanishes (D : Pair → Pair → K) (u : State K) :
    excite D (excite D (excite D u)) = ⟨0,fun _ _ => 0,0⟩ := by
  simp [excite]

theorem original_quadruple (D : Pair → Pair → K) :
    (exponential D).ref = 1 ∧ (exponential D).double = D ∧
    (exponential D).quad = wedge (D 0) (D 5) - wedge (D 1) (D 4) + wedge (D 2) (D 3) := by
  constructor
  · simp [exponential, reference, excite]
  constructor
  · funext i j; simp [exponential, reference, excite]
  · simp [exponential, reference, excite, Fin.sum_univ_succ, orientation, complement, wedge]
    ring

/-- The arithmetic sum of the proposed multidegrees, independently of their
geometric interpretation. The `+1` convention avoids natural subtraction. -/
def multidegreeSum (m s : ℕ) : ℕ := ∑ i ∈ Finset.range (m+1), 2 ^ min i s

theorem multidegree_sum (m s : ℕ) : multidegreeSum m s + 1 =
    (m - min m s + 2) * 2 ^ min m s := by
  induction m with
  | zero => simp [multidegreeSum]
  | succ n ih =>
    change (∑ i ∈ Finset.range (n+1+1), 2 ^ min i s) + 1 = _
    rw [Finset.sum_range_succ, Nat.add_right_comm]; change multidegreeSum n s + 1 + _ = _
    rw [ih]
    by_cases h : n < s
    · have h' : n+1 ≤ s := h
      simp [min_eq_left (Nat.le_of_lt h), min_eq_left h', pow_succ]; ring
    · have h' : s ≤ n := Nat.le_of_not_lt h
      rw [min_eq_right h', min_eq_right (by omega : s ≤ n+1)]
      have e : n + 1 - s + 2 = (n - s + 2) + 1 := by omega
      rw [e]; ring

theorem predicted_sum_eleven : multidegreeSum 126 35 = 3195455668223 := by
  have h := multidegree_sum 126 35
  norm_num at h
  omega

theorem predicted_sum_twelve : multidegreeSum 168 70 = 118059162071741130342399 := by
  have h := multidegree_sum 168 70
  norm_num at h
  omega

#print axioms predicted_sum_twelve
#print axioms triple_excitation_vanishes
#print axioms original_quadruple
#print axioms multidegree_sum
#print axioms predicted_sum_eleven
end FourElectronCCD
