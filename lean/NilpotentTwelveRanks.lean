import NilpotentTwelveBasic

namespace NilpotentTwelve

/-- A sparse column. Repeated row indices, if present, add. -/
def sparseValue {k : Nat} (c : List (Fin k × ℤ)) (i : Fin k) : ℤ :=
  (c.map (fun z => if i = z.1 then z.2 else 0)).sum

def sparseApply {k : Nat} (c : List (Fin k × ℤ)) (f : Fin k → ℤ) : ℤ :=
  (c.map (fun z => f z.1 * z.2)).sum

private theorem sparseApply_eq {k : Nat} (c : List (Fin k × ℤ)) (f : Fin k → ℤ) :
    sparseApply c f = ∑ i, f i * sparseValue c i := by
  induction c with
  | nil => simp [sparseApply,sparseValue]
  | cons a l ih =>
    simp only [sparseApply, sparseValue, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp [mul_add, Finset.sum_add_distrib, mul_ite]

/-- Select the pivot columns and prove the rank from a reconstruction
of all columns and a scaled left inverse, both checked as integer identities. -/
theorem sparse_rank {m n r : ℕ} {K : Type*} [Field K] [CharZero K]
    (T : Matrix (Fin m) (Fin n) ℤ) (p : Fin r → Fin n)
    (B : Fin n → List (Fin r × ℤ)) (U : Fin r → List (Fin m × ℤ))
    (d : ℤ) (hd : d ≠ 0)
    (hB : ∀ i j, sparseApply (B j) (fun l => T i (p l)) = d * T i j)
    (hU : ∀ i j, sparseApply (U i) (fun l => T l (p j)) = if i = j then d else 0) :
    (T.map (Int.castRingHom K)).rank = r := by
  let C : Matrix (Fin m) (Fin r) ℤ := fun i j => T i (p j)
  let B' : Matrix (Fin r) (Fin n) ℤ := fun i j => sparseValue (B j) i
  let U' : Matrix (Fin r) (Fin m) ℤ := fun i j => sparseValue (U i) j
  let cast : ℤ →+* K := Int.castRingHom K
  have dn : (d : K) ≠ 0 := by exact_mod_cast hd
  have hb : C.map cast * B'.map cast = (d : K) • T.map cast := by
    rw [← Matrix.map_mul]; ext i j
    change cast (∑ l, T i (p l) * sparseValue (B j) l) = (d : K) * cast (T i j)
    rw [← sparseApply_eq, hB, map_mul]; rfl
  have hu : U'.map cast * C.map cast = (d : K) • 1 := by
    rw [← Matrix.map_mul]; ext i j
    change cast (∑ l, sparseValue (U i) l * T l (p j)) = (d : K) * (1 : Matrix (Fin r) (Fin r) K) i j
    simp_rw [mul_comm (sparseValue _ _)]
    rw [← sparseApply_eq, hU, Matrix.one_apply]
    split_ifs <;> simp [cast]
  let J : Matrix (Fin n) (Fin r) K := fun i j => if i = p j then 1 else 0
  have hj : T.map cast * J = C.map cast := by
    ext i j; simp [J,C,Matrix.mul_apply,Matrix.map_apply,mul_ite]
  have hbc : C.map cast * ((d : K)⁻¹ • B'.map cast) = T.map cast := by
    rw [Matrix.mul_smul, hb, smul_smul, inv_mul_cancel₀ dn, one_smul]
  have huc : ((d : K)⁻¹ • U'.map cast) * C.map cast = 1 := by
    rw [Matrix.smul_mul, hu, smul_smul, inv_mul_cancel₀ dn, one_smul]
  apply le_antisymm
  · rw [← hbc]; exact (Matrix.rank_mul_le_left _ _).trans (C.map cast).rank_le_width
  · have low := (Matrix.rank_mul_le_right ((d : K)⁻¹ • U'.map cast) (C.map cast)).trans
        (show (C.map cast).rank ≤ (T.map cast).rank by rw [← hj]; exact Matrix.rank_mul_le_left _ _)
    simpa [huc] using low

end NilpotentTwelve
