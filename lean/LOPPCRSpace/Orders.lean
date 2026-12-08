import LOPPCRSpace.Statement

/-!
# The world of linear orders

Paper: Section 2.3. A linear order on `Fin n` is given by an
injective key `k : Fin n → ℕ` (`a ≺ b` iff `k a < k b`). Its assignment reads
`x_ij = [j ≺ i]` (the identification of Section 2.3), so the wide clause
`W_i = ∨_{j ≠ i} x_ij` says "`i` is not the minimum". Every order satisfies the
linearity, antisymmetry and transitivity clauses.
-/

namespace LOPPCRSpace

open Finset

variable {n : ℕ}

/-- The assignment of a key: `x_ij = [k j < k i]`. -/
def assignOf (k : Fin n → ℕ) : Assignment (OPair n) := fun p => decide (k p.1.2 < k p.1.1)

variable (n) in
/-- The assignments of linear orders. -/
def OrdWorld : Set (Assignment (OPair n)) :=
  {α | ∃ k : Fin n → ℕ, Function.Injective k ∧ α = assignOf k}

theorem assignOf_apply (k : Fin n → ℕ) (p : OPair n) :
    assignOf k p = true ↔ k p.1.2 < k p.1.1 := by
  simp [assignOf]

theorem ordWorld_sat_lin {α : Assignment (OPair n)} (hα : α ∈ OrdWorld n)
    {C : Clause (OPair n)} (hC : C ∈ linClauses n) : ClauseSat C α := by
  obtain ⟨k, hk, rfl⟩ := hα
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hC
  have hne : k p.1.1 ≠ k p.1.2 := fun h => p.2 (hk h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨(p.swap, true), by simp, by simpa [OPair.swap, assignOf_apply] using h⟩
  · exact ⟨(p, true), by simp, by simpa [assignOf_apply] using h⟩

theorem ordWorld_sat_anti {α : Assignment (OPair n)} (hα : α ∈ OrdWorld n)
    {C : Clause (OPair n)} (hC : C ∈ antiClauses n) : ClauseSat C α := by
  obtain ⟨k, hk, rfl⟩ := hα
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hC
  by_cases h : k p.1.2 < k p.1.1
  · refine ⟨(p.swap, false), by simp, ?_⟩
    simp only [assignOf, OPair.swap]
    exact decide_eq_false (not_lt.mpr h.le)
  · exact ⟨(p, false), by simp, by simpa [assignOf] using h⟩

theorem ordWorld_sat_trans {α : Assignment (OPair n)} (hα : α ∈ OrdWorld n)
    {C : Clause (OPair n)} (hC : C ∈ transClauses n) : ClauseSat C α := by
  obtain ⟨k, hk, rfl⟩ := hα
  obtain ⟨⟨⟨p, q⟩, hpq⟩, -, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨-, hjj, hik⟩ := Finset.mem_filter.mp hpq
  simp only [transClause]
  by_cases h1 : k p.1.2 < k p.1.1
  · by_cases h2 : k q.1.2 < k q.1.1
    · refine ⟨(⟨(p.1.1, q.1.2), hik⟩, true), by simp, ?_⟩
      simp only [assignOf, decide_eq_true_eq]
      rw [hjj] at h1
      exact h2.trans h1
    · exact ⟨(q, false), by simp, by simpa [assignOf] using h2⟩
  · exact ⟨(p, false), by simp, by simpa [assignOf] using h1⟩

/-- Every linear order satisfies the narrow clauses of `LOP n`. -/
theorem ordWorld_sat_narrow {α : Assignment (OPair n)} (hα : α ∈ OrdWorld n)
    {C : Clause (OPair n)} (hC : C ∈ LOP n) (hW : C ∉ wideClauses n) : ClauseSat C α := by
  simp only [LOP, Finset.mem_union] at hC
  rcases hC with ((h | h) | h) | h
  · exact ordWorld_sat_lin hα h
  · exact ordWorld_sat_anti hα h
  · exact ordWorld_sat_trans hα h
  · exact absurd h hW

end LOPPCRSpace
