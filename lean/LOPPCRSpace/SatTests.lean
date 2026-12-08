import LOPPCRSpace.StatementTests

/-!
# Unit tests T2: unsatisfiability and the number of linear orders

`n = 2` by direct enumeration of assignments. `n = 3` through the bijection of
`Assignment (OPair 3)` with `Bool⁶` (direct enumeration of the function type is too slow
for `decide`). Detection: dropping the transitivity clauses makes `LOP 3` satisfiable (the
two 3-cycles); a sign error in the transitivity clauses changes the count `6`.
-/

namespace LOPPCRSpace

open Finset


/-- The three narrow groups. -/
def narrowClauses (n : ℕ) : Finset (Clause (OPair n)) :=
  linClauses n ∪ antiClauses n ∪ transClauses n

/-! ## n = 2 -/

theorem narrow_count_two :
    (univ.filter fun α : Assignment (OPair 2) => ∀ C ∈ narrowClauses 2, ClauseSat C α).card
      = 2 := by
  decide

theorem LOP_two_unsat : ∀ α : Assignment (OPair 2), ¬ ∀ C ∈ LOP 2, ClauseSat C α := by
  decide

theorem OP_two_unsat : ∀ α : Assignment (OPair 2), ¬ ∀ C ∈ OP 2, ClauseSat C α := by
  decide

/-! ## n = 3 -/

/-- Six Booleans. -/
abbrev B6 : Type := Bool × Bool × Bool × Bool × Bool × Bool

/-- The assignment of six Booleans (values of `x₀₁, x₁₀, x₀₂, x₂₀, x₁₂, x₂₁`). -/
def enc3 (b : B6) : Assignment (OPair 3) := fun p =>
  if p = xv 0 1 then b.1 else if p = xv 1 0 then b.2.1 else if p = xv 0 2 then b.2.2.1
  else if p = xv 2 0 then b.2.2.2.1 else if p = xv 1 2 then b.2.2.2.2.1 else b.2.2.2.2.2

/-- The six values of an assignment. -/
def dec3 (α : Assignment (OPair 3)) : B6 :=
  (α (xv 0 1), α (xv 1 0), α (xv 0 2), α (xv 2 0), α (xv 1 2), α (xv 2 1))

theorem opair_three_cases (p : OPair 3) :
    p = xv 0 1 ∨ p = xv 1 0 ∨ p = xv 0 2 ∨ p = xv 2 0 ∨ p = xv 1 2 ∨ p = xv 2 1 := by
  revert p
  decide

theorem enc3_dec3 (α : Assignment (OPair 3)) : enc3 (dec3 α) = α := by
  funext p
  rcases opair_three_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [enc3, dec3, xv]

theorem dec3_enc3 (b : B6) : dec3 (enc3 b) = b := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  simp only [dec3, enc3]
  decide +revert

/-- `Assignment (OPair 3) ≃ Bool⁶`. -/
def equiv3 : B6 ≃ Assignment (OPair 3) where
  toFun := enc3
  invFun := dec3
  left_inv := dec3_enc3
  right_inv := enc3_dec3

theorem forall_assign3 {P : Assignment (OPair 3) → Prop} (h : ∀ b : B6, P (enc3 b)) :
    ∀ α, P α := fun α => enc3_dec3 α ▸ h (dec3 α)

theorem count_assign3 (P : Assignment (OPair 3) → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter fun b : B6 => P (enc3 b)).card := by
  rw [← Finset.card_map equiv3.toEmbedding]
  congr 1
  ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply]
  constructor
  · intro h
    exact ⟨dec3 α, by rw [enc3_dec3]; exact h, enc3_dec3 α⟩
  · rintro ⟨b, hb, rfl⟩
    exact hb

@[simp] theorem enc3_01 (b : B6) : enc3 b (xv 0 1) = b.1 := by
  simp (config := { decide := true }) [enc3]
@[simp] theorem enc3_10 (b : B6) : enc3 b (xv 1 0) = b.2.1 := by
  simp (config := { decide := true }) [enc3]
@[simp] theorem enc3_02 (b : B6) : enc3 b (xv 0 2) = b.2.2.1 := by
  simp (config := { decide := true }) [enc3]
@[simp] theorem enc3_20 (b : B6) : enc3 b (xv 2 0) = b.2.2.2.1 := by
  simp (config := { decide := true }) [enc3]
@[simp] theorem enc3_12 (b : B6) : enc3 b (xv 1 2) = b.2.2.2.2.1 := by
  simp (config := { decide := true }) [enc3]
@[simp] theorem enc3_21 (b : B6) : enc3 b (xv 2 1) = b.2.2.2.2.2 := by
  simp (config := { decide := true }) [enc3]

theorem narrow_three_eq : narrowClauses 3 =
    {{(xv 0 1, true), (xv 1 0, true)}, {(xv 0 2, true), (xv 2 0, true)},
      {(xv 1 2, true), (xv 2 1, true)},
      {(xv 0 1, false), (xv 1 0, false)}, {(xv 0 2, false), (xv 2 0, false)},
      {(xv 1 2, false), (xv 2 1, false)},
      {(xv 0 1, false), (xv 1 2, false), (xv 0 2, true)},
      {(xv 0 2, false), (xv 2 1, false), (xv 0 1, true)},
      {(xv 1 0, false), (xv 0 2, false), (xv 1 2, true)},
      {(xv 1 2, false), (xv 2 0, false), (xv 1 0, true)},
      {(xv 2 0, false), (xv 0 1, false), (xv 2 1, true)},
      {(xv 2 1, false), (xv 1 0, false), (xv 2 0, true)}} := by
  decide

theorem OP_three_eq : OP 3 =
    {{(xv 0 1, false), (xv 1 0, false)}, {(xv 0 2, false), (xv 2 0, false)},
      {(xv 1 2, false), (xv 2 1, false)},
      {(xv 0 1, false), (xv 1 2, false), (xv 0 2, true)},
      {(xv 0 2, false), (xv 2 1, false), (xv 0 1, true)},
      {(xv 1 0, false), (xv 0 2, false), (xv 1 2, true)},
      {(xv 1 2, false), (xv 2 0, false), (xv 1 0, true)},
      {(xv 2 0, false), (xv 0 1, false), (xv 2 1, true)},
      {(xv 2 1, false), (xv 1 0, false), (xv 2 0, true)},
      {(xv 0 1, true), (xv 0 2, true)}, {(xv 1 0, true), (xv 1 2, true)},
      {(xv 2 0, true), (xv 2 1, true)}} := by
  decide

theorem without_trans_three_eq : linClauses 3 ∪ antiClauses 3 ∪ wideClauses 3 =
    {{(xv 0 1, true), (xv 1 0, true)}, {(xv 0 2, true), (xv 2 0, true)},
      {(xv 1 2, true), (xv 2 1, true)},
      {(xv 0 1, false), (xv 1 0, false)}, {(xv 0 2, false), (xv 2 0, false)},
      {(xv 1 2, false), (xv 2 1, false)},
      {(xv 0 1, true), (xv 0 2, true)}, {(xv 1 0, true), (xv 1 2, true)},
      {(xv 2 0, true), (xv 2 1, true)}} := by
  decide

theorem LOP_three_unsat : ∀ α : Assignment (OPair 3), ¬ ∀ C ∈ LOP 3, ClauseSat C α := by
  refine forall_assign3 ?_
  rw [LOP_three_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, ClauseSat, enc3_01, enc3_10, enc3_02, enc3_20, enc3_12,
    enc3_21]
  decide

theorem OP_three_unsat : ∀ α : Assignment (OPair 3), ¬ ∀ C ∈ OP 3, ClauseSat C α := by
  refine forall_assign3 ?_
  rw [OP_three_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, ClauseSat, enc3_01, enc3_10, enc3_02, enc3_20, enc3_12,
    enc3_21]
  decide

theorem narrow_count_three :
    (univ.filter fun α : Assignment (OPair 3) => ∀ C ∈ narrowClauses 3, ClauseSat C α).card
      = 6 := by
  rw [count_assign3, narrow_three_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, ClauseSat, enc3_01, enc3_10, enc3_02, enc3_20, enc3_12,
    enc3_21]
  decide

/-! ## Detection -/

/-- Without the transitivity clauses, `LOP 3` is satisfiable (the 3-cycle `0 ≺ 1 ≺ 2 ≺ 0`). -/
theorem LOP_three_without_trans_sat :
    ∃ α : Assignment (OPair 3),
      ∀ C ∈ linClauses 3 ∪ antiClauses 3 ∪ wideClauses 3, ClauseSat C α := by
  refine ⟨enc3 (false, true, true, false, false, true), ?_⟩
  rw [without_trans_three_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, ClauseSat, enc3_01, enc3_10, enc3_02, enc3_20, enc3_12,
    enc3_21]
  decide

/-- Transitivity clauses with the sign of the conclusion flipped
(`¬x_ij ∨ ¬x_jk ∨ ¬x_ik`): only the two 3-cycles satisfy the narrow groups, not `6`. -/
theorem wrong_trans_count :
    (univ.filter fun b : B6 =>
      (∀ C ∈ ({{(xv 0 1, true), (xv 1 0, true)}, {(xv 0 2, true), (xv 2 0, true)},
        {(xv 1 2, true), (xv 2 1, true)},
        {(xv 0 1, false), (xv 1 0, false)}, {(xv 0 2, false), (xv 2 0, false)},
        {(xv 1 2, false), (xv 2 1, false)},
        {(xv 0 1, false), (xv 1 2, false), (xv 0 2, false)},
        {(xv 0 2, false), (xv 2 1, false), (xv 0 1, false)},
        {(xv 1 0, false), (xv 0 2, false), (xv 1 2, false)},
        {(xv 1 2, false), (xv 2 0, false), (xv 1 0, false)},
        {(xv 2 0, false), (xv 0 1, false), (xv 2 1, false)},
        {(xv 2 1, false), (xv 1 0, false), (xv 2 0, false)}} : Finset (Clause (OPair 3))),
        ClauseSat C (enc3 b))).card = 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, ClauseSat, enc3_01, enc3_10, enc3_02, enc3_20, enc3_12,
    enc3_21]
  decide

end LOPPCRSpace
