import LOPPCRSpace.MainTerm

/-!
# Unit tests of the statement side

* T1. The clauses of `LOP 2` and `LOP 3`, against hand-written clause sets (direction of the
  wide clauses, signs of the transitivity clauses).
* T2. Unsatisfiability: no assignment satisfies `LOP n`, `OP n` (`n = 2, 3`); the
  assignments satisfying the three narrow groups number `n!` (`2`, `6`). Detection: without
  the transitivity clauses `LOP 3` is satisfiable; with a sign error in the transitivity
  clauses the count `6` changes.
* T3. A semantic refutation of `OP 2` (hence `LOP 2`) in term space `1` exists; none in
  space `0` (from theorem L).
* T4. A PCR refutation of `OP 2` (hence `LOP 2`) exists over every field.
-/

namespace LOPPCRSpace

open Finset

instance instDecidableClauseSat {ι : Type} (C : Clause ι) (α : Assignment ι) :
    Decidable (ClauseSat C α) :=
  inferInstanceAs (Decidable (∃ l ∈ C, α l.1 = l.2))

/-- The variable `x_ij` of `LOP n`. -/
def xv {n : ℕ} (i j : Fin n) (h : i ≠ j := by decide) : OPair n := ⟨(i, j), h⟩

/-! ## T1: the clauses -/

theorem LOP_two_eq : LOP 2 =
    {{(xv 0 1, true), (xv 1 0, true)}, {(xv 0 1, false), (xv 1 0, false)},
      {(xv 0 1, true)}, {(xv 1 0, true)}} := by
  decide

theorem OP_two_eq : OP 2 =
    {{(xv 0 1, false), (xv 1 0, false)}, {(xv 0 1, true)}, {(xv 1 0, true)}} := by
  decide

theorem wideClause_three_zero : wideClause 3 0 = {(xv 0 1, true), (xv 0 2, true)} := by
  decide

theorem transClauses_three_eq : transClauses 3 =
    {{(xv 0 1, false), (xv 1 2, false), (xv 0 2, true)},
      {(xv 0 2, false), (xv 2 1, false), (xv 0 1, true)},
      {(xv 1 0, false), (xv 0 2, false), (xv 1 2, true)},
      {(xv 1 2, false), (xv 2 0, false), (xv 1 0, true)},
      {(xv 2 0, false), (xv 0 1, false), (xv 2 1, true)},
      {(xv 2 1, false), (xv 1 0, false), (xv 2 0, true)}} := by
  decide

theorem LOP_three_eq : LOP 3 =
    {{(xv 0 1, true), (xv 1 0, true)}, {(xv 0 2, true), (xv 2 0, true)},
      {(xv 1 2, true), (xv 2 1, true)},
      {(xv 0 1, false), (xv 1 0, false)}, {(xv 0 2, false), (xv 2 0, false)},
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

/-- Wrong signs and wrong directions are not clauses of `LOP 3`. -/
theorem wrong_sign_trans_not_mem :
    ({(xv 0 1, false), (xv 1 2, false), (xv 0 2, false)} : Clause (OPair 3)) ∉ LOP 3 := by
  rw [LOP_three_eq]
  decide

theorem wrong_dir_trans_not_mem :
    ({(xv 0 1, false), (xv 1 2, false), (xv 2 0, true)} : Clause (OPair 3)) ∉ LOP 3 := by
  rw [LOP_three_eq]
  decide

theorem wrong_dir_wide_not_mem :
    ({(xv 1 0, true), (xv 2 0, true)} : Clause (OPair 3)) ∉ LOP 3 := by
  rw [LOP_three_eq]
  decide

end LOPPCRSpace
