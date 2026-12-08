import LOPPCRSpace.Statement
import LOPPCRSpace.Main

/-!
# Theorem L in term space, for `OP n` in semantic form, and over any universe

The reduction `toSemantic` already uses the dictionary of terms (`dictOf`), whose size is
the term space; so a PCR refutation in term space `s` gives a semantic refutation in term
space `s`. A refutation in distinct exponent vectors `s` has term space at most `s`.
-/

namespace LOPPCRSpace

set_option linter.unusedSectionVars false

universe u

section Term

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Type*) [Field F] [DecidableEq F]

theorem termOfExp_eq_monoOfExp : (termOfExp : (PCRVar ι →₀ ℕ) → Monomial ι) = monoOfExp :=
  rfl

theorem card_dictOf_eq_termSpace (C : Finset (Poly F ι)) :
    (dictOf F C).card = termSpace F C := by
  rfl

theorem termSpace_le_monomialSpace (C : Finset (Poly F ι)) :
    termSpace F C ≤ monomialSpace F C :=
  Finset.card_image_le

/-- The semantic refutation of a PCR refutation in term space. -/
noncomputable def toSemanticTerm (Φ : Set (Clause ι)) (s : ℕ)
    (R : PCRTermRefutation F (cnfAxioms F Φ) s) : SemanticRefutation Φ s where
  len := R.len
  S t := zeroSet F (R.C t)
  dict t := dictOf F (R.C t)
  start := by rw [R.start]; exact zeroSet_empty F
  finish := zeroSet_of_one_mem F R.finish
  step t ht := zeroSet_step F Φ (R.step t ht)
  dict_card t ht := (card_dictOf_eq_termSpace F _).le.trans (R.space t ht)
  cellUnion t _ := zeroSet_isCellUnion F _

/-- A refutation in distinct exponent vectors `s` is a refutation in term space `s`. -/
def PCRRefutation.toTerm {Ax : Set (Poly F ι)} {s : ℕ} (R : PCRRefutation F Ax s) :
    PCRTermRefutation F Ax s where
  len := R.len
  C := R.C
  start := R.start
  finish := R.finish
  step := R.step
  space t ht := (termSpace_le_monomialSpace F _).trans (R.space t ht)

end Term

/-- Theorem L for `OP n`, semantic form. -/
theorem main_semantic_OP : SemanticMainStatementOP := fun n s hn R =>
  main_semantic n s hn (R.mono (by exact_mod_cast OP_subset_LOP n))

/-- Theorem L in term space (GKT Definition 2.2), `LOP n`, any field in any universe. -/
theorem main_PCR_term : PCRTermSpaceMainStatement.{u} := fun F _ _ n s hn R =>
  main_semantic n s hn (toSemanticTerm F _ s R)

/-- Theorem L in term space, `OP n`, any field in any universe. -/
theorem main_PCR_term_OP : PCRTermSpaceMainStatementOP.{u} := fun F _ _ n s hn R =>
  main_semantic_OP n s hn (toSemanticTerm F _ s R)

/-- Theorem L in distinct exponent vectors, `LOP n`, any universe (corollary of the
term-space form). -/
theorem main_PCR_univ : PCRMainStatementUniv.{u} := fun F _ _ n s hn R =>
  main_PCR_term.{u} F n s hn (R.toTerm F)

/-- Theorem L in distinct exponent vectors, `OP n`, any universe. -/
theorem main_PCR_OP_univ : PCRMainStatementOPUniv.{u} := fun F _ _ n s hn R =>
  main_PCR_term_OP.{u} F n s hn (R.toTerm F)

end LOPPCRSpace
