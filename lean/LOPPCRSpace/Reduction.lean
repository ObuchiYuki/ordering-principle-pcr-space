import LOPPCRSpace.Statement

/-!
# From PCR refutations of a CNF to semantic refutations

Paper: Lemma 4.1: the Boolean zero set of a configuration is a
union of cells of the dictionary of its distinct monomials; each rule preserves the zero
set or (download of a clause `C`) contains `S ∩ Sat(C)`. General CNF, any field.
-/

namespace LOPPCRSpace

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Type*) [Field F] [DecidableEq F]

/-- The Boolean point of an assignment: `x_i ↦ α i`, `x̄_i ↦ ¬ α i` (as `0/1 ∈ F`). -/
def boolPoint (α : Assignment ι) : PCRVar ι → F
  | Sum.inl i => if α i then 1 else 0
  | Sum.inr i => if α i then 0 else 1

/-- Common zeros of a configuration among the Boolean points. -/
def zeroSet (C : Finset (Poly F ι)) : Set (Assignment ι) :=
  {α | ∀ p ∈ C, MvPolynomial.eval (boolPoint F α) p = 0}

/-- A PCR monomial (exponent vector) read as a conjunction of literals. -/
def monoOfExp (d : PCRVar ι →₀ ℕ) : Monomial ι :=
  d.support.image (Sum.elim (fun i => (i, true)) (fun i => (i, false)))

/-- The dictionary of a configuration. -/
def dictOf (C : Finset (Poly F ι)) : Finset (Monomial ι) :=
  (C.biUnion fun p => p.support).image monoOfExp

theorem card_dictOf_le (C : Finset (Poly F ι)) : (dictOf F C).card ≤ monomialSpace F C :=
  Finset.card_image_le

theorem zeroSet_empty : zeroSet F (∅ : Finset (Poly F ι)) = Set.univ := by
  ext α
  simp [zeroSet]

theorem zeroSet_of_one_mem {C : Finset (Poly F ι)} (h : (1 : Poly F ι) ∈ C) :
    zeroSet F C = ∅ := by
  ext α
  simp only [zeroSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hα
  have := hα 1 h
  simp at this

/-- The literal of a PCR variable holds at `α`. -/
def LitHolds (α : Assignment ι) : PCRVar ι → Prop
  | Sum.inl i => α i = true
  | Sum.inr i => α i = false

theorem boolPoint_eq_ite (α : Assignment ι) (i : PCRVar ι) [Decidable (LitHolds α i)] :
    boolPoint F α i = if LitHolds α i then 1 else 0 := by
  rcases i with i | i
  · simp only [boolPoint, LitHolds]
    by_cases h : α i = true <;> simp [h]
  · simp only [boolPoint, LitHolds]
    by_cases h : α i = true <;> simp [h]

theorem monoHolds_monoOfExp_iff (d : PCRVar ι →₀ ℕ) (α : Assignment ι) :
    MonoHolds (monoOfExp d) α ↔ ∀ i ∈ d.support, LitHolds α i := by
  unfold MonoHolds monoOfExp
  rw [Finset.forall_mem_image]
  refine forall₂_congr fun i _ => ?_
  rcases i with i | i <;> rfl

open Classical in
theorem prod_boolPoint (d : PCRVar ι →₀ ℕ) (α : Assignment ι) :
    ∏ i ∈ d.support, boolPoint F α i ^ d i =
      if MonoHolds (monoOfExp d) α then 1 else 0 := by
  have hfac : ∀ i ∈ d.support, boolPoint F α i ^ d i = if LitHolds α i then 1 else 0 := by
    intro i hi
    have hpos : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    rw [boolPoint_eq_ite]
    split_ifs <;> simp [hpos]
  rw [Finset.prod_congr rfl hfac, Finset.prod_boole]
  simp only [monoHolds_monoOfExp_iff]
  split_ifs <;> rfl

/-- The zero set is a union of cells of the dictionary. -/
theorem zeroSet_isCellUnion (C : Finset (Poly F ι)) :
    IsCellUnion (dictOf F C) (zeroSet F C) := by
  classical
  intro α β hαβ hα p hp
  have hval : MvPolynomial.eval (boolPoint F β) p = MvPolynomial.eval (boolPoint F α) p := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [prod_boolPoint, prod_boolPoint]
    have hmem : monoOfExp d ∈ dictOf F C :=
      Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p, hp, hd⟩)
    simp only [hαβ _ hmem]
  rw [hval]
  exact hα p hp

theorem eval_litFalsePoly (α : Assignment ι) (l : ι × Bool) (hl : α l.1 = l.2) :
    MvPolynomial.eval (boolPoint F α) (litFalsePoly F l) = 0 := by
  rcases l with ⟨i, b⟩
  cases b <;> simp_all [litFalsePoly, boolPoint]

/-- A clause polynomial vanishes where the clause is satisfied. -/
theorem eval_clausePoly_of_sat (C : Clause ι) (α : Assignment ι) (hα : ClauseSat C α) :
    MvPolynomial.eval (boolPoint F α) (clausePoly F C) = 0 := by
  obtain ⟨l, hl, hsat⟩ := hα
  unfold clausePoly
  rw [map_prod]
  exact Finset.prod_eq_zero hl (eval_litFalsePoly F α l hsat)

theorem boolPoint_sq_sub (α : Assignment ι) (i : PCRVar ι) :
    boolPoint F α i ^ 2 - boolPoint F α i = 0 := by
  rcases i with i | i <;> simp only [boolPoint] <;> split_ifs <;> simp

theorem boolPoint_compl (α : Assignment ι) (i : ι) :
    boolPoint F α (Sum.inl i) + boolPoint F α (Sum.inr i) - 1 = 0 := by
  simp only [boolPoint]
  split_ifs <;> simp

/-- Each PCR step is a legal semantic step. -/
theorem zeroSet_step (Φ : Set (Clause ι)) {C C' : Finset (Poly F ι)}
    (hstep : PCRStep F (cnfAxioms F Φ) C C') :
    zeroSet F C ⊆ zeroSet F C' ∨
      ∃ D ∈ Φ, zeroSet F C ∩ {α | ClauseSat D α} ⊆ zeroSet F C' := by
  cases hstep with
  | download p hp =>
    rcases hp with (⟨D, hD, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · refine Or.inr ⟨D, hD, fun α hα => ?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact eval_clausePoly_of_sat F D α hα.2
      · exact hα.1 q hq
    · refine Or.inl fun α hα => ?_
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa using boolPoint_sq_sub F α i
      · exact hα q hq
    · refine Or.inl fun α hα => ?_
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa using boolPoint_compl F α i
      · exact hα q hq
  | lincomb p q hp hq a b =>
    refine Or.inl fun α hα => ?_
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [map_add, MvPolynomial.smul_eval, MvPolynomial.smul_eval, hα p hp, hα q hq]
      simp
    · exact hα r hr
  | mulVar p hp i =>
    refine Or.inl fun α hα => ?_
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · rw [map_mul, hα p hp, mul_zero]
    · exact hα r hr
  | erase p =>
    refine Or.inl fun α hα => ?_
    intro r hr
    exact hα r (Finset.mem_of_mem_erase hr)

/-- The semantic refutation of a PCR refutation. -/
noncomputable def toSemantic (Φ : Set (Clause ι)) (s : ℕ)
    (R : PCRRefutation F (cnfAxioms F Φ) s) : SemanticRefutation Φ s where
  len := R.len
  S t := zeroSet F (R.C t)
  dict t := dictOf F (R.C t)
  start := by rw [R.start]; exact zeroSet_empty F
  finish := zeroSet_of_one_mem F R.finish
  step t ht := zeroSet_step F Φ (R.step t ht)
  dict_card t ht := (card_dictOf_le F _).trans (R.space t ht)
  cellUnion t _ := zeroSet_isCellUnion F _

/-- A semantic refutation of a sub-formula is a semantic refutation of the formula. -/
def SemanticRefutation.mono {Φ Ψ : Set (Clause ι)} (hΦΨ : Φ ⊆ Ψ) {s : ℕ}
    (R : SemanticRefutation Φ s) : SemanticRefutation Ψ s where
  len := R.len
  S := R.S
  dict := R.dict
  start := R.start
  finish := R.finish
  step t ht := (R.step t ht).imp id fun ⟨C, hC, h⟩ => ⟨C, hΦΨ hC, h⟩
  dict_card := R.dict_card
  cellUnion := R.cellUnion

theorem OP_subset_LOP (n : ℕ) : OP n ⊆ LOP n := by
  intro C hC
  simp only [OP, LOP, Finset.mem_union] at hC ⊢
  tauto

/-- The PCR form follows from the semantic form. -/
theorem pcr_main_of_semantic (h : SemanticMainStatement) : PCRMainStatement := by
  intro F _ _ n s hn R
  exact h n s hn (toSemantic F _ s R)

/-- The `OP n` form follows from the semantic form for `LOP n`. -/
theorem pcr_main_OP_of_semantic (h : SemanticMainStatement) : PCRMainStatementOP := by
  intro F _ _ n s hn R
  exact h n s hn ((toSemantic F _ s R).mono (by exact_mod_cast OP_subset_LOP n))

end LOPPCRSpace
