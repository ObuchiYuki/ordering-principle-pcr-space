import LOPPCRSpace.MainTerm

/-!
# Unit tests: refutations exist (the definitions are not vacuous), `n = 2`

* T3. A semantic refutation of `OP 2` in term space `1` : `W_0`, the
  antisymmetry clause, `W_1`. Hence one of `LOP 2`. No semantic or PCR refutation of
  `LOP 2` in space `0` (theorem L).
* T4. Over every field, a PCR refutation of `OP 2` (hence of `LOP 2`) in the rules of
  `Statement.lean`: `x̄₀₁`, `x₀₁ + x̄₀₁ − 1` give `x₀₁ − 1`; times `x₁₀`, with `x₀₁x₁₀`,
  gives `x₁₀`; with `x₁₀ + x̄₁₀ − 1` and `x̄₁₀` gives `1`. Memory grows (no erasure); the
  space is that of the last configuration.
-/

namespace LOPPCRSpace

set_option linter.unusedSectionVars false

open Finset MvPolynomial

namespace RefTest

/-- `x₀₁`. -/
def p01 : OPair 2 := ⟨(0, 1), by decide⟩
/-- `x₁₀`. -/
def p10 : OPair 2 := ⟨(1, 0), by decide⟩

theorem hW0 : wideClause 2 0 = {(p01, true)} := by decide
theorem hW1 : wideClause 2 1 = {(p10, true)} := by decide

/-- The antisymmetry clause `¬x₀₁ ∨ ¬x₁₀`. -/
def anti01 : Clause (OPair 2) := {(p01, false), (p10, false)}

theorem hW0_mem : wideClause 2 0 ∈ OP 2 := by decide
theorem hW1_mem : wideClause 2 1 ∈ OP 2 := by decide
theorem hA_mem : anti01 ∈ OP 2 := by decide

/-! ## T3 -/

/-- The sets of the semantic refutation. -/
def semS : ℕ → Set (Assignment (OPair 2))
  | 0 => Set.univ
  | 1 => {α | α p01 = true}
  | 2 => {α | α p10 = false}
  | _ => ∅

/-- The dictionaries. -/
def semD : ℕ → Finset (Monomial (OPair 2))
  | 1 => {{(p01, true)}}
  | 2 => {{(p10, false)}}
  | _ => ∅

theorem monoHolds_single (l : OPair 2 × Bool) (α : Assignment (OPair 2)) :
    MonoHolds {l} α ↔ α l.1 = l.2 := by
  simp [MonoHolds]

/-- A semantic refutation of `OP 2` in term space `1`. -/
def semRefOP2 : SemanticRefutation (↑(OP 2) : Set (Clause (OPair 2))) 1 where
  len := 3
  S := semS
  dict := semD
  start := rfl
  finish := rfl
  step t ht := by
    interval_cases t
    · refine Or.inr ⟨wideClause 2 0, Finset.mem_coe.mpr hW0_mem, ?_⟩
      rintro α ⟨-, l, hl, h⟩
      rw [hW0, Finset.mem_singleton] at hl
      subst hl
      exact h
    · refine Or.inr ⟨anti01, Finset.mem_coe.mpr hA_mem, ?_⟩
      rintro α ⟨h1, l, hl, h⟩
      have h1' : α p01 = true := h1
      show α p10 = false
      simp only [anti01, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · rw [h1'] at h
        exact absurd h (by decide)
      · exact h
    · refine Or.inr ⟨wideClause 2 1, Finset.mem_coe.mpr hW1_mem, ?_⟩
      rintro α ⟨h2, l, hl, h⟩
      have h2' : α p10 = false := h2
      rw [hW1, Finset.mem_singleton] at hl
      subst hl
      rw [h2'] at h
      exact absurd h (by decide)
  dict_card t ht := by
    interval_cases t <;> simp [semD]
  cellUnion t ht := by
    interval_cases t
    · intro α β _ _
      trivial
    · intro α β hαβ hα
      have h := hαβ {(p01, true)} (by simp [semD])
      rw [monoHolds_single, monoHolds_single] at h
      exact h.mp hα
    · intro α β hαβ hα
      have h := hαβ {(p10, false)} (by simp [semD])
      rw [monoHolds_single, monoHolds_single] at h
      exact h.mp hα
    · intro α β _ hα
      exact absurd hα (Set.notMem_empty α)

theorem semantic_refutation_OP_two : Nonempty (SemanticRefutation (↑(OP 2) : Set (Clause (OPair 2))) 1) :=
  ⟨semRefOP2⟩

theorem semantic_refutation_LOP_two :
    Nonempty (SemanticRefutation (↑(LOP 2) : Set (Clause (OPair 2))) 1) :=
  ⟨semRefOP2.mono (by exact_mod_cast OP_subset_LOP 2)⟩

theorem no_semantic_refutation_LOP_two_zero :
    IsEmpty (SemanticRefutation (↑(LOP 2) : Set (Clause (OPair 2))) 0) :=
  ⟨fun R => by have := main_semantic 2 0 le_rfl R; omega⟩

theorem no_pcr_refutation_LOP_two_zero (F : Type*) [Field F] [DecidableEq F] :
    IsEmpty (PCRRefutation F (cnfAxioms F (↑(LOP 2) : Set (Clause (OPair 2)))) 0) :=
  ⟨fun R => by have := main_PCR_univ F 2 0 le_rfl R; omega⟩

/-! ## T4 -/

section PCR

variable (F : Type*) [Field F] [DecidableEq F]

/-- `x̄₀₁` (the clause `W_0`). -/
noncomputable def pA : Poly F (OPair 2) := clausePoly F (wideClause 2 0)
/-- `x̄₁₀` (the clause `W_1`). -/
noncomputable def pB : Poly F (OPair 2) := clausePoly F (wideClause 2 1)
/-- `x₀₁ x₁₀` (the antisymmetry clause). -/
noncomputable def pAB : Poly F (OPair 2) := clausePoly F anti01
/-- `x₀₁ + x̄₀₁ − 1`. -/
noncomputable def cA : Poly F (OPair 2) := X (Sum.inl p01) + X (Sum.inr p01) - 1
/-- `x₁₀ + x̄₁₀ − 1`. -/
noncomputable def cB : Poly F (OPair 2) := X (Sum.inl p10) + X (Sum.inr p10) - 1

noncomputable def q3 : Poly F (OPair 2) := (1 : F) • cA F + (-1 : F) • pA F
noncomputable def q4 : Poly F (OPair 2) := X (Sum.inl p10) * q3 F
noncomputable def q6 : Poly F (OPair 2) := (1 : F) • pAB F + (-1 : F) • q4 F
noncomputable def q9 : Poly F (OPair 2) := (1 : F) • cB F + (-1 : F) • q6 F
noncomputable def q10 : Poly F (OPair 2) := (1 : F) • pB F + (-1 : F) • q9 F

noncomputable def c1 : Finset (Poly F (OPair 2)) := insert (pA F) ∅
noncomputable def c2 : Finset (Poly F (OPair 2)) := insert (cA F) (c1 F)
noncomputable def c3 : Finset (Poly F (OPair 2)) := insert (q3 F) (c2 F)
noncomputable def c4 : Finset (Poly F (OPair 2)) := insert (q4 F) (c3 F)
noncomputable def c5 : Finset (Poly F (OPair 2)) := insert (pAB F) (c4 F)
noncomputable def c6 : Finset (Poly F (OPair 2)) := insert (q6 F) (c5 F)
noncomputable def c7 : Finset (Poly F (OPair 2)) := insert (pB F) (c6 F)
noncomputable def c8 : Finset (Poly F (OPair 2)) := insert (cB F) (c7 F)
noncomputable def c9 : Finset (Poly F (OPair 2)) := insert (q9 F) (c8 F)
noncomputable def c10 : Finset (Poly F (OPair 2)) := insert (q10 F) (c9 F)

/-- The configurations. -/
noncomputable def cfg : ℕ → Finset (Poly F (OPair 2))
  | 0 => ∅
  | 1 => c1 F
  | 2 => c2 F
  | 3 => c3 F
  | 4 => c4 F
  | 5 => c5 F
  | 6 => c6 F
  | 7 => c7 F
  | 8 => c8 F
  | 9 => c9 F
  | _ => c10 F

theorem pA_eq : pA F = X (Sum.inr p01) := by
  simp [pA, hW0, clausePoly, litFalsePoly]

theorem pB_eq : pB F = X (Sum.inr p10) := by
  simp [pB, hW1, clausePoly, litFalsePoly]

theorem pAB_eq : pAB F = X (Sum.inl p01) * X (Sum.inl p10) := by
  unfold pAB clausePoly anti01
  rw [Finset.prod_pair (by decide)]
  simp [litFalsePoly]

theorem q10_eq : q10 F = 1 := by
  simp only [q10, q9, q6, q4, q3, cA, cB, pA_eq, pB_eq, pAB_eq, one_smul, neg_smul]
  ring

theorem mem_ax_clause {C : Clause (OPair 2)} (hC : C ∈ OP 2) :
    clausePoly F C ∈ cnfAxioms F (↑(OP 2) : Set (Clause (OPair 2))) :=
  Or.inl (Or.inl ⟨C, Finset.mem_coe.mpr hC, rfl⟩)

theorem mem_ax_compl (p : OPair 2) :
    (X (Sum.inl p) + X (Sum.inr p) - 1 : Poly F (OPair 2)) ∈
      cnfAxioms F (↑(OP 2) : Set (Clause (OPair 2))) :=
  Or.inr ⟨p, rfl⟩

theorem cfg_subset (t : ℕ) (ht : t ≤ 10) : cfg F t ⊆ c10 F := by
  have h1 : c1 F ⊆ c2 F := Finset.subset_insert _ _
  have h2 : c2 F ⊆ c3 F := Finset.subset_insert _ _
  have h3 : c3 F ⊆ c4 F := Finset.subset_insert _ _
  have h4 : c4 F ⊆ c5 F := Finset.subset_insert _ _
  have h5 : c5 F ⊆ c6 F := Finset.subset_insert _ _
  have h6 : c6 F ⊆ c7 F := Finset.subset_insert _ _
  have h7 : c7 F ⊆ c8 F := Finset.subset_insert _ _
  have h8 : c8 F ⊆ c9 F := Finset.subset_insert _ _
  have h9 : c9 F ⊆ c10 F := Finset.subset_insert _ _
  interval_cases t
  · exact Finset.empty_subset _
  · exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans h9)))))))
  · exact h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans h9))))))
  · exact h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans h9)))))
  · exact h4.trans (h5.trans (h6.trans (h7.trans (h8.trans h9))))
  · exact h5.trans (h6.trans (h7.trans (h8.trans h9)))
  · exact h6.trans (h7.trans (h8.trans h9))
  · exact h7.trans (h8.trans h9)
  · exact h8.trans h9
  · exact h9
  · exact subset_refl _

theorem monomialSpace_mono {C D : Finset (Poly F (OPair 2))} (h : C ⊆ D) :
    monomialSpace F C ≤ monomialSpace F D :=
  Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ h)

/-- A PCR refutation of `OP 2` over `F`. -/
noncomputable def pcrRefOP2 :
    PCRRefutation F (cnfAxioms F (↑(OP 2) : Set (Clause (OPair 2)))) (monomialSpace F (c10 F)) where
  len := 10
  C := cfg F
  start := rfl
  finish := by
    show (1 : Poly F (OPair 2)) ∈ insert (q10 F) (c9 F)
    rw [q10_eq]
    exact Finset.mem_insert_self _ _
  step t ht := by
    interval_cases t
    · exact PCRStep.download ∅ (pA F) (mem_ax_clause F hW0_mem)
    · exact PCRStep.download (c1 F) (cA F) (mem_ax_compl F p01)
    · exact PCRStep.lincomb (c2 F) (cA F) (pA F) (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) 1 (-1)
    · exact PCRStep.mulVar (c3 F) (q3 F) (Finset.mem_insert_self _ _) (Sum.inl p10)
    · exact PCRStep.download (c4 F) (pAB F) (mem_ax_clause F hA_mem)
    · exact PCRStep.lincomb (c5 F) (pAB F) (q4 F) (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) 1 (-1)
    · exact PCRStep.download (c6 F) (pB F) (mem_ax_clause F hW1_mem)
    · exact PCRStep.download (c7 F) (cB F) (mem_ax_compl F p10)
    · exact PCRStep.lincomb (c8 F) (cB F) (q6 F) (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) 1 (-1)
    · exact PCRStep.lincomb (c9 F) (pB F) (q9 F)
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        (Finset.mem_insert_self _ _) 1 (-1)
  space t ht := monomialSpace_mono F (cfg_subset F t ht)

theorem pcr_refutation_OP_two : ∃ s, Nonempty
    (PCRRefutation F (cnfAxioms F (↑(OP 2) : Set (Clause (OPair 2)))) s) :=
  ⟨_, ⟨pcrRefOP2 F⟩⟩

/-- An `OP 2` refutation is an `LOP 2` refutation (the axioms grow). -/
theorem pcr_refutation_LOP_two : ∃ s, Nonempty
    (PCRRefutation F (cnfAxioms F (↑(LOP 2) : Set (Clause (OPair 2)))) s) := by
  have hax : cnfAxioms F (↑(OP 2) : Set (Clause (OPair 2))) ⊆
      cnfAxioms F (↑(LOP 2) : Set (Clause (OPair 2))) := by
    rintro p ((⟨C, hC, rfl⟩ | h) | h)
    · exact Or.inl (Or.inl ⟨C, by exact_mod_cast OP_subset_LOP 2 (by exact_mod_cast hC), rfl⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hstep : ∀ {C C'}, PCRStep F (cnfAxioms F (↑(OP 2) : Set (Clause (OPair 2)))) C C' →
      PCRStep F (cnfAxioms F (↑(LOP 2) : Set (Clause (OPair 2)))) C C' := by
    intro C C' h
    cases h with
    | download p hp => exact PCRStep.download _ p (hax hp)
    | lincomb p q hp hq a b => exact PCRStep.lincomb _ p q hp hq a b
    | mulVar p hp i => exact PCRStep.mulVar _ p hp i
    | erase p => exact PCRStep.erase _ p
  let R := pcrRefOP2 F
  refine ⟨monomialSpace F (c10 F), ⟨?_⟩⟩
  exact
    { len := R.len
      C := R.C
      start := R.start
      finish := R.finish
      step := fun t ht => hstep (R.step t ht)
      space := R.space }

end PCR

end RefTest

end LOPPCRSpace
