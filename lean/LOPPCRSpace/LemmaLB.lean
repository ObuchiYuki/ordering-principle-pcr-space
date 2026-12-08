import LOPPCRSpace.Orders
import LOPPCRSpace.Graphic
import LOPPCRSpace.Reduction

/-!
# Houses, the compression lemma LB, and the dynamics

Paper: Sections 4.3–4.5.

* A killing 2-clause `¬[a₁ ≺ b₁] ∨ ¬[a₂ ≺ b₂]` on two pair literals.
* `φ` is well formed when its `2|φ|` supporting pairs are distinct, non-diagonal, and form
  a forest of `K_n` (pairwise distinct supporting pairs).
* The house `H(D, φ)`: linear orders whose minimum is outside `D` (all wide clauses of
  `D` hold) and which satisfy `φ`.

Stated here as propositions (proved in `LemmaLBProof.lean` and `OrderO2.lean`): `HouseNonemptyStatement` (from lemma O1),
`LemmaLBStatement` (the compression lemma, with the numeric hypothesis
`n ≥ 8 s + 2|φ| + 2` of Lemma 4.6). Proved here: the dynamics, i.e. both statements give
theorem L in its semantic form, hence in its PCR form (files `Reduction.lean`).
-/

namespace LOPPCRSpace

open Finset

variable {n : ℕ}

/-- The pair literal `[a ≺ b]` holds at `α` (as `x_ba = true`). -/
def PLitHolds (α : Assignment (OPair n)) (a b : Fin n) : Prop :=
  ∃ h : b ≠ a, α ⟨(b, a), h⟩ = true

variable (n) in
/-- A killing 2-clause `¬[a₁ ≺ b₁] ∨ ¬[a₂ ≺ b₂]`. -/
structure KillClause where
  a₁ : Fin n
  b₁ : Fin n
  a₂ : Fin n
  b₂ : Fin n
deriving DecidableEq

/-- The clause holds at `α`. -/
def KillClause.Sat (c : KillClause n) (α : Assignment (OPair n)) : Prop :=
  ¬ (PLitHolds α c.a₁ c.b₁ ∧ PLitHolds α c.a₂ c.b₂)

/-- The two supporting pairs. -/
def KillClause.supp (c : KillClause n) : Finset (Sym2 (Fin n)) :=
  {s(c.a₁, c.b₁), s(c.a₂, c.b₂)}

/-- The union of the supports. -/
def suppUnion (φ : Finset (KillClause n)) : Finset (Sym2 (Fin n)) := φ.biUnion KillClause.supp

/-- Well formed: `2|φ|` distinct non-diagonal supporting pairs (the two pairs of a clause
differ, supports of different clauses are disjoint) forming a forest of `K_n`. -/
def WellFormed (φ : Finset (KillClause n)) : Prop :=
  (∀ c ∈ φ, c.a₁ ≠ c.b₁ ∧ c.a₂ ≠ c.b₂ ∧ s(c.a₁, c.b₁) ≠ s(c.a₂, c.b₂)) ∧
  (∀ c ∈ φ, ∀ c' ∈ φ, c ≠ c' → Disjoint c.supp c'.supp) ∧
  grank (suppUnion φ) = (suppUnion φ).card

variable (n) in
/-- The house `H(D, φ)`. -/
def house (D : Finset (Fin n)) (φ : Finset (KillClause n)) : Set (Assignment (OPair n)) :=
  {α | α ∈ OrdWorld n ∧ (∀ d ∈ D, ClauseSat (wideClause n d) α) ∧ ∀ c ∈ φ, c.Sat α}

/-- `H(∅, φ) ≠ ∅` for well-formed `φ` (Lemma 4.5, from lemma O1). -/
def HouseNonemptyStatement : Prop :=
  ∀ (n : ℕ) (φ : Finset (KillClause n)), WellFormed φ → (house n ∅ φ).Nonempty

/-- The compression lemma LB (Lemma 4.6). -/
def LemmaLBStatement : Prop :=
  ∀ (n s : ℕ) (M : Finset (Monomial (OPair n))) (S : Set (Assignment (OPair n)))
    (j : Fin n) (φ : Finset (KillClause n)),
    M.card ≤ s → IsCellUnion M S → WellFormed φ → house n {j} φ ⊆ S →
    8 * s + 2 * φ.card + 2 ≤ n →
    ∃ φ' : Finset (KillClause n), WellFormed φ' ∧ φ'.card ≤ 2 * s ∧ house n ∅ φ' ⊆ S

theorem house_empty_eq (φ : Finset (KillClause n)) :
    house n ∅ φ = {α | α ∈ OrdWorld n ∧ ∀ c ∈ φ, c.Sat α} := by
  ext α
  simp [house]

theorem house_singleton_eq (j : Fin n) (φ : Finset (KillClause n)) :
    house n {j} φ = house n ∅ φ ∩ {α | ClauseSat (wideClause n j) α} := by
  ext α
  simp only [house, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_singleton, forall_eq,
    Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
  tauto

/-- The dynamics (proof of Theorem 4.8): the invariant at every time. -/
theorem dynamics (hLB : LemmaLBStatement) {n s : ℕ}
    (R : SemanticRefutation (↑(LOP n) : Set (Clause (OPair n))) s) (hn : 12 * s + 2 ≤ n) :
    ∀ t ≤ R.len, ∃ φ : Finset (KillClause n),
      WellFormed φ ∧ φ.card ≤ 2 * s ∧ house n ∅ φ ⊆ R.S t := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨∅, ?_, by simp, by rw [R.start]; exact Set.subset_univ _⟩
    refine ⟨by simp, by simp, ?_⟩
    simp only [suppUnion, Finset.biUnion_empty, Finset.card_empty]
    exact (graphicRank n).empty
  | succ t ih =>
    intro ht
    obtain ⟨φ, hwf, hcard, hsub⟩ := ih (Nat.le_of_succ_le ht)
    rcases R.step t (Nat.lt_of_succ_le ht) with hle | ⟨C, hC, hCsub⟩
    · exact ⟨φ, hwf, hcard, hsub.trans hle⟩
    · have hC' : C ∈ LOP n := by exact_mod_cast hC
      by_cases hW : C ∈ wideClauses n
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hW
        have hj : house n {j} φ ⊆ R.S (t + 1) := by
          rw [house_singleton_eq]
          exact (Set.inter_subset_inter_left _ hsub).trans hCsub
        exact hLB n s (R.dict (t + 1)) (R.S (t + 1)) j φ (R.dict_card _ ht)
          (R.cellUnion _ ht) hwf hj (by omega)
      · refine ⟨φ, hwf, hcard, fun α hα => hCsub ⟨hsub hα, ?_⟩⟩
        exact ordWorld_sat_narrow hα.1 hC' hW

/-- Theorem L (semantic form) from lemma O1 and lemma LB. -/
theorem semantic_main_of (hO1 : HouseNonemptyStatement) (hLB : LemmaLBStatement) :
    SemanticMainStatement := by
  intro n s _ R
  by_contra hlt
  obtain ⟨φ, hwf, -, hsub⟩ := dynamics hLB R (by omega) R.len le_rfl
  obtain ⟨α, hα⟩ := hO1 n φ hwf
  have := hsub hα
  rw [R.finish] at this
  exact this

/-- Theorem L (PCR form, `LOP n` and `OP n`) from lemma O1 and lemma LB. -/
theorem pcr_main_of (hO1 : HouseNonemptyStatement) (hLB : LemmaLBStatement) :
    PCRMainStatement ∧ PCRMainStatementOP :=
  ⟨pcr_main_of_semantic (semantic_main_of hO1 hLB),
    pcr_main_OP_of_semantic (semantic_main_of hO1 hLB)⟩

end LOPPCRSpace
