import LOPPCRSpace.OrderO2

/-!
# Items, deficiency, joint Rado representatives (lemma LB, steps (1)–(2))

Paper: Lemma 4.6, Steps 1–2. Adapted from the matroid part of the formal development
accompanying the companion note on Tseitin formulas, with the graphic matroid of `K_n` in
place of the cographic one.
-/

namespace LOPPCRSpace

open Finset
open MatroidRado

set_option linter.unusedSectionVars false

variable {n : ℕ}

section Items

variable (M0 : Finset (Monomial (OPair n))) (φ : Finset (KillClause n))

/-- Items: two copies of each monomial of the dictionary, one per old clause. -/
abbrev Item : Type _ := ({m // m ∈ M0} × Fin 2) ⊕ {c // c ∈ φ}

/-- All items, as an explicit finset. -/
def allItems : Finset (Item M0 φ) := (M0.attach ×ˢ Finset.univ).disjSum φ.attach

/-- Pairs of a monomial (the unordered pairs of its variables). -/
def monoVars (m : Monomial (OPair n)) : Finset (Sym2 (Fin n)) :=
  m.image fun l => s(l.1.1.1, l.1.1.2)

/-- Support of an item. -/
def itemSupp : Item M0 φ → Finset (Sym2 (Fin n))
  | Sum.inl (m, _) => monoVars m.1
  | Sum.inr c => c.1.supp

/-- `U(I)`. -/
def itemUnion (I : Finset (Item M0 φ)) : Finset (Sym2 (Fin n)) := I.biUnion (itemSupp M0 φ)

/-- Deficiency `f(I) = |I| − r(U(I))`. -/
noncomputable def deficiency (I : Finset (Item M0 φ)) : ℤ :=
  (I.card : ℤ) - (graphicRank n).r (itemUnion M0 φ I)

theorem exists_max_deficiency :
    ∃ J : Finset (Item M0 φ), ∀ I, deficiency M0 φ I ≤ deficiency M0 φ J := by
  have hmem : ∀ i, i ∈ allItems M0 φ := by
    intro i
    rcases i with ⟨m, k⟩ | c
    · simp [allItems]
    · simp [allItems]
  obtain ⟨J, -, hJ⟩ := Finset.exists_max_image (allItems M0 φ).powerset
    (deficiency M0 φ) ⟨∅, Finset.empty_mem_powerset _⟩
  exact ⟨J, fun I => hJ I (Finset.mem_powerset.mpr fun i _ => hmem i)⟩

variable {M0 φ}

/-- (1) A maximizer contains both copies of a monomial or neither. -/
theorem max_copies (J : Finset (Item M0 φ))
    (hJ : ∀ I, deficiency M0 φ I ≤ deficiency M0 φ J) (m : {m // m ∈ M0}) :
    (Sum.inl (m, 0) : Item M0 φ) ∈ J ↔ (Sum.inl (m, 1) : Item M0 φ) ∈ J := by
  classical
  have key : ∀ k k' : Fin 2, (Sum.inl (m, k) : Item M0 φ) ∈ J →
      (Sum.inl (m, k') : Item M0 φ) ∈ J := by
    intro k k' hk
    by_contra hk'
    have h1 := hJ (insert (Sum.inl (m, k')) J)
    have hU : itemUnion M0 φ (insert (Sum.inl (m, k')) J) = itemUnion M0 φ J := by
      unfold itemUnion
      rw [Finset.biUnion_insert]
      apply Finset.union_eq_right.mpr
      intro e he
      exact Finset.mem_biUnion.mpr ⟨_, hk, he⟩
    unfold deficiency at h1
    rw [hU, Finset.card_insert_of_notMem hk'] at h1
    push_cast at h1
    linarith
  exact ⟨key 0 1, key 1 0⟩

/-- Narrow monomials `a` (counted by their first copy) of a maximizer. -/
def narrowCount (J : Finset (Item M0 φ)) : ℕ :=
  (J.filter fun i => Sum.elim (fun p => decide (p.2 = 0)) (fun _ => false) i = true).card

/-- Kept old clauses `b` of a maximizer. -/
def keptCount (J : Finset (Item M0 φ)) : ℕ :=
  (J.filter fun i => i.isRight = true).card

/-- `|J| ≤ 2a + b` for a maximizer (both copies or neither). -/
theorem card_le_narrow_kept (J : Finset (Item M0 φ))
    (hJ : ∀ I, deficiency M0 φ I ≤ deficiency M0 φ J) :
    J.card ≤ 2 * narrowCount J + keptCount J := by
  classical
  set F0 := J.filter fun i => Sum.elim (fun p => decide (p.2 = 0)) (fun _ => false) i = true
  set F1 := J.filter fun i => Sum.elim (fun p => decide (p.2 = 1)) (fun _ => false) i = true
  set FR := J.filter fun i => i.isRight = true
  have hsub : J ⊆ F0 ∪ F1 ∪ FR := by
    intro i hi
    rcases i with ⟨m, k⟩ | c
    · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk with rfl | rfl
      · simp [F0, hi]
      · simp [F1, hi]
    · simp [FR, hi]
  let g : Item M0 φ → Item M0 φ := Sum.elim (fun p => Sum.inl (p.1, 0)) Sum.inr
  have himg : F1.image g ⊆ F0 := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rcases i with ⟨m, k⟩ | c
    · have hi' := Finset.mem_filter.mp hi
      have hk : k = 1 := by simpa using hi'.2
      subst hk
      have h0 := (max_copies J hJ m).mpr hi'.1
      simp [F0, g, h0]
    · simp [F1] at hi
  have hinj : Set.InjOn g ↑F1 := by
    intro i hi j hj hij
    rcases i with ⟨m, k⟩ | c <;> rcases j with ⟨m', k'⟩ | c'
    · have hk : k = 1 := (by simpa [F1] using hi : Sum.inl (m, k) ∈ J ∧ k = 1).2
      have hk' : k' = 1 := (by simpa [F1] using hj : Sum.inl (m', k') ∈ J ∧ k' = 1).2
      subst hk hk'
      simp only [g, Sum.elim_inl, Sum.inl.injEq, Prod.mk.injEq] at hij
      rw [hij.1]
    · simp [g] at hij
    · simp [g] at hij
    · simp only [g, Sum.elim_inr, Sum.inr.injEq] at hij
      rw [hij]
  have h1 : F1.card ≤ F0.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  have h2 := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  show J.card ≤ 2 * F0.card + FR.card
  omega

/-- `2b ≤ r(X)`: the supports of the kept old clauses are disjoint pairs inside `X` and
globally independent. -/
theorem two_kept_le_rank (hφ : WellFormed φ) (J : Finset (Item M0 φ)) :
    2 * keptCount J ≤ (graphicRank n).r (itemUnion M0 φ J) := by
  classical
  set FR := J.filter fun i => i.isRight = true
  set Kφ := FR.biUnion (itemSupp M0 φ)
  have hKX : Kφ ⊆ itemUnion M0 φ J :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)
  have hKΦ : Kφ ⊆ suppUnion φ := by
    intro e he
    obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.mp he
    rcases i with p | c
    · simp [FR] at hi
    · exact Finset.mem_biUnion.mpr ⟨c.1, c.2, he⟩
  have hind : (graphicRank n).Indep Kφ := (graphicRank n).indep_subset hφ.2.2 hKΦ
  have hcard : Kφ.card = 2 * FR.card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_const_nat (m := 2)]
      · ring
      · intro i hi
        rcases i with p | c
        · simp [FR] at hi
        · exact Finset.card_pair (hφ.1 c.1 c.2).2.2
    · intro i hi j hj hij
      rcases i with p | c
      · simp [FR] at hi
      rcases j with p' | c'
      · simp [FR] at hj
      exact hφ.2.1 c.1 c.2 c'.1 c'.2 (fun h => hij (by rw [Subtype.ext h]))
  have hm := (graphicRank n).mono _ _ hKX
  unfold RankFn.Indep at hind
  show 2 * FR.card ≤ _
  omega

/-- (1) `b ≤ 2a` and `r(X) ≤ 4a` for a maximizer (uses global independence of `Φ`). -/
theorem kept_le_and_rank_le (hφ : WellFormed φ) (J : Finset (Item M0 φ))
    (hJ : ∀ I, deficiency M0 φ I ≤ deficiency M0 φ J) :
    keptCount J ≤ 2 * narrowCount J ∧
      (graphicRank n).r (itemUnion M0 φ J) ≤ 4 * narrowCount J := by
  have h0 := hJ ∅
  have hd0 : deficiency M0 φ ∅ = 0 := by
    unfold deficiency itemUnion
    rw [Finset.biUnion_empty, (graphicRank n).empty]
    simp
  rw [hd0] at h0
  unfold deficiency at h0
  have h1 := card_le_narrow_kept J hJ
  have h2 := two_kept_le_rank hφ J
  constructor <;> omega

/-- (2) Hall–Rado condition in `M / X` for the items outside a maximizer. -/
theorem hall_outside (J : Finset (Item M0 φ))
    (hJ : ∀ I, deficiency M0 φ I ≤ deficiency M0 φ J) (I : Finset (Item M0 φ))
    (hI : Disjoint I J) :
    I.card ≤ ((graphicRank n).contract (itemUnion M0 φ J)).r (itemUnion M0 φ I) := by
  classical
  have h1 := hJ (I ∪ J)
  have hU : itemUnion M0 φ (I ∪ J) = itemUnion M0 φ I ∪ itemUnion M0 φ J := by
    unfold itemUnion
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_union]
    constructor
    · rintro ⟨i, hi | hi, he⟩
      · exact Or.inl ⟨i, hi, he⟩
      · exact Or.inr ⟨i, hi, he⟩
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, he⟩)
      · exact ⟨i, Or.inl hi, he⟩
      · exact ⟨i, Or.inr hi, he⟩
  have hc := Finset.card_union_add_card_inter I J
  rw [Finset.disjoint_iff_inter_eq_empty.mp hI, Finset.card_empty] at hc
  have hm := (graphicRank n).mono (itemUnion M0 φ J)
    (itemUnion M0 φ I ∪ itemUnion M0 φ J) Finset.subset_union_right
  unfold deficiency at h1
  rw [hU] at h1
  rw [RankFn.contract_r]
  omega

open Classical in
/-- (2) Joint representatives: an injective choice of one edge per item outside `J`,
in its support, independent in `M / X` (hence disjoint from `X`). Wide monomials get
two representatives (one per copy), discarded old clauses one. -/
theorem joint_representatives (J : Finset (Item M0 φ))
    (hJ : ∀ I, deficiency M0 φ I ≤ deficiency M0 φ J) :
    ∃ rep : {i // i ∈ allItems M0 φ \ J} → Sym2 (Fin n), Function.Injective rep ∧
      (∀ i, rep i ∈ itemSupp M0 φ i.1) ∧
      ((graphicRank n).contract (itemUnion M0 φ J)).Indep
        ((allItems M0 φ \ J).attach.image rep) ∧
      Disjoint ((allItems M0 φ \ J).attach.image rep) (itemUnion M0 φ J) := by
  obtain ⟨f, hinj, hmem, hind⟩ := ((graphicRank n).contract (itemUnion M0 φ J)).rado
    (fun i : {i // i ∈ allItems M0 φ \ J} => itemSupp M0 φ i.1) (by
      intro I'
      have h := hall_outside J hJ (I'.map (Function.Embedding.subtype _)) (by
        rw [Finset.disjoint_left]
        intro i hi hiJ
        obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp hi
        exact (Finset.mem_sdiff.mp i'.2).2 hiJ)
      have hb : (I'.map (Function.Embedding.subtype _)).biUnion (itemSupp M0 φ) =
          I'.biUnion (fun i => itemSupp M0 φ i.1) := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.subtype_apply]
        constructor
        · rintro ⟨_, ⟨i', hi', rfl⟩, he⟩
          exact ⟨i', hi', he⟩
        · rintro ⟨i', hi', he⟩
          exact ⟨i'.1, ⟨i', hi', rfl⟩, he⟩
      unfold itemUnion at h
      rw [hb, Finset.card_map] at h
      exact h)
  rw [Finset.univ_eq_attach] at hind
  exact ⟨f, hinj, hmem, hind, RankFn.contract_indep_disjoint _ _ _ hind⟩

end Items

theorem mem_allItems {M0 : Finset (Monomial (OPair n))} {φ : Finset (KillClause n)}
    (i : Item M0 φ) : i ∈ allItems M0 φ := by
  rcases i with ⟨m, k⟩ | c
  · simp [allItems]
  · simp [allItems]

open Classical in
/-- `a + (number of wide monomials) ≤ s`. -/
theorem narrow_add_wide_le {M0 : Finset (Monomial (OPair n))} {φ : Finset (KillClause n)}
    (J : Finset (Item M0 φ)) :
    narrowCount J + (M0.attach.filter (fun m => (Sum.inl (m, 0) : Item M0 φ) ∉ J)).card
      ≤ M0.card := by
  have h1 : narrowCount J ≤
      (M0.attach.filter (fun m => (Sum.inl (m, 0) : Item M0 φ) ∈ J)).card := by
    let emb : {m // m ∈ M0} ↪ Item M0 φ :=
      ⟨fun m => Sum.inl (m, 0), fun m m' h => by simpa using h⟩
    have hsub : J.filter (fun i => Sum.elim (fun p => decide (p.2 = 0)) (fun _ => false) i = true)
        ⊆ (M0.attach.filter (fun m => (Sum.inl (m, 0) : Item M0 φ) ∈ J)).map emb := by
      intro i hi
      obtain ⟨hiJ, hp⟩ := Finset.mem_filter.mp hi
      rcases i with ⟨m, k⟩ | c
      · have hk : k = 0 := by simpa using hp
        subst hk
        exact Finset.mem_map.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hiJ⟩, rfl⟩
      · simp at hp
    have := Finset.card_le_card hsub
    rwa [Finset.card_map] at this
  have h2 := Finset.card_filter_add_card_filter_not (s := M0.attach)
    (fun m => (Sum.inl (m, 0) : Item M0 φ) ∈ J)
  rw [Finset.card_attach] at h2
  omega

open Classical in
/-- The kept old clauses number at most `b`. -/
theorem card_kept_le {M0 : Finset (Monomial (OPair n))} {φ : Finset (KillClause n)}
    (J : Finset (Item M0 φ)) :
    (φ.filter (fun c => ∃ hc : c ∈ φ, (Sum.inr ⟨c, hc⟩ : Item M0 φ) ∈ J)).card ≤
      keptCount J := by
  set KC := φ.filter (fun c => ∃ hc : c ∈ φ, (Sum.inr ⟨c, hc⟩ : Item M0 φ) ∈ J)
  let f : {c // c ∈ KC} → Item M0 φ := fun c => Sum.inr ⟨c.1, (Finset.mem_filter.mp c.2).1⟩
  have hf : Function.Injective f := by
    intro c c' h
    simp only [f, Sum.inr.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext h
  have hsub : KC.attach.image f ⊆ J.filter (fun i => i.isRight = true) := by
    intro i hi
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨-, hc, hJ⟩ := Finset.mem_filter.mp c.2
    exact Finset.mem_filter.mpr ⟨hJ, rfl⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf, Finset.card_attach] at this
  exact this

end LOPPCRSpace
