import LOPPCRSpace.LemmaLB

/-!
# Lemma O2 in order form, and lemma O1 (houses are nonempty)

Paper: Lemmas 4.3–4.5. A potential `H` (file `Graphic.lean`)
and an old order (key `g`) give the lexicographic key `(H u, g u)`; the rank of `u` in
that key is an injective natural-number key, i.e. a linear order.
-/

namespace LOPPCRSpace

open Finset

variable {n : ℕ}

/-- The rank of `u` under a key into a linear order. -/
def rankKey {L : Type*} [LinearOrder L] (K : Fin n → L) : Fin n → ℕ :=
  fun u => (univ.filter fun w => K w < K u).card

theorem rankKey_lt {L : Type*} [LinearOrder L] (K : Fin n → L) {a b : Fin n}
    (h : K a < K b) : rankKey K a < rankKey K b := by
  unfold rankKey
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simp [h], by simp⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans h

theorem rankKey_lt_iff {L : Type*} [LinearOrder L] {K : Fin n → L}
    (hK : Function.Injective K) {a b : Fin n} :
    rankKey K a < rankKey K b ↔ K a < K b := by
  refine ⟨fun h => ?_, rankKey_lt K⟩
  rcases lt_trichotomy (K a) (K b) with h1 | h1 | h1
  · exact h1
  · rw [hK h1] at h
    exact absurd h (lt_irrefl _)
  · exact absurd (rankKey_lt K h1) (not_lt.mpr h.le)

theorem rankKey_injective {L : Type*} [LinearOrder L] {K : Fin n → L}
    (hK : Function.Injective K) : Function.Injective (rankKey K) := by
  intro a b h
  rcases lt_trichotomy (K a) (K b) with h1 | h1 | h1
  · exact absurd h (rankKey_lt K h1).ne
  · exact hK h1
  · exact absurd h (rankKey_lt K h1).ne'

/-- The lexicographic key `(H u, g u)`. -/
def lexKey (H : Fin n → ℚ) (g : Fin n → ℕ) : Fin n → ℚ ×ₗ ℕ := fun u => toLex (H u, g u)

theorem lexKey_injective (H : Fin n → ℚ) {g : Fin n → ℕ} (hg : Function.Injective g) :
    Function.Injective (lexKey H g) := by
  intro a b h
  have := congrArg (fun z => (ofLex z).2) h
  exact hg this

theorem lexKey_lt_iff (H : Fin n → ℚ) (g : Fin n → ℕ) {a b : Fin n} :
    lexKey H g a < lexKey H g b ↔ H a < H b ∨ (H a = H b ∧ g a < g b) := by
  unfold lexKey
  exact Prod.Lex.toLex_lt_toLex

/-- The order of a potential and an old key. -/
def keyOf (H : Fin n → ℚ) (g : Fin n → ℕ) : Fin n → ℕ := rankKey (lexKey H g)

theorem keyOf_lt_iff (H : Fin n → ℚ) {g : Fin n → ℕ} (hg : Function.Injective g) {a b : Fin n} :
    keyOf H g a < keyOf H g b ↔ H a < H b ∨ (H a = H b ∧ g a < g b) := by
  unfold keyOf
  rw [rankKey_lt_iff (lexKey_injective H hg), lexKey_lt_iff]

theorem keyOf_injective (H : Fin n → ℚ) {g : Fin n → ℕ} (hg : Function.Injective g) :
    Function.Injective (keyOf H g) :=
  rankKey_injective (lexKey_injective H hg)

theorem plitHolds_assignOf_iff (k : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) :
    PLitHolds (assignOf k) a b ↔ k a < k b := by
  unfold PLitHolds
  constructor
  · rintro ⟨_, h⟩
    simpa [assignOf] using h
  · intro h
    exact ⟨hab.symm, by simpa [assignOf] using h⟩

theorem sym2_out_cases (a b : Fin n) :
    (s(a, b).out.1 = a ∧ s(a, b).out.2 = b) ∨ (s(a, b).out.1 = b ∧ s(a, b).out.2 = a) := by
  have h : s(s(a, b).out.1, s(a, b).out.2) = s(a, b) := by
    rw [Sym2.mk, Quot.out_eq]
  exact Sym2.eq_iff.mp h

/-- Lemma O1 (used direction): a well-formed `φ` has a nonempty house `H(∅, φ)`. -/
theorem house_nonempty : HouseNonemptyStatement := by
  classical
  intro n φ hwf
  obtain ⟨hdiag, hdisj, hforest⟩ := hwf
  set T := suppUnion φ
  have hrank : grank (∅ ∪ T) = grank (∅ : Finset (Sym2 (Fin n))) + T.card := by
    rw [Finset.empty_union, hforest, show grank (∅ : Finset (Sym2 (Fin n))) = 0 from
      (graphicRank n).empty, zero_add]
  let o : Sym2 (Fin n) → Bool := fun t =>
    decide (∃ c ∈ φ, s(c.a₁, c.b₁) = t ∧ c.b₁ = t.out.1)
  obtain ⟨H, -, hT⟩ := lemmaO2_potential ∅ T hrank o
  let g : Fin n → ℕ := fun u => u.val
  have hg : Function.Injective g := Fin.val_injective
  let k := keyOf H g
  refine ⟨assignOf k, ⟨⟨k, keyOf_injective H hg, rfl⟩, by simp, ?_⟩⟩
  intro c hc
  obtain ⟨hne1, -, -⟩ := hdiag c hc
  have hcT : s(c.a₁, c.b₁) ∈ T :=
    Finset.mem_biUnion.mpr ⟨c, hc, by simp [KillClause.supp]⟩
  have hHlt : H c.b₁ < H c.a₁ := by
    have h := hT _ hcT
    rcases sym2_out_cases c.a₁ c.b₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ho : o s(c.a₁, c.b₁) = false := by
        simp only [o, decide_eq_false_iff_not, not_exists, not_and]
        intro c' hc' hsupp hb
        rw [h1] at hb
        by_cases hcc : c' = c
        · subst hcc
          exact hne1 hb.symm
        · have hd := hdisj c' hc' c hc hcc
          have hm1 : s(c.a₁, c.b₁) ∈ c'.supp := by
            rw [← hsupp]; simp [KillClause.supp]
          have hm2 : s(c.a₁, c.b₁) ∈ c.supp := by simp [KillClause.supp]
          exact Finset.disjoint_left.mp hd hm1 hm2
      rw [ho] at h
      simpa [h1, h2] using h
    · have ho : o s(c.a₁, c.b₁) = true := by
        simp only [o, decide_eq_true_eq]
        exact ⟨c, hc, rfl, h1.symm⟩
      rw [ho] at h
      simpa [h1, h2] using h
  intro hboth
  have hlt := (plitHolds_assignOf_iff k hne1).mp hboth.1
  rw [keyOf_lt_iff H hg] at hlt
  rcases hlt with hlt | ⟨heq, -⟩
  · exact lt_asymm hlt hHlt
  · exact (ne_of_gt hHlt) heq

/-- Lemma O2 (order form, Lemma 4.4): if `r(Y ∪ T) = r(Y) + |T|`, then for any old order
(injective key `g`), any orientation `o` of `T`, and any `w` touching no pair of `Y ∪ T`,
there is an order agreeing with `g` on every pair of `Y`, with `o` on `T`, and with
minimum `w`. -/
theorem lemmaO2_order (Y T : Finset (Sym2 (Fin n)))
    (hrank : grank (Y ∪ T) = grank Y + T.card) (o : Sym2 (Fin n) → Bool)
    {g : Fin n → ℕ} (hg : Function.Injective g) (w : Fin n) (hw : ∀ e ∈ Y ∪ T, w ∉ e) :
    ∃ k : Fin n → ℕ, Function.Injective k ∧
      (∀ a b, s(a, b) ∈ Y → (k a < k b ↔ g a < g b)) ∧
      (∀ t ∈ T, if o t then k t.out.1 < k t.out.2 else k t.out.2 < k t.out.1) ∧
      (∀ u, u ≠ w → k w < k u) := by
  obtain ⟨H, hY, hT, hw'⟩ := lemmaO2_potential_min Y T hrank o w hw
  refine ⟨keyOf H g, keyOf_injective H hg, ?_, ?_, ?_⟩
  · intro a b hab
    have hH : H a = H b := by
      have h := hY _ hab
      rcases sym2_out_cases a b with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [h1, h2] at h
      · rw [h1, h2] at h
        exact h.symm
    rw [keyOf_lt_iff H hg, hH]
    simp
  · intro t ht
    have h := hT t ht
    cases ho : o t <;> simp only [ho] at h ⊢ <;> norm_num at h ⊢ <;>
      exact (keyOf_lt_iff H hg).mpr (Or.inl h)
  · intro u hu
    exact (keyOf_lt_iff H hg).mpr (Or.inl (hw' u hu))

/-- The elements touched by a set of pairs. -/
def verts (B : Finset (Sym2 (Fin n))) : Finset (Fin n) :=
  univ.filter fun v => ∃ e ∈ B, v ∈ e

theorem pspan_coord_zero {B : Finset (Sym2 (Fin n))} {v : Fin n} (hv : v ∉ verts B)
    {x : Fin n → ℚ} (hx : x ∈ pspan B) : x v = 0 := by
  have hle : pspan B ≤ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin n => ℚ) v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    have h1 : e.out.1 ≠ v := fun h =>
      hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, h ▸ Sym2.out_fst_mem e⟩)
    have h2 : e.out.2 ≠ v := fun h =>
      hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, h ▸ Sym2.out_snd_mem e⟩)
    simp [pvec, Pi.single_apply, h1.symm, h2.symm]
  exact hle hx

theorem pvec_coord_ne_zero {a b : Fin n} (hab : a ≠ b) : pvec s(a, b) a ≠ 0 := by
  unfold pvec
  rcases sym2_out_cases a b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    simp [Pi.single_apply, hab.symm]
  · rw [h1, h2]
    simp [Pi.single_apply, hab]

/-- `|V(B)| ≤ 2 r(B)` for a set of non-diagonal pairs (Lemma 4.2). -/
theorem card_verts_le (B : Finset (Sym2 (Fin n))) (hB : ∀ e ∈ B, ¬ e.IsDiag) :
    (verts B).card ≤ 2 * grank B := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [verts]
  | insert e B he ih =>
    have hB' : ∀ e' ∈ B, ¬ e'.IsDiag := fun e' h => hB e' (Finset.mem_insert_of_mem h)
    have ih := ih hB'
    induction e using Sym2.ind with
    | h a b =>
    have hab : a ≠ b := fun h => hB _ (Finset.mem_insert_self _ _) (by simp [h])
    have hsub : verts (insert s(a, b) B) ⊆ insert a (insert b (verts B)) := by
      intro v hv
      obtain ⟨-, e', he', hve'⟩ := Finset.mem_filter.mp hv
      rcases Finset.mem_insert.mp he' with rfl | he'
      · rcases Sym2.mem_iff.mp hve' with rfl | rfl <;> simp
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', he', hve'⟩))
    have hmono := (graphicRank n).mono B (insert s(a, b) B) (Finset.subset_insert _ _)
    simp only [graphicRank_r] at hmono
    by_cases hgrow : grank B + 1 ≤ grank (insert s(a, b) B)
    · have := Finset.card_le_card hsub
      have h3 := Finset.card_insert_le a (insert b (verts B))
      have h4 := Finset.card_insert_le b (verts B)
      omega
    · have heq : grank (insert s(a, b) B) = grank B := by
        have := grank_insert_le B s(a, b)
        omega
      have hmem : pvec s(a, b) ∈ pspan B := by
        by_contra hnot
        have hlt : pspan B < pspan (insert s(a, b) B) := by
          refine lt_of_le_of_ne (pspan_mono (Finset.subset_insert _ _)) fun h => hnot ?_
          rw [h]
          exact pvec_mem_pspan (Finset.mem_insert_self _ _)
        have := Submodule.finrank_lt_finrank_of_lt hlt
        unfold grank at heq
        omega
      have ha : a ∈ verts B := by
        by_contra ha
        exact pvec_coord_ne_zero hab (pspan_coord_zero ha hmem)
      have hb : b ∈ verts B := by
        by_contra hb
        have h' : pvec s(b, a) b ≠ 0 := pvec_coord_ne_zero hab.symm
        rw [Sym2.eq_swap] at h'
        exact h' (pspan_coord_zero hb hmem)
      have hsub' : verts (insert s(a, b) B) ⊆ verts B := by
        intro v hv
        have := hsub hv
        simp only [Finset.mem_insert] at this
        rcases this with rfl | rfl | h
        · exact ha
        · exact hb
        · exact h
      have := Finset.card_le_card hsub'
      omega

end LOPPCRSpace
