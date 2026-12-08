import Mathlib
import LOPPCRSpace.Rado

/-!
# The graphic matroid of `K_n` and lemmas O1, O2

Paper: Section 4.2. The graphic matroid of the complete graph on
`Fin n` is represented over `ℚ` by `{a, b} ↦ e_a − e_b` (diagonal pairs are loops).
Its rank function is a `RankFn` in the sense of `LOPPCRSpace.Rado` (normalized,
monotone, unit increase, submodular).

Lemma O2 (freedom over a contraction, with a free element put first). If
`r(Y ∪ T) = r(Y) + |T|`, then for any orientation of `T` there is a potential `H` that is
constant along every pair of `Y`, strictly increasing along every oriented pair of `T`,
and (optionally) has its strict minimum at a prescribed element `w` touching no pair of
`Y ∪ T`. A linear order agreeing with a given order `≺'` on `Y` is then obtained from the
lexicographic key `(H u, rank of u in ≺')` (file `Orders.lean`).

The proof is linear-algebraic and avoids shortest directed cycles: by induction on `T`
there is a linear functional vanishing on the span of `Y` with prescribed values on the
vectors of `T`; `H u` is its value at `e_u`.

Lemma O1 (a forest is free) is the case `Y = ∅` of lemma O2. Only this direction is used
by the lower bound.
-/

namespace LOPPCRSpace

open Finset Module
open MatroidRado (RankFn)

variable {n : ℕ}

/-- The vector `e_a − e_b` of the unordered pair `{a, b}` (with `(a, b) = e.out`). -/
noncomputable def pvec (e : Sym2 (Fin n)) : Fin n → ℚ :=
  Pi.single e.out.1 1 - Pi.single e.out.2 1

/-- The span of the vectors of a set of pairs. -/
noncomputable def pspan (B : Finset (Sym2 (Fin n))) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ (pvec '' (B : Set (Sym2 (Fin n))))

/-- The rank in the graphic matroid of `K_n`. -/
noncomputable def grank (B : Finset (Sym2 (Fin n))) : ℕ := finrank ℚ (pspan B)

theorem pspan_union (A B : Finset (Sym2 (Fin n))) : pspan (A ∪ B) = pspan A ⊔ pspan B := by
  simp only [pspan, Finset.coe_union, Set.image_union, Submodule.span_union]

theorem pspan_insert (e : Sym2 (Fin n)) (B : Finset (Sym2 (Fin n))) :
    pspan (insert e B) = Submodule.span ℚ {pvec e} ⊔ pspan B := by
  simp only [pspan, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]

theorem pspan_mono {A B : Finset (Sym2 (Fin n))} (h : A ⊆ B) : pspan A ≤ pspan B :=
  Submodule.span_mono (Set.image_mono (by exact_mod_cast h))

theorem pvec_mem_pspan {e : Sym2 (Fin n)} {B : Finset (Sym2 (Fin n))} (he : e ∈ B) :
    pvec e ∈ pspan B :=
  Submodule.subset_span (Set.mem_image_of_mem pvec (by exact_mod_cast he))

variable (n) in
/-- The rank function of the graphic matroid of `K_n`. -/
noncomputable def graphicRank : RankFn (Sym2 (Fin n)) where
  r := grank
  empty := by
    show finrank ℚ (pspan (∅ : Finset (Sym2 (Fin n)))) = 0
    rw [pspan, Finset.coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot]
  mono A B h := Submodule.finrank_mono (pspan_mono h)
  insert_le A e := by
    unfold grank
    rw [pspan_insert]
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℚ {pvec e}) (pspan A)
    have h2 : finrank ℚ (Submodule.span ℚ ({pvec e} : Set (Fin n → ℚ))) ≤ 1 := by
      have := finrank_span_le_card (R := ℚ) ({pvec e} : Set (Fin n → ℚ))
      simpa using this
    omega
  submod A B := by
    unfold grank
    rw [pspan_union]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (pspan A) (pspan B)
    have h2 : finrank ℚ (pspan (A ∩ B)) ≤ finrank ℚ ↥(pspan A ⊓ pspan B) :=
      Submodule.finrank_mono (le_inf (pspan_mono Finset.inter_subset_left)
        (pspan_mono Finset.inter_subset_right))
    omega

theorem graphicRank_r (B : Finset (Sym2 (Fin n))) : (graphicRank n).r B = grank B := rfl

theorem grank_insert_le (A : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    grank (insert e A) ≤ grank A + 1 :=
  (graphicRank n).insert_le A e

theorem grank_union_le (Y T : Finset (Sym2 (Fin n))) : grank (Y ∪ T) ≤ grank Y + T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem ht]
    have := grank_insert_le (Y ∪ T) t
    omega

/-- Prescribed values on the vectors of `T`, zero on the span of `Y`, when `T` is
independent over `Y` (`r(Y ∪ T) = r(Y) + |T|`). -/
theorem exists_functional (Y : Finset (Sym2 (Fin n))) (c : Sym2 (Fin n) → ℚ) :
    ∀ T : Finset (Sym2 (Fin n)), grank (Y ∪ T) = grank Y + T.card →
      ∃ h : Module.Dual ℚ (Fin n → ℚ), (∀ x ∈ pspan Y, h x = 0) ∧
        ∀ t ∈ T, h (pvec t) = c t := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; exact ⟨0, by simp, by simp⟩
  | insert t T₀ ht ih =>
    intro hrank
    rw [Finset.union_insert, Finset.card_insert_of_notMem ht] at hrank
    have hle := grank_union_le Y T₀
    have hins := grank_insert_le (Y ∪ T₀) t
    obtain ⟨h₀, hY, hT⟩ := ih (by omega)
    have hnot : pvec t ∉ pspan (Y ∪ T₀) := by
      intro hmem
      have heq : pspan (insert t (Y ∪ T₀)) = pspan (Y ∪ T₀) := by
        rw [pspan_insert]
        exact sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
      have : grank (insert t (Y ∪ T₀)) = grank (Y ∪ T₀) := by
        unfold grank
        rw [heq]
      omega
    obtain ⟨g, hg0, hgmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hgz : ∀ x ∈ pspan (Y ∪ T₀), g x = 0 := by
      intro x hx
      have hm : g x ∈ (pspan (Y ∪ T₀)).map g := Submodule.mem_map_of_mem hx
      rw [hgmap] at hm
      simpa using hm
    refine ⟨h₀ + ((c t - h₀ (pvec t)) / g (pvec t)) • g, ?_, ?_⟩
    · intro x hx
      have hx' : x ∈ pspan (Y ∪ T₀) := pspan_mono Finset.subset_union_left hx
      simp [hY x hx, hgz x hx']
    · intro t' ht'
      rcases Finset.mem_insert.mp ht' with rfl | ht'
      · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        field_simp
        ring
      · have hx : pvec t' ∈ pspan (Y ∪ T₀) := pvec_mem_pspan (Finset.mem_union_right _ ht')
        simp [hT t' ht', hgz _ hx]

theorem functional_pvec (h : Module.Dual ℚ (Fin n → ℚ)) (e : Sym2 (Fin n)) :
    h (pvec e) = h (Pi.single e.out.1 1) - h (Pi.single e.out.2 1) := by
  simp [pvec]

/-- Lemma O2 (potential form). `o t = true` orients `t` from `t.out.1` to `t.out.2`. -/
theorem lemmaO2_potential (Y T : Finset (Sym2 (Fin n)))
    (hrank : grank (Y ∪ T) = grank Y + T.card) (o : Sym2 (Fin n) → Bool) :
    ∃ H : Fin n → ℚ,
      (∀ e ∈ Y, H e.out.1 = H e.out.2) ∧
      (∀ t ∈ T, if o t then H t.out.1 < H t.out.2 else H t.out.2 < H t.out.1) := by
  obtain ⟨h, hY, hT⟩ := exists_functional Y (fun t => if o t then -1 else 1) T hrank
  refine ⟨fun u => h (Pi.single u 1), ?_, ?_⟩
  · intro e he
    have := hY _ (pvec_mem_pspan he)
    rw [functional_pvec] at this
    linarith
  · intro t ht
    have := hT t ht
    rw [functional_pvec] at this
    cases ho : o t <;> simp only [ho] at this ⊢ <;> norm_num at this ⊢ <;> linarith

/-- Lemma O2 (potential form, with a free element `w` put strictly first). -/
theorem lemmaO2_potential_min (Y T : Finset (Sym2 (Fin n)))
    (hrank : grank (Y ∪ T) = grank Y + T.card) (o : Sym2 (Fin n) → Bool) (w : Fin n)
    (hw : ∀ e ∈ Y ∪ T, w ∉ e) :
    ∃ H : Fin n → ℚ,
      (∀ e ∈ Y, H e.out.1 = H e.out.2) ∧
      (∀ t ∈ T, if o t then H t.out.1 < H t.out.2 else H t.out.2 < H t.out.1) ∧
      (∀ u, u ≠ w → H w < H u) := by
  classical
  obtain ⟨H₀, hY, hT⟩ := lemmaO2_potential Y T hrank o
  set m : ℚ := ∑ u, |H₀ u|
  have hm : ∀ u, -m ≤ H₀ u := by
    intro u
    have h1 : |H₀ u| ≤ m :=
      Finset.single_le_sum (f := fun u => |H₀ u|) (fun _ _ => abs_nonneg _) (Finset.mem_univ u)
    have h2 := neg_abs_le (H₀ u)
    linarith
  have hne : ∀ e ∈ Y ∪ T, e.out.1 ≠ w ∧ e.out.2 ≠ w := by
    intro e he
    refine ⟨fun h => hw e he (h ▸ Sym2.out_fst_mem e), fun h => hw e he (h ▸ Sym2.out_snd_mem e)⟩
  refine ⟨fun u => if u = w then -m - 1 else H₀ u, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨h1, h2⟩ := hne e (Finset.mem_union_left _ he)
    simp [h1, h2, hY e he]
  · intro t ht
    obtain ⟨h1, h2⟩ := hne t (Finset.mem_union_right _ ht)
    simpa [h1, h2] using hT t ht
  · intro u hu
    have := hm u
    show (if w = w then -m - 1 else H₀ w) < (if u = w then -m - 1 else H₀ u)
    rw [if_pos rfl, if_neg hu]
    linarith

end LOPPCRSpace
