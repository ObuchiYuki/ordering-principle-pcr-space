import LOPPCRSpace.MainTerm
import LOPPCRSpace.Statement

/-!
# Corollary L++: the constant 4 (paper Section 4.8)

The repair step is changed. Instead of a free element touching no pair of `Y ∪ T` (which
needs `|V(Y ∪ T)| + 1 < n`, hence `n ≥ 4 s + 2|φ| + 2`), it only needs some `v ≠ j` that
may be put before `j`. This exists as soon as `r(Y ∪ T) + 2 ≤ n` (Lemma 4.11 with `D = {j}`:
at least two components of `([n], Y ∪ T)`). The proof here is linear-algebraic: the star
`{e_v − e_j : v ≠ j}` has rank `n − 1`, so some `e_v − e_j` lies outside the span of
`Y ∪ T`; a functional vanishing on that span and not on `e_v − e_j` is added to the
potential of lemma O2 with a suitable weight. With the count
`r(Y ∪ T) ≤ 2 s + |φ|` of the constant 8 version, the compression lemma needs only
`n ≥ 2 s + |φ| + 2`, and the dynamics only `n ≥ 4 s + 2`: `s > (n − 2)/4`.
The rest of the proof of `lemmaLB4` is that of `lemmaLB8` (file `LemmaLB8.lean`).
-/

namespace LOPPCRSpace

open Finset
open MatroidRado

set_option linter.unusedSectionVars false

universe u

section NotMin

variable {n : ℕ}

/-- The star `{v, j}` (`v ∈ A`, `j ∉ A`) is independent in the graphic matroid. -/
theorem grank_star (j : Fin n) :
    ∀ A : Finset (Fin n), j ∉ A → grank (A.image fun v => s(v, j)) = A.card := by
  classical
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.image_empty, Finset.card_empty]
    exact (graphicRank n).empty
  | insert v A hv ih =>
    intro hj
    have hjA : j ∉ A := fun h => hj (Finset.mem_insert_of_mem h)
    have hvj : v ≠ j := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    have ih' := ih hjA
    rw [Finset.image_insert, Finset.card_insert_of_notMem hv]
    have hnotv : v ∉ verts (A.image fun v => s(v, j)) := by
      intro hm
      obtain ⟨-, e, he, hve⟩ := Finset.mem_filter.mp hm
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      rcases Sym2.mem_iff.mp hve with h | h
      · exact hv (h ▸ ha)
      · exact hvj h
    have hnot : pvec s(v, j) ∉ pspan (A.image fun v => s(v, j)) := fun hmem =>
      pvec_coord_ne_zero hvj (pspan_coord_zero hnotv hmem)
    have hlt : pspan (A.image fun v => s(v, j)) <
        pspan (insert s(v, j) (A.image fun v => s(v, j))) := by
      refine lt_of_le_of_ne (pspan_mono (Finset.subset_insert _ _)) fun h => hnot ?_
      rw [h]
      exact pvec_mem_pspan (Finset.mem_insert_self _ _)
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := grank_insert_le (A.image fun v => s(v, j)) s(v, j)
    unfold grank at h1 h2 ih' ⊢
    omega

/-- If `r(B) + 2 ≤ n`, then for every `j` some `e_v − e_j` (`v ≠ j`) is outside the span
of `B`. -/
theorem exists_star_notMem (B : Finset (Sym2 (Fin n))) (hB : grank B + 2 ≤ n) (j : Fin n) :
    ∃ v, v ≠ j ∧ pvec s(v, j) ∉ pspan B := by
  classical
  by_contra hcon
  have hall : ∀ v, v ≠ j → pvec s(v, j) ∈ pspan B := by
    intro v hv
    by_contra hnot
    exact hcon ⟨v, hv, hnot⟩
  have hsub : pspan ((univ.erase j).image fun v => s(v, j)) ≤ pspan B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact hall v (Finset.ne_of_mem_erase hv)
  have h1 := Submodule.finrank_mono hsub
  have h2 := grank_star j (univ.erase j) (Finset.notMem_erase j _)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  unfold grank at h2 hB
  omega

/-- Lemma O2 (potential form) with `j` not first: if moreover `r(Y ∪ T) + 2 ≤ n`, the
potential can be chosen with some `v ≠ j` strictly below `j` (Lemma 4.11, `D = {j}`). -/
theorem lemmaO2_potential_notMin (Y T : Finset (Sym2 (Fin n)))
    (hrank : grank (Y ∪ T) = grank Y + T.card) (o : Sym2 (Fin n) → Bool) (j : Fin n)
    (hc : grank (Y ∪ T) + 2 ≤ n) :
    ∃ H : Fin n → ℚ,
      (∀ e ∈ Y, H e.out.1 = H e.out.2) ∧
      (∀ t ∈ T, if o t then H t.out.1 < H t.out.2 else H t.out.2 < H t.out.1) ∧
      ∃ v, v ≠ j ∧ H v < H j := by
  classical
  obtain ⟨H₀, hY, hT⟩ := lemmaO2_potential Y T hrank o
  obtain ⟨v, hvj, hnot⟩ := exists_star_notMem (Y ∪ T) hc j
  obtain ⟨z, hz0, hzmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hzz : ∀ x ∈ pspan (Y ∪ T), z x = 0 := by
    intro x hx
    have hm : z x ∈ (pspan (Y ∪ T)).map z := Submodule.mem_map_of_mem hx
    rw [hzmap] at hm
    exact (Submodule.mem_bot ℚ).mp hm
  have hze : ∀ e ∈ Y ∪ T, z (Pi.single e.out.1 1) = z (Pi.single e.out.2 1) := by
    intro e he
    have := hzz _ (pvec_mem_pspan he)
    rw [functional_pvec] at this
    linarith
  have hd0 : z (Pi.single v 1) - z (Pi.single j 1) ≠ 0 := by
    intro h0
    apply hz0
    rw [functional_pvec]
    rcases sym2_out_cases v j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      linarith
    · rw [h1, h2]
      linarith
  let c : ℚ := (H₀ j - H₀ v - 1) / (z (Pi.single v 1) - z (Pi.single j 1))
  have hcd : c * z (Pi.single v 1) - c * z (Pi.single j 1) = H₀ j - H₀ v - 1 := by
    rw [← mul_sub]
    exact div_mul_cancel₀ _ hd0
  refine ⟨fun u => H₀ u + c * z (Pi.single u 1), ?_, ?_, v, hvj, ?_⟩
  · intro e he
    show H₀ e.out.1 + c * z (Pi.single e.out.1 1) = H₀ e.out.2 + c * z (Pi.single e.out.2 1)
    rw [hY e he, hze e (Finset.mem_union_left _ he)]
  · intro t ht
    have h := hT t ht
    have hcz : c * z (Pi.single t.out.1 1) = c * z (Pi.single t.out.2 1) := by
      rw [hze t (Finset.mem_union_right _ ht)]
    show if o t then H₀ t.out.1 + c * z (Pi.single t.out.1 1) <
        H₀ t.out.2 + c * z (Pi.single t.out.2 1)
      else H₀ t.out.2 + c * z (Pi.single t.out.2 1) < H₀ t.out.1 + c * z (Pi.single t.out.1 1)
    cases ho : o t <;> simp only [ho] at h ⊢ <;> norm_num at h ⊢ <;> linarith
  · show H₀ v + c * z (Pi.single v 1) < H₀ j + c * z (Pi.single j 1)
    linarith

/-- Lemma O2 (order form) with `j` not first: if `r(Y ∪ T) = r(Y) + |T|` and
`r(Y ∪ T) + 2 ≤ n`, then for any old order (injective key `g`) and any orientation `o` of
`T`, there is an order agreeing with `g` on every pair of `Y`, with `o` on `T`, in which
`j` is not the minimum. -/
theorem lemmaO2_order_notMin (Y T : Finset (Sym2 (Fin n)))
    (hrank : grank (Y ∪ T) = grank Y + T.card) (o : Sym2 (Fin n) → Bool)
    {g : Fin n → ℕ} (hg : Function.Injective g) (j : Fin n) (hc : grank (Y ∪ T) + 2 ≤ n) :
    ∃ k : Fin n → ℕ, Function.Injective k ∧
      (∀ a b, s(a, b) ∈ Y → (k a < k b ↔ g a < g b)) ∧
      (∀ t ∈ T, if o t then k t.out.1 < k t.out.2 else k t.out.2 < k t.out.1) ∧
      ∃ v, v ≠ j ∧ k v < k j := by
  obtain ⟨H, hY, hT, v, hvj, hv⟩ := lemmaO2_potential_notMin Y T hrank o j hc
  refine ⟨keyOf H g, keyOf_injective H hg, ?_, ?_, v, hvj,
    (keyOf_lt_iff H hg).mpr (Or.inl hv)⟩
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

end NotMin

/-- The compression lemma with the hypothesis `n ≥ 2 s + |φ| + 2`. -/
def LemmaLB4Statement : Prop :=
  ∀ (n s : ℕ) (M : Finset (Monomial (OPair n))) (S : Set (Assignment (OPair n)))
    (j : Fin n) (φ : Finset (KillClause n)),
    M.card ≤ s → IsCellUnion M S → WellFormed φ → house n {j} φ ⊆ S →
    2 * s + φ.card + 2 ≤ n →
    ∃ φ' : Finset (KillClause n), WellFormed φ' ∧ φ'.card ≤ 2 * s ∧ house n ∅ φ' ⊆ S

theorem lemmaLB4 : LemmaLB4Statement := by
  classical
  intro n s M0 S j φ hMs hS hφ hsub hn
  obtain ⟨J, hJ⟩ := exists_max_deficiency M0 φ
  obtain ⟨rep, hinj, hmemrep, hind, hdisjX⟩ := joint_representatives J hJ
  have hout : ∀ (m : {m // m ∈ M0}) (k : Fin 2), (Sum.inl (m, 0) : Item M0 φ) ∉ J →
      (Sum.inl (m, k) : Item M0 φ) ∈ allItems M0 φ \ J := by
    intro m k hm
    refine Finset.mem_sdiff.mpr ⟨mem_allItems _, ?_⟩
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · exact hm
    · exact fun h1 => hm ((max_copies J hJ m).mpr h1)
  have houtc : ∀ c : {c // c ∈ φ}, (Sum.inr c : Item M0 φ) ∉ J →
      (Sum.inr c : Item M0 φ) ∈ allItems M0 φ \ J :=
    fun c hc => Finset.mem_sdiff.mpr ⟨mem_allItems _, hc⟩
  set Wd := M0.attach.filter (fun m => (Sum.inl (m, 0) : Item M0 φ) ∉ J) with hWd
  let pr : {w // w ∈ Wd} → Fin 2 → Sym2 (Fin n) := fun w k =>
    rep ⟨Sum.inl (w.1, k), hout w.1 k (Finset.mem_filter.mp w.2).2⟩
  have hpr_ne : ∀ w, pr w 0 ≠ pr w 1 := by
    intro w heq
    have := hinj heq
    simp only [Subtype.mk.injEq, Sum.inl.injEq, Prod.mk.injEq] at this
    exact absurd this.2 (by decide)
  have hpr_mem : ∀ w k, pr w k ∈ monoVars w.1.1 := fun w k => hmemrep _
  let newOf : {w // w ∈ Wd} → KillClause n := fun w =>
    mkKill (litOn w.1.1 (pr w 0) (hpr_mem w 0)) (litOn w.1.1 (pr w 1) (hpr_mem w 1))
  have hnew_supp : ∀ w, (newOf w).supp = {pr w 0, pr w 1} := by
    intro w
    simp only [newOf, mkKill_supp, (litOn_spec (hpr_mem w 0)).2, (litOn_spec (hpr_mem w 1)).2]
  have hnew_mem : ∀ {w : {w // w ∈ Wd}} {e}, e ∈ (newOf w).supp → e = pr w 0 ∨ e = pr w 1 := by
    intro w e he
    rw [hnew_supp] at he
    simpa using he
  set newCl := Wd.attach.image newOf with hnewCl
  set keptCl := φ.filter (fun c => ∃ hc : c ∈ φ, (Sum.inr ⟨c, hc⟩ : Item M0 φ) ∈ J)
    with hkeptCl
  set X := itemUnion M0 φ J with hX
  let tsel : KillClause n → Sym2 (Fin n) := fun c =>
    if hc : c ∈ φ then
      (if hJc : (Sum.inr ⟨c, hc⟩ : Item M0 φ) ∈ J then s(c.a₁, c.b₁)
        else rep ⟨_, houtc ⟨c, hc⟩ hJc⟩)
    else s(c.a₁, c.b₁)
  set T := (φ.filter (fun c => c ∉ keptCl)).image tsel with hT
  set P := suppUnion newCl with hP
  set R := (allItems M0 φ \ J).attach.image rep with hR
  have hrepR : ∀ o, rep o ∈ R := fun o => Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
  have hPsub : ∀ e ∈ P, ∃ w : {w // w ∈ Wd}, ∃ k : Fin 2, e = pr w k := by
    intro e he
    obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.mp he
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hc
    rcases hnew_mem hec with h1 | h1
    · exact ⟨w, 0, h1⟩
    · exact ⟨w, 1, h1⟩
  have hkeptφ : ∀ c ∈ keptCl, c ∈ φ := fun c hc => (Finset.mem_filter.mp hc).1
  have hkeptX : ∀ c ∈ keptCl, c.supp ⊆ X := by
    intro c hc
    obtain ⟨hcφ, hJc⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.subset_biUnion_of_mem (itemSupp M0 φ) hJc
  have hPX : Disjoint P X := by
    rw [Finset.disjoint_left]
    intro e he heX
    obtain ⟨w, k, rfl⟩ := hPsub e he
    exact Finset.disjoint_left.mp hdisjX (hrepR _) heX
  have hnotJ : ∀ c (hc : c ∈ φ), c ∉ keptCl → (Sum.inr ⟨c, hc⟩ : Item M0 φ) ∉ J :=
    fun c hc hck hJ' => hck (Finset.mem_filter.mpr ⟨hc, hc, hJ'⟩)
  have htselφ : ∀ c (hc : c ∈ φ) (hck : c ∉ keptCl),
      tsel c = rep ⟨Sum.inr ⟨c, hc⟩, houtc ⟨c, hc⟩ (hnotJ c hc hck)⟩ := by
    intro c hc hck
    simp only [tsel, dif_pos hc, dif_neg (hnotJ c hc hck)]
  have htsel : ∀ c ∈ φ, c ∉ keptCl → tsel c ∈ T ∧ tsel c ∈ c.supp := by
    intro c hc hck
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc, hck⟩), ?_⟩
    rw [htselφ c hc hck]
    exact hmemrep ⟨Sum.inr ⟨c, hc⟩, houtc ⟨c, hc⟩ (hnotJ c hc hck)⟩
  have htinj : ∀ c ∈ φ, ∀ c' ∈ φ, c ∉ keptCl → c' ∉ keptCl → tsel c = tsel c' → c = c' := by
    intro c hc c' hc' hck hck' heq
    rw [htselφ c hc hck, htselφ c' hc' hck'] at heq
    have := hinj heq
    simp only [Subtype.mk.injEq, Sum.inr.injEq] at this
    exact this
  have hPT : Disjoint P T := by
    rw [Finset.disjoint_left]
    intro e heP heT
    obtain ⟨w, k, rfl⟩ := hPsub e heP
    obtain ⟨c, hcf, hce⟩ := Finset.mem_image.mp heT
    obtain ⟨hc, hck⟩ := Finset.mem_filter.mp hcf
    rw [htselφ c hc hck] at hce
    have := hinj hce
    simp only [Subtype.mk.injEq, reduceCtorEq] at this
  have hPTR : P ∪ T ⊆ R := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨w, k, rfl⟩ := hPsub e he
      exact hrepR _
    · obtain ⟨c, hcf, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hc, hck⟩ := Finset.mem_filter.mp hcf
      rw [htselφ c hc hck]
      exact hrepR _
  have hPind : ((graphicRank n).contract X).Indep P :=
    RankFn.indep_subset _ hind fun e he => hPTR (Finset.mem_union_left _ he)
  have hTind : ((graphicRank n).contract (X ∪ P)).Indep T :=
    RankFn.contract_indep_union_right _ (RankFn.indep_subset _ hind hPTR) hPT
  -- ranks
  have hrankY : grank (X ∪ P) = grank X + P.card := by
    have h1 := (graphicRank n).contract_r_add X P
    have h2 : ((graphicRank n).contract X).r P = P.card := hPind
    rw [Finset.union_comm] at h1
    simp only [graphicRank_r] at h1
    omega
  have hrank : grank ((X ∪ P) ∪ T) = grank (X ∪ P) + T.card := by
    have h1 := (graphicRank n).contract_r_add (X ∪ P) T
    have h2 : ((graphicRank n).contract (X ∪ P)).r T = T.card := hTind
    rw [Finset.union_comm T] at h1
    simp only [graphicRank_r] at h1
    omega
  -- counts
  have haw : narrowCount J + Wd.card ≤ M0.card := narrow_add_wide_le J
  have hkr := kept_le_and_rank_le hφ J hJ
  have hPc : P.card ≤ newCl.card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ 2 fun c _ => by
      unfold KillClause.supp
      exact Finset.card_le_two
  have hnc : newCl.card ≤ Wd.card := Finset.card_image_le.trans Finset.card_attach.le
  have hTc : T.card ≤ φ.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hXJ : grank X ≤ J.card := by
    have h0 := hJ ∅
    have hd0 : deficiency M0 φ ∅ = 0 := by
      unfold deficiency itemUnion
      rw [Finset.biUnion_empty, (graphicRank n).empty]
      simp
    rw [hd0] at h0
    unfold deficiency at h0
    simp only [graphicRank_r] at h0
    show grank (itemUnion M0 φ J) ≤ J.card
    omega
  have hJc : J.card ≤ 2 * narrowCount J + keptCount J := card_le_narrow_kept J hJ
  set Dd := φ.attach.filter (fun c => (Sum.inr c : Item M0 φ) ∉ J) with hDd
  set Kk := φ.attach.filter (fun c => (Sum.inr c : Item M0 φ) ∈ J) with hKk
  have hDK : Dd.card + Kk.card = φ.card := by
    rw [hDd, hKk, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_attach]
  have hTD : T.card ≤ Dd.card := by
    have hsubT : T ⊆ Dd.image (fun c => tsel c.1) := by
      intro e he
      obtain ⟨c, hcf, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hc, hck⟩ := Finset.mem_filter.mp hcf
      exact Finset.mem_image.mpr ⟨⟨c, hc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hnotJ c hc hck⟩, rfl⟩
    exact (Finset.card_le_card hsubT).trans Finset.card_image_le
  have hKK : keptCount J ≤ Kk.card := by
    unfold keptCount
    have hsubK : J.filter (fun i => i.isRight = true) ⊆
        Kk.map ⟨fun c => (Sum.inr c : Item M0 φ), Sum.inr_injective⟩ := by
      intro i hi
      obtain ⟨hiJ, hir⟩ := Finset.mem_filter.mp hi
      rcases i with p | c
      · simp at hir
      · exact Finset.mem_map.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hiJ⟩, rfl⟩
    have := Finset.card_le_card hsubK
    rwa [Finset.card_map] at this
  -- `j` is not forced first (Lemma 4.12)
  have hr4 : grank ((X ∪ P) ∪ T) + 2 ≤ n := by
    have hXr : grank X ≤ 2 * narrowCount J + keptCount J := hXJ.trans hJc
    omega
  -- well formed
  have hwf : WellFormed (keptCl ∪ newCl) := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      rcases Finset.mem_union.mp hc with hck | hcn
      · exact hφ.1 c (hkeptφ c hck)
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hcn
        refine ⟨litPair_ne _, litPair_ne _, ?_⟩
        simp only [newOf, mkKill, litPair_sym2, (litOn_spec (hpr_mem w 0)).2,
          (litOn_spec (hpr_mem w 1)).2]
        exact hpr_ne w
    · intro c hc c' hc' hne
      rcases Finset.mem_union.mp hc with hck | hcn <;>
        rcases Finset.mem_union.mp hc' with hck' | hcn'
      · exact hφ.2.1 c (hkeptφ c hck) c' (hkeptφ c' hck') hne
      · have h2 : c'.supp ⊆ P := Finset.subset_biUnion_of_mem _ hcn'
        exact Finset.disjoint_of_subset_left (hkeptX c hck)
          (Finset.disjoint_of_subset_right h2 hPX.symm)
      · have h1 : c.supp ⊆ P := Finset.subset_biUnion_of_mem _ hcn
        exact Finset.disjoint_of_subset_left h1
          (Finset.disjoint_of_subset_right (hkeptX c' hck') hPX)
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hcn
        obtain ⟨w', -, rfl⟩ := Finset.mem_image.mp hcn'
        have hww : w ≠ w' := fun h1 => hne (by rw [h1])
        rw [Finset.disjoint_left]
        intro e he he'
        rcases hnew_mem he with h1 | h1 <;> rcases hnew_mem he' with h2 | h2 <;>
        · have := hinj (h1.symm.trans h2)
          simp only [Subtype.mk.injEq, Sum.inl.injEq, Prod.mk.injEq] at this
          first
            | exact hww (Subtype.ext this.1)
            | exact absurd this.2 (by decide)
    · have hsU : suppUnion (keptCl ∪ newCl) = suppUnion keptCl ∪ P := by
        ext e
        simp only [suppUnion, hP, Finset.mem_biUnion, Finset.mem_union]
        constructor
        · rintro ⟨c, hc | hc, he⟩
          · exact Or.inl ⟨c, hc, he⟩
          · exact Or.inr ⟨c, hc, he⟩
        · rintro (⟨c, hc, he⟩ | ⟨c, hc, he⟩)
          · exact ⟨c, Or.inl hc, he⟩
          · exact ⟨c, Or.inr hc, he⟩
      rw [hsU]
      have hKind : (graphicRank n).Indep (suppUnion keptCl) :=
        RankFn.indep_subset _ hφ.2.2
          (Finset.biUnion_subset_biUnion_of_subset_left _ fun c hc => hkeptφ c hc)
      have hKX : suppUnion keptCl ⊆ X := Finset.biUnion_subset.mpr hkeptX
      exact RankFn.indep_union_of_contract _ hKind hKX hPind
  refine ⟨keptCl ∪ newCl, hwf, ?_, ?_⟩
  · have hφc : (keptCl ∪ newCl).card ≤ keptCount J + newCl.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (card_kept_le J) _)
    omega
  -- containment
  intro α hα
  obtain ⟨⟨g, hg, rfl⟩, -, hαφ⟩ := hα
  let chosenB : KillClause n → Sym2 (Fin n) → Fin n := fun c t =>
    if t = s(c.a₁, c.b₁) then c.b₁ else c.b₂
  let o : Sym2 (Fin n) → Bool := fun t =>
    decide (∃ c ∈ φ, c ∉ keptCl ∧ tsel c = t ∧ chosenB c t = t.out.1)
  obtain ⟨k, hk, hagree, horient, v, hvj, hvk⟩ :=
    lemmaO2_order_notMin (X ∪ P) T hrank o hg j hr4
  have hβ : assignOf k ∈ house n {j} φ := by
    refine ⟨⟨k, hk, rfl⟩, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_singleton] at hd
      subst hd
      refine ⟨(⟨(d, v), hvj.symm⟩, true), ?_, ?_⟩
      · simp [wideClause]
      · simpa [assignOf] using hvk
    · intro c hc
      by_cases hck : c ∈ keptCl
      · have hcY : c.supp ⊆ X ∪ P := (hkeptX c hck).trans Finset.subset_union_left
        exact (KillClause.sat_agree hagree hcY).mpr
          (hαφ c (Finset.mem_union_left _ hck))
      · obtain ⟨htT, hts⟩ := htsel c hc hck
        obtain ⟨hne1, hne2, -⟩ := hφ.1 c hc
        have hoiff : ∀ t, t = tsel c → (o t = true ↔ chosenB c t = t.out.1) := by
          intro t ht
          simp only [o, decide_eq_true_eq]
          constructor
          · rintro ⟨c', hc', hck', hct, hb⟩
            have : c' = c := htinj c' hc' c hc hck' hck (hct.trans ht)
            subst this
            exact hb
          · intro hb
            exact ⟨c, hc, hck, ht.symm, hb⟩
        have hori := horient _ htT
        by_cases h1 : tsel c = s(c.a₁, c.b₁)
        · have hlt : k c.b₁ < k c.a₁ := by
            rw [h1] at hori
            refine orient_lt hne1 ?_ hori
            have := hoiff _ h1.symm
            simpa [chosenB] using this
          intro hboth
          have := (plitHolds_assignOf_iff k hne1).mp hboth.1
          exact lt_asymm this hlt
        · have h2 : tsel c = s(c.a₂, c.b₂) := by
            simp only [KillClause.supp, Finset.mem_insert, Finset.mem_singleton] at hts
            exact hts.resolve_left h1
          have hlt : k c.b₂ < k c.a₂ := by
            rw [h2] at hori h1
            refine orient_lt hne2 ?_ hori
            have := hoiff _ h2.symm
            simpa [chosenB, h1] using this
          intro hboth
          have := (plitHolds_assignOf_iff k hne2).mp hboth.2
          exact lt_asymm this hlt
  have hβS := hsub hβ
  refine hS (assignOf k) (assignOf g) ?_ hβS
  intro m hm
  by_cases hmJ : (Sum.inl (⟨m, hm⟩, 0) : Item M0 φ) ∈ J
  · have hmX : monoVars m ⊆ X ∪ P :=
      (Finset.subset_biUnion_of_mem (itemSupp M0 φ) hmJ).trans Finset.subset_union_left
    exact monoHolds_agree hagree hmX
  · have hw : (⟨m, hm⟩ : {m // m ∈ M0}) ∈ Wd :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmJ⟩
    set w : {w // w ∈ Wd} := ⟨_, hw⟩
    have hcn : newOf w ∈ newCl := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
    have hcP : (newOf w).supp ⊆ X ∪ P :=
      (Finset.subset_biUnion_of_mem _ hcn).trans Finset.subset_union_right
    have hαc : (newOf w).Sat (assignOf g) := hαφ _ (Finset.mem_union_right _ hcn)
    have hβc : (newOf w).Sat (assignOf k) := (KillClause.sat_agree hagree hcP).mpr hαc
    have h0 := (litOn_spec (hpr_mem w 0)).1
    have h1 := (litOn_spec (hpr_mem w 1)).1
    exact iff_of_false (not_monoHolds_of_kill hk h0 h1 hβc) (not_monoHolds_of_kill hg h0 h1 hαc)

theorem dynamics4 {n s : ℕ}
    (R : SemanticRefutation (↑(LOP n) : Set (Clause (OPair n))) s) (hn : 4 * s + 2 ≤ n) :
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
        exact lemmaLB4 n s (R.dict (t + 1)) (R.S (t + 1)) j φ (R.dict_card _ ht)
          (R.cellUnion _ ht) hwf hj (by omega)
      · refine ⟨φ, hwf, hcard, fun α hα => hCsub ⟨hsub hα, ?_⟩⟩
        exact ordWorld_sat_narrow hα.1 hC' hW

/-- Theorem L with the constant 4, semantic form. -/
theorem main_semantic4 : SemanticMainStatement4 := by
  intro n s _ R
  by_contra hlt
  obtain ⟨φ, hwf, -, hsub⟩ := dynamics4 R (by omega) R.len le_rfl
  obtain ⟨α, hα⟩ := house_nonempty n φ hwf
  have := hsub hα
  rw [R.finish] at this
  exact this

/-- Theorem L with the constant 4, semantic form, `OP n`. -/
theorem main_semantic4_OP : SemanticMainStatement4OP := fun n s hn R =>
  main_semantic4 n s hn (R.mono (by exact_mod_cast OP_subset_LOP n))

/-- Theorem L with the constant 4, PCR term space, `LOP n`, any universe. -/
theorem main_PCR_term4 : PCRTermSpaceMainStatement4.{u} := fun F _ _ n s hn R =>
  main_semantic4 n s hn (toSemanticTerm F _ s R)

/-- Theorem L with the constant 4, PCR term space, `OP n`, any universe. -/
theorem main_PCR_term4_OP : PCRTermSpaceMainStatement4OP.{u} := fun F _ _ n s hn R =>
  main_semantic4_OP n s hn (toSemanticTerm F _ s R)

end LOPPCRSpace
