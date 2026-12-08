import LOPPCRSpace.Items

/-!
# Proof of the compression lemma LB, and theorem L

Paper: Lemma 4.6 and Theorem 4.8. Steps: maximizer of the
deficiency, joint Rado representatives in `M / X`, new killing clauses on the two
representatives of each wide monomial, the free element `v` (`|V(Y ∪ T)| ≤ 2 r(Y ∪ T)`),
the repair by lemma O2 (order form) with `v` first and the representative of each discarded
old clause oriented against its literal, agreement of all monomial values.
-/

namespace LOPPCRSpace

open Finset
open MatroidRado

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ## Agreement on pairs -/

theorem assignOf_agree {k g : Fin n → ℕ} {Y : Finset (Sym2 (Fin n))}
    (hY : ∀ a b, s(a, b) ∈ Y → (k a < k b ↔ g a < g b)) {p : OPair n}
    (hp : s(p.1.1, p.1.2) ∈ Y) : assignOf k p = assignOf g p := by
  have h := hY p.1.2 p.1.1 (by rwa [Sym2.eq_swap])
  simp only [assignOf, decide_eq_decide]
  exact h

theorem monoHolds_agree {k g : Fin n → ℕ} {Y : Finset (Sym2 (Fin n))}
    (hY : ∀ a b, s(a, b) ∈ Y → (k a < k b ↔ g a < g b)) {m : Monomial (OPair n)}
    (hm : monoVars m ⊆ Y) : MonoHolds m (assignOf k) ↔ MonoHolds m (assignOf g) := by
  have hl : ∀ l ∈ m, assignOf k l.1 = assignOf g l.1 := fun l hl =>
    assignOf_agree hY (hm (Finset.mem_image_of_mem _ hl))
  constructor
  · intro h l hlm
    rw [← hl l hlm]
    exact h l hlm
  · intro h l hlm
    rw [hl l hlm]
    exact h l hlm

theorem plitHolds_agree {k g : Fin n → ℕ} {Y : Finset (Sym2 (Fin n))}
    (hY : ∀ a b, s(a, b) ∈ Y → (k a < k b ↔ g a < g b)) {a b : Fin n} (hab : s(a, b) ∈ Y) :
    PLitHolds (assignOf k) a b ↔ PLitHolds (assignOf g) a b := by
  unfold PLitHolds
  have h := hY a b hab
  simp only [assignOf, decide_eq_true_eq]
  rw [h]

theorem KillClause.sat_agree {k g : Fin n → ℕ} {Y : Finset (Sym2 (Fin n))}
    (hY : ∀ a b, s(a, b) ∈ Y → (k a < k b ↔ g a < g b)) {c : KillClause n}
    (hc : c.supp ⊆ Y) : c.Sat (assignOf k) ↔ c.Sat (assignOf g) := by
  unfold KillClause.Sat
  rw [plitHolds_agree hY (hc (by simp [KillClause.supp])),
    plitHolds_agree hY (hc (by simp [KillClause.supp]))]

/-! ## Literals as pair literals -/

/-- The pair literal of a literal: `x_ij = true` is `[j ≺ i]`, `x_ij = false` is `[i ≺ j]`. -/
def litPair (l : OPair n × Bool) : Fin n × Fin n :=
  if l.2 then (l.1.1.2, l.1.1.1) else (l.1.1.1, l.1.1.2)

theorem litPair_sym2 (l : OPair n × Bool) :
    s((litPair l).1, (litPair l).2) = s(l.1.1.1, l.1.1.2) := by
  unfold litPair
  split_ifs
  · exact Sym2.eq_swap
  · rfl

theorem litPair_ne (l : OPair n × Bool) : (litPair l).1 ≠ (litPair l).2 := by
  unfold litPair
  split_ifs
  · exact l.1.2.symm
  · exact l.1.2

theorem litHolds_iff_plit {k : Fin n → ℕ} (hk : Function.Injective k) (l : OPair n × Bool) :
    assignOf k l.1 = l.2 ↔ PLitHolds (assignOf k) (litPair l).1 (litPair l).2 := by
  rw [plitHolds_assignOf_iff k (litPair_ne l)]
  rcases l with ⟨p, b⟩
  have hne : k p.1.1 ≠ k p.1.2 := fun h => p.2 (hk h)
  cases b
  · simp only [litPair, Bool.false_eq_true, ite_false, assignOf, decide_eq_false_iff_not, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h hne, fun h => h.le⟩
  · simp only [litPair, ite_true, assignOf, decide_eq_true_eq]

/-- The killing clause on two literals. -/
def mkKill (l₀ l₁ : OPair n × Bool) : KillClause n :=
  ⟨(litPair l₀).1, (litPair l₀).2, (litPair l₁).1, (litPair l₁).2⟩

theorem mkKill_supp (l₀ l₁ : OPair n × Bool) :
    (mkKill l₀ l₁).supp = {s(l₀.1.1.1, l₀.1.1.2), s(l₁.1.1.1, l₁.1.1.2)} := by
  simp only [KillClause.supp, mkKill, litPair_sym2]

theorem not_monoHolds_of_kill {k : Fin n → ℕ} (hk : Function.Injective k)
    {m : Monomial (OPair n)} {l₀ l₁ : OPair n × Bool} (h₀ : l₀ ∈ m) (h₁ : l₁ ∈ m)
    (hc : (mkKill l₀ l₁).Sat (assignOf k)) : ¬ MonoHolds m (assignOf k) := by
  intro hm
  exact hc ⟨(litHolds_iff_plit hk l₀).mp (hm l₀ h₀), (litHolds_iff_plit hk l₁).mp (hm l₁ h₁)⟩

/-- A literal of `m` on the pair `e`. -/
noncomputable def litOn (m : Monomial (OPair n)) (e : Sym2 (Fin n)) (he : e ∈ monoVars m) :
    OPair n × Bool :=
  Classical.choose (Finset.mem_image.mp he)

theorem litOn_spec {m : Monomial (OPair n)} {e : Sym2 (Fin n)} (he : e ∈ monoVars m) :
    litOn m e he ∈ m ∧ s((litOn m e he).1.1.1, (litOn m e he).1.1.2) = e :=
  Classical.choose_spec (Finset.mem_image.mp he)

/-! ## Non-diagonal supports, orientation -/

theorem not_isDiag_of_mem_itemSupp {M0 : Finset (Monomial (OPair n))}
    {φ : Finset (KillClause n)} (hφ : WellFormed φ) (i : Item M0 φ) {e : Sym2 (Fin n)}
    (he : e ∈ itemSupp M0 φ i) : ¬ e.IsDiag := by
  rcases i with ⟨m, k⟩ | c
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp he
    rw [Sym2.mk_isDiag_iff]
    exact l.1.2
  · obtain ⟨h1, h2, -⟩ := hφ.1 c.1 c.2
    have he' : e ∈ c.1.supp := he
    simp only [KillClause.supp, Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl <;> rw [Sym2.mk_isDiag_iff] <;> assumption

theorem orient_lt {k : Fin n → ℕ} {o : Sym2 (Fin n) → Bool} {a b : Fin n} (hab : a ≠ b)
    (ho : o s(a, b) = true ↔ b = s(a, b).out.1)
    (h : if o s(a, b) then k s(a, b).out.1 < k s(a, b).out.2
      else k s(a, b).out.2 < k s(a, b).out.1) : k b < k a := by
  rcases sym2_out_cases a b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hf : o s(a, b) = false := by
      rcases Bool.eq_false_or_eq_true (o s(a, b)) with h' | h'
      · exact absurd (h1 ▸ ho.mp h') (Ne.symm hab)
      · exact h'
    rw [hf] at h
    simpa [h1, h2] using h
  · have ht : o s(a, b) = true := ho.mpr h1.symm
    rw [ht] at h
    simpa [h1, h2] using h

/-! ## Lemma LB -/

theorem lemmaLB : LemmaLBStatement := by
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
  have hXr : grank X ≤ 4 * narrowCount J := hkr.2
  -- the free element
  have hnd : ∀ e ∈ (X ∪ P) ∪ T, ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨i, -, hei⟩ := Finset.mem_biUnion.mp he
        exact not_isDiag_of_mem_itemSupp hφ i hei
      · obtain ⟨o, -, rfl⟩ := Finset.mem_image.mp (hPTR (Finset.mem_union_left _ he))
        exact not_isDiag_of_mem_itemSupp hφ o.1 (hmemrep o)
    · obtain ⟨o, -, rfl⟩ := Finset.mem_image.mp (hPTR (Finset.mem_union_right _ he))
      exact not_isDiag_of_mem_itemSupp hφ o.1 (hmemrep o)
  have hV := card_verts_le _ hnd
  have hcardV : (insert j (verts ((X ∪ P) ∪ T))).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have := Finset.card_insert_le j (verts ((X ∪ P) ∪ T))
    omega
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardV
  have hvj : v ≠ j := fun h => hv (h ▸ Finset.mem_insert_self _ _)
  have hvY : ∀ e ∈ (X ∪ P) ∪ T, v ∉ e := fun e he hve =>
    hv (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hve⟩))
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
  obtain ⟨k, hk, hagree, horient, hmin⟩ :=
    lemmaO2_order (X ∪ P) T hrank o hg v hvY
  have hβ : assignOf k ∈ house n {j} φ := by
    refine ⟨⟨k, hk, rfl⟩, ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_singleton] at hd
      subst hd
      refine ⟨(⟨(d, v), hvj.symm⟩, true), ?_, ?_⟩
      · simp [wideClause]
      · simpa [assignOf] using hmin d hvj.symm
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

/-- Theorem L (semantic form): any configurational refutation of `LOP n` in term space `s`
has `n < 12 s + 2`. -/
theorem semantic_main : SemanticMainStatement := semantic_main_of house_nonempty lemmaLB

/-- Theorem L (PCR form, any field, `LOP n` and `OP n`). -/
theorem pcr_main : PCRMainStatement ∧ PCRMainStatementOP := pcr_main_of house_nonempty lemmaLB

end LOPPCRSpace
