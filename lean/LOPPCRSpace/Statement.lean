import Mathlib

/-!
# Linear ordering principle: term space of PCR refutations (statement file)

Definitions and top-level statements only. Imports Mathlib only. This is the file to audit
against the paper (`PROOF.md`, Sections 2 and 6).

General CNF layer. A CNF over a finite variable type `ι` is a set of clauses (finite sets
of literals `(i, b)`, read as `x_i = b`). Semantic (configurational) refutations: a
sequence of sets `S 0, …, S len` of Boolean assignments with `S 0 = univ`, `S len = ∅`,
each step either enlarging the set or containing `S t ∩ Sat(C)` for a clause `C` of the
formula, each `S t` a union of cells of a dictionary of at most `s` monomials. PCR over an
arbitrary field with twin variables `x̄_i`, the usual clause translation, Boolean and
complementarity axioms, download / linear combination / multiplication by a variable /
erasure. Two space measures: `monomialSpace` (distinct exponent vectors) and `termSpace`
(distinct terms, exponents forgotten; Galesi–Kołodziejczyk–Thapen, Definition 2.2).

The formula. `LOP n` (Galesi–Kołodziejczyk–Thapen, ToC 21(6), 2025, Section 7.1.1):
variables `x_ij` for `i ≠ j ∈ Fin n`; linearity `x_ij ∨ x_ji`, antisymmetry
`¬x_ij ∨ ¬x_ji`, transitivity `¬x_ij ∨ ¬x_jk ∨ x_ik` (distinct `i, j, k`), and the wide
clauses `W_i = ∨_{j ≠ i} x_ij`. `OP n` drops the linearity clauses.

Main statements: every semantic refutation, and every PCR refutation over any field, of
`LOP n` or `OP n` (`n ≥ 2`) in space `s` has `n < 12 s + 2` (Theorem L), `n < 8 s + 2`
(Corollary L+) and `n < 4 s + 2` (Corollary L++), i.e. `s > (n − 2)/4`.
-/

namespace LOPPCRSpace

open Finset

/-! ## General CNF layer -/

section CNF

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Boolean assignments. -/
abbrev Assignment : Type _ := ι → Bool

/-- A literal `(i, b)` is `x_i = b`; a clause is a finite set of literals (a disjunction). -/
abbrev Clause : Type _ := Finset (ι × Bool)

/-- A monomial (term): a finite set of literals, read as their conjunction. -/
abbrev Monomial : Type _ := Finset (ι × Bool)

variable {ι}

/-- `α` satisfies the clause `C`. -/
def ClauseSat (C : Clause ι) (α : Assignment ι) : Prop :=
  ∃ l ∈ C, α l.1 = l.2

/-- The monomial `m` evaluates to `1` at `α`. -/
def MonoHolds (m : Monomial ι) (α : Assignment ι) : Prop :=
  ∀ l ∈ m, α l.1 = l.2

/-- `α` and `β` lie in the same cell of the dictionary `M`. -/
def SameCell (M : Finset (Monomial ι)) (α β : Assignment ι) : Prop :=
  ∀ m ∈ M, (MonoHolds m α ↔ MonoHolds m β)

/-- `S` is a union of cells of the dictionary `M`. -/
def IsCellUnion (M : Finset (Monomial ι)) (S : Set (Assignment ι)) : Prop :=
  ∀ α β, SameCell M α β → α ∈ S → β ∈ S

/-- A semantic (configurational) refutation of the CNF `Φ` whose sets are unions of
cells of dictionaries of at most `s` monomials. -/
structure SemanticRefutation (Φ : Set (Clause ι)) (s : ℕ) where
  len : ℕ
  S : ℕ → Set (Assignment ι)
  dict : ℕ → Finset (Monomial ι)
  start : S 0 = Set.univ
  finish : S len = ∅
  step : ∀ t < len, S t ⊆ S (t + 1) ∨ ∃ C ∈ Φ, S t ∩ {α | ClauseSat C α} ⊆ S (t + 1)
  dict_card : ∀ t ≤ len, (dict t).card ≤ s
  cellUnion : ∀ t ≤ len, IsCellUnion (dict t) (S t)

section PCR

variable (F : Type*) [Field F] [DecidableEq F]

/-- PCR variables: `Sum.inl i` is `x_i`, `Sum.inr i` is its twin `x̄_i`. -/
abbrev PCRVar (κ : Type*) : Type _ := κ ⊕ κ

/-- Polynomials over `F` in the PCR variables. -/
abbrev Poly (κ : Type*) : Type _ := MvPolynomial (PCRVar κ) F

/-- The polynomial of a literal that is `1` exactly where the literal is false:
`x̄_i` for the literal `x_i = true`, `x_i` for the literal `x_i = false`. -/
noncomputable def litFalsePoly (l : ι × Bool) : Poly F ι :=
  if l.2 then MvPolynomial.X (Sum.inr l.1) else MvPolynomial.X (Sum.inl l.1)

/-- The usual translation of a clause: the product of its falsified-literal polynomials
(it vanishes exactly where the clause is satisfied). -/
noncomputable def clausePoly (C : Clause ι) : Poly F ι :=
  ∏ l ∈ C, litFalsePoly F l

/-- The PCR axioms of the CNF `Φ`: clause polynomials, Boolean axioms `y² − y` for every
variable, complementarity axioms `x_i + x̄_i − 1`. -/
def cnfAxioms (Φ : Set (Clause ι)) : Set (Poly F ι) :=
  {p | ∃ C ∈ Φ, p = clausePoly F C} ∪
  {p | ∃ i : PCRVar ι, p = MvPolynomial.X i ^ 2 - MvPolynomial.X i} ∪
  {p | ∃ i : ι, p = MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i) - 1}

/-- One PCR step between configurations: axiom download, linear combination of two
polynomials in memory, multiplication by a variable, erasure. -/
inductive PCRStep (Ax : Set (Poly F ι)) : Finset (Poly F ι) → Finset (Poly F ι) → Prop
  | download (C : Finset (Poly F ι)) (p : Poly F ι) (hp : p ∈ Ax) :
      PCRStep Ax C (insert p C)
  | lincomb (C : Finset (Poly F ι)) (p q : Poly F ι) (hp : p ∈ C) (hq : q ∈ C) (a b : F) :
      PCRStep Ax C (insert (a • p + b • q) C)
  | mulVar (C : Finset (Poly F ι)) (p : Poly F ι) (hp : p ∈ C) (i : PCRVar ι) :
      PCRStep Ax C (insert (MvPolynomial.X i * p) C)
  | erase (C : Finset (Poly F ι)) (p : Poly F ι) :
      PCRStep Ax C (C.erase p)

/-- Monomial space of a configuration: the number of distinct monomials occurring in it. -/
def monomialSpace (C : Finset (Poly F ι)) : ℕ :=
  (C.biUnion fun p => p.support).card

/-- A PCR refutation from the axioms `Ax` in monomial space at most `s`. -/
structure PCRRefutation (Ax : Set (Poly F ι)) (s : ℕ) where
  len : ℕ
  C : ℕ → Finset (Poly F ι)
  start : C 0 = ∅
  finish : (1 : Poly F ι) ∈ C len
  step : ∀ t < len, PCRStep F Ax (C t) (C (t + 1))
  space : ∀ t ≤ len, monomialSpace F (C t) ≤ s

end PCR

end CNF

/-! ## The linear ordering principle -/

section LOP

variable (n : ℕ)

/-- Ordered pairs `(i, j)` with `i ≠ j`: the variables `x_ij` of `LOP n`. -/
abbrev OPair : Type := {p : Fin n × Fin n // p.1 ≠ p.2}

variable {n}

/-- The reversed pair `(j, i)`. -/
def OPair.swap (p : OPair n) : OPair n := ⟨(p.1.2, p.1.1), p.2.symm⟩

/-- The transitivity clause `¬x_ij ∨ ¬x_jk ∨ x_ik` for `p = (i, j)`, `q = (j, k)`, `i ≠ k`. -/
def transClause (p q : OPair n) (h : p.1.1 ≠ q.1.2) : Clause (OPair n) :=
  {(p, false), (q, false), (⟨(p.1.1, q.1.2), h⟩, true)}

variable (n)

/-- Linearity clauses `x_ij ∨ x_ji`. -/
def linClauses : Finset (Clause (OPair n)) :=
  univ.image fun p : OPair n => {(p, true), (p.swap, true)}

/-- Antisymmetry clauses `¬x_ij ∨ ¬x_ji`. -/
def antiClauses : Finset (Clause (OPair n)) :=
  univ.image fun p : OPair n => {(p, false), (p.swap, false)}

/-- Transitivity clauses `¬x_ij ∨ ¬x_jk ∨ x_ik` (`i, j, k` distinct). -/
def transClauses : Finset (Clause (OPair n)) :=
  ((univ : Finset (OPair n × OPair n)).filter
      (fun q => q.1.1.2 = q.2.1.1 ∧ q.1.1.1 ≠ q.2.1.2)).attach.image
    fun q => transClause q.1.1 q.1.2 (Finset.mem_filter.mp q.2).2.2

/-- The wide clause `W_i = ∨_{j ≠ i} x_ij`. -/
def wideClause (i : Fin n) : Clause (OPair n) :=
  (univ.filter fun p : OPair n => p.1.1 = i).image fun p => (p, true)

/-- All wide clauses. -/
def wideClauses : Finset (Clause (OPair n)) :=
  univ.image (wideClause n)

/-- The linear ordering principle `LOP n`. -/
def LOP : Finset (Clause (OPair n)) :=
  linClauses n ∪ antiClauses n ∪ transClauses n ∪ wideClauses n

/-- The ordering principle `OP n` (no linearity clauses). -/
def OP : Finset (Clause (OPair n)) :=
  antiClauses n ∪ transClauses n ∪ wideClauses n

end LOP

/-! ## Main statements (theorem L) -/

/-- Theorem L, semantic form: any configurational refutation of `LOP n` (`n ≥ 2`) in term
space `s` has `n < 12 s + 2`. -/
def SemanticMainStatement : Prop :=
  ∀ (n s : ℕ), 2 ≤ n → SemanticRefutation (↑(LOP n) : Set (Clause (OPair n))) s →
    n < 12 * s + 2

/-- Theorem L, PCR form: over any field, any PCR refutation of `LOP n` (`n ≥ 2`) in
distinct-monomial space `s` has `n < 12 s + 2`. -/
def PCRMainStatement : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (n s : ℕ), 2 ≤ n →
    PCRRefutation F (cnfAxioms F (↑(LOP n) : Set (Clause (OPair n)))) s → n < 12 * s + 2

/-- Theorem L for `OP n` (PCR form). -/
def PCRMainStatementOP : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (n s : ℕ), 2 ≤ n →
    PCRRefutation F (cnfAxioms F (↑(OP n) : Set (Clause (OPair n)))) s → n < 12 * s + 2

universe u

/-! ## Term space (GKT, Definition 2.2) and further forms of Theorem L (constant 12) -/

section Term

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Type*) [Field F] [DecidableEq F]

/-- The term of a PCR monomial: the set of its literals (`x_i ↦ (i, true)`,
`x̄_i ↦ (i, false)`), exponents forgotten. -/
def termOfExp (d : PCRVar ι →₀ ℕ) : Monomial ι :=
  d.support.image (Sum.elim (fun i => (i, true)) (fun i => (i, false)))

/-- Term space of a configuration (GKT Definition 2.2): the number of distinct terms
represented by its monomials. -/
def termSpace (C : Finset (Poly F ι)) : ℕ :=
  ((C.biUnion fun p => p.support).image termOfExp).card

/-- A PCR refutation from the axioms `Ax` in term space at most `s`. -/
structure PCRTermRefutation (Ax : Set (Poly F ι)) (s : ℕ) where
  len : ℕ
  C : ℕ → Finset (Poly F ι)
  start : C 0 = ∅
  finish : (1 : Poly F ι) ∈ C len
  step : ∀ t < len, PCRStep F Ax (C t) (C (t + 1))
  space : ∀ t ≤ len, termSpace F (C t) ≤ s

end Term

/-- Theorem L, PCR form in term space (GKT Definition 2.2), any field (any universe). -/
def PCRTermSpaceMainStatement : Prop :=
  ∀ (F : Type u) [Field F] [DecidableEq F] (n s : ℕ), 2 ≤ n →
    PCRTermRefutation F (cnfAxioms F (↑(LOP n) : Set (Clause (OPair n)))) s → n < 12 * s + 2

/-- Theorem L for `OP n`, PCR form in term space, any field (any universe). -/
def PCRTermSpaceMainStatementOP : Prop :=
  ∀ (F : Type u) [Field F] [DecidableEq F] (n s : ℕ), 2 ≤ n →
    PCRTermRefutation F (cnfAxioms F (↑(OP n) : Set (Clause (OPair n)))) s → n < 12 * s + 2

/-- Theorem L for `OP n`, semantic (configurational) form. -/
def SemanticMainStatementOP : Prop :=
  ∀ (n s : ℕ), 2 ≤ n → SemanticRefutation (↑(OP n) : Set (Clause (OPair n))) s →
    n < 12 * s + 2

/-- Theorem L, PCR form (distinct exponent vectors), fields in any universe. -/
def PCRMainStatementUniv : Prop :=
  ∀ (F : Type u) [Field F] [DecidableEq F] (n s : ℕ), 2 ≤ n →
    PCRRefutation F (cnfAxioms F (↑(LOP n) : Set (Clause (OPair n)))) s → n < 12 * s + 2

/-- Theorem L for `OP n`, PCR form (distinct exponent vectors), fields in any universe. -/
def PCRMainStatementOPUniv : Prop :=
  ∀ (F : Type u) [Field F] [DecidableEq F] (n s : ℕ), 2 ≤ n →
    PCRRefutation F (cnfAxioms F (↑(OP n) : Set (Clause (OPair n)))) s → n < 12 * s + 2

/-- `PCRMainStatement` is the universe-`0` instance of `PCRMainStatementUniv`. -/
theorem pcrMainStatement_iff_univ : PCRMainStatement ↔ PCRMainStatementUniv.{0} := Iff.rfl

/-- `PCRMainStatementOP` is the universe-`0` instance of `PCRMainStatementOPUniv`. -/
theorem pcrMainStatementOP_iff_univ : PCRMainStatementOP ↔ PCRMainStatementOPUniv.{0} :=
  Iff.rfl

/-! ## Corollary L+ (constant 8) -/

/-- Corollary L+, semantic form, for `LOP n`: `n < 8 s + 2`, i.e. `s > (n − 2)/8`. -/
def SemanticMainStatement8 : Prop :=
  ∀ (n s : ℕ), 2 ≤ n → SemanticRefutation (↑(LOP n) : Set (Clause (OPair n))) s →
    n < 8 * s + 2

/-- Corollary L+, semantic form, for `OP n`: `n < 8 s + 2`. -/
def SemanticMainStatement8OP : Prop :=
  ∀ (n s : ℕ), 2 ≤ n → SemanticRefutation (↑(OP n) : Set (Clause (OPair n))) s →
    n < 8 * s + 2

/-- Corollary L+, PCR term space, any field (any universe), for `LOP n`. -/
def PCRTermSpaceMainStatement8 : Prop :=
  ∀ (F : Type u) [Field F] [DecidableEq F] (n s : ℕ), 2 ≤ n →
    PCRTermRefutation F (cnfAxioms F (↑(LOP n) : Set (Clause (OPair n)))) s → n < 8 * s + 2

/-- Corollary L+, PCR term space, any field (any universe), for `OP n`. -/
def PCRTermSpaceMainStatement8OP : Prop :=
  ∀ (F : Type u) [Field F] [DecidableEq F] (n s : ℕ), 2 ≤ n →
    PCRTermRefutation F (cnfAxioms F (↑(OP n) : Set (Clause (OPair n)))) s → n < 8 * s + 2

/-! ## Corollary L++ (constant 4) -/

/-- Corollary L++, semantic form, for `LOP n`: `n < 4 s + 2`, i.e. `s > (n − 2)/4`. -/
def SemanticMainStatement4 : Prop :=
  ∀ (n s : ℕ), 2 ≤ n → SemanticRefutation (↑(LOP n) : Set (Clause (OPair n))) s →
    n < 4 * s + 2

/-- Corollary L++, semantic form, for `OP n`: `n < 4 s + 2`. -/
def SemanticMainStatement4OP : Prop :=
  ∀ (n s : ℕ), 2 ≤ n → SemanticRefutation (↑(OP n) : Set (Clause (OPair n))) s →
    n < 4 * s + 2

/-- Corollary L++, PCR term space, any field (any universe), for `LOP n`. -/
def PCRTermSpaceMainStatement4 : Prop :=
  ∀ (F : Type u) [Field F] [DecidableEq F] (n s : ℕ), 2 ≤ n →
    PCRTermRefutation F (cnfAxioms F (↑(LOP n) : Set (Clause (OPair n)))) s → n < 4 * s + 2

/-- Corollary L++, PCR term space, any field (any universe), for `OP n`. -/
def PCRTermSpaceMainStatement4OP : Prop :=
  ∀ (F : Type u) [Field F] [DecidableEq F] (n s : ℕ), 2 ≤ n →
    PCRTermRefutation F (cnfAxioms F (↑(OP n) : Set (Clause (OPair n)))) s → n < 4 * s + 2

end LOPPCRSpace
