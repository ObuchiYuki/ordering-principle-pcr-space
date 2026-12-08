# Where the Lean development differs from the written proof

Section numbers refer to [PROOF.md](PROOF.md). File names refer to [lean/LOPPCRSpace/](lean/LOPPCRSpace/).

## Form of the statements

1. **Inequalities.** The paper writes s > (n − 2)/c for c = 12, 8, 4. Lean states the equivalent integer form `n < c * s + 2` (for integers, s > (n − 2)/c ⟺ n ≤ cs + 1 ⟺ n < cs + 2). `verify.py` checks this equivalence for n < 400, s < 120 as a sanity check.
2. **Configurational systems.** Part 1 of Theorem L and of its corollaries is about every configurational proof system in the sense of [GKT25, Section 2.1]. Lean states it through `SemanticRefutation`: a sequence of sets of total 0/1 assignments, from the set of all assignments to the empty set, in which every set is a union of cells of a dictionary of at most s terms and every step either enlarges the set or keeps at least its intersection with the models of one clause of the formula. This is the formal counterpart of term space in configurational systems. The passage from a refutation in a configurational system to such a sequence (each configuration is equivalent over 0/1 assignments to a boolean function of its at most s labelling terms, and each rule is sound over 0/1 assignments) is immediate from the definitions and is on paper; the notion of a configurational system itself is not formalized. For PCR the passage is formalized (`Reduction.lean`).
3. **PCR.** The formal PCR system (`PCRStep`, `PCRRefutation`, `PCRTermRefutation`) has twin variables, boolean axioms y² − y for every variable, complementarity axioms x + x̄ − 1, one monomial per clause, linear combination of two polynomials in memory, multiplication by a variable, and erasure; no bound on degree or length. Two space measures are defined: `termSpace` (distinct terms, exponents forgotten, as in [GKT25, Definition 2.2]) and `monomialSpace` (distinct exponent vectors, which counts x and x² separately and is at least the term space). The paper's part 2 is the `termSpace` form; the `monomialSpace` forms (`main_PCR`, `main_PCR_OP`, `main_PCR_univ`, `main_PCR_OP_univ`) are proved for the constant 12 only, as consequences of the term-space form. The variants of monomial space that count repetitions or coefficients are not stated separately; they are at least the term space.
4. **Fields.** The PCR statements quantify over every field `F` with decidable equality (no restriction classically), in an arbitrary universe for the term-space forms and for `main_PCR_univ`, `main_PCR_OP_univ`; `main_PCR` and `main_PCR_OP` are the universe-0 instances.
5. **Orientation.** The formula `LOP n` is written exactly as in [GKT25, Section 7.1.1] (variables `x_ij`, wide clauses `W_i = ∨_{j≠i} x_ij`). The proof reads `x_ij` as "j precedes i" (Section 2.3), as in the paper.

## Route of the proof

6. **Terms are not normalized.** The paper removes from each dictionary the terms containing both literals of a pair (Lemma 4.1, "Cells"). The formal proof keeps terms as sets of literals on ordered pairs and distinguishes narrow and wide terms through the set of underlying pairs (compare Remark 4.7).
7. **Lemma 4.3.** Only the direction used in the proof (forests are freely orientable, giving Lemma 4.5) is formalized.
8. **Lemma 4.4.** Proved by a different route: a linear functional vanishing on the span of Y with prescribed values on T, combined with a lexicographic key, instead of a shortest directed cycle.
9. **Free element (constants 12 and 8).** The free element of Step 4 is obtained by counting the elements touched by Y ∪ T at once, in the formal compression lemmas for the constants 12 (`lemmaLB`) and 8 (`lemmaLB8`); for the constant 8 the count is that of Lemma 4.9.
10. **Lemma 4.11 (constant 4).** Formalized only for D = {j}, the case used in Lemma 4.12; the case |D| ≥ 2 is not formalized. The route uses neither directed graphs nor sources: the vectors e_v − e_j (v ≠ j) have rank n − 1, so if r(Y ∪ T) + 2 ≤ n one of them lies outside the span of Y ∪ T; a linear functional vanishing on this span and not on that vector is added, with a suitable weight, to the potential of item 8. The resulting order agrees with the given order on Y, realizes the orientation on T, and places v before j; v need not be the minimum. This is what the clause W_j requires (`lemmaO2_order_notMin`).
11. **Graphic matroid and Rado's theorem.** The graphic matroid of K_n is represented by the vectors e_a − e_b over ℚ (`graphicRank`). Rado's theorem (`MatroidRado.RankFn.rado`) is proved for an abstract rank function on finite sets (normalized, monotone, unit increase, submodular); the file `Rado.lean` is taken from the formal development accompanying the companion note on Tseitin formulas, with the namespace renamed.

## Not formalized

12. Proposition U (the upper bound n + 10; Lemmas 5.1 and 5.2) and Remark 5.3. These are checked on paper and by `verify.py` (rule-by-rule execution for small n).
13. Remarks 3.1 and 3.2 (values and constructions for Ord-sequences), Section 7.
14. The passage from a general configurational system to `SemanticRefutation` (item 2). The restriction of a `SemanticRefutation` to the assignments of linear orders (the second half of Lemma 4.1) is part of the formal proof.

## Repository layout

15. The statement files of the original development (one per constant and one for the term-space forms) were merged into `Statement.lean`. The definitions and statements were moved verbatim; only comments and docstrings were changed. The namespace of `Rado.lean` was renamed. No proof was changed.

The Lean side adds no claim beyond the paper.
