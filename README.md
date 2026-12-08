# Term Space of PCR Refutations of the Linear Ordering Principle with Wide Clauses Is Linear in the Number of Elements

**For every n ≥ 2 and every field, every PCR refutation of the linear ordering principle LOP_n with wide clauses, or of its subformula OP_n, has term space s > (n − 2)/4 (machine-checked in Lean; also with the constants 12 and 8). A refutation of term space at most n + 10 exists (on paper). The bound is linear in the number n of elements, that is, of order √N in the number N = n(n − 1) of variables.**

[![verify](https://github.com/ObuchiYuki/ordering-principle-pcr-space/actions/workflows/verify.yml/badge.svg)](https://github.com/ObuchiYuki/ordering-principle-pcr-space/actions/workflows/verify.yml)
[![lean](https://github.com/ObuchiYuki/ordering-principle-pcr-space/actions/workflows/lean.yml/badge.svg)](https://github.com/ObuchiYuki/ordering-principle-pcr-space/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24968891.svg)](https://doi.org/10.5281/zenodo.24968891)

**Author:** Yuki Obuchi  
**First published:** 2026-12-08  
**DOI:** [10.5281/zenodo.24968891](https://doi.org/10.5281/zenodo.24968891) (all versions)  
**Status:** research note (not peer-reviewed). The lower bounds are machine-checked in Lean 4 ([lean/](lean/)); the upper bound (Proposition U) is proved on paper only. Developed with AI assistance and checked by AI models of two families; no human expert has reviewed the proofs.

## The setting

- **The formula.** LOP_n is the CNF of [GKT25, Section 7.1.1] (the formula of their Corollary 7.2), with variables x_ij for i ≠ j in [n] (N = n(n − 1) of them) and the clauses
  1. linearity x_ij ∨ x_ji,
  2. antisymmetry ¬x_ij ∨ ¬x_ji,
  3. transitivity ¬x_ij ∨ ¬x_jk ∨ x_ik (i, j, k distinct),
  4. wide clauses W_i = ∨_{j ≠ i} x_ij, one of width n − 1 per element.

  OP_n is LOP_n without the linearity clauses. Up to the renaming x_ij ↦ x_ji, OP_n is the graph tautology GT_n of Alekhnovich, Ben-Sasson, Razborov and Wigderson [ABRW02, Definition 3.12].
- **The proof system.** Polynomial calculus resolution (PCR) over a field F, with twin variables x̄ for negated literals, boolean and complementarity axioms, linear combination, multiplication by a literal, and deletion, in the configurational form of [GKT25, Section 2]. No restriction on degree, length, reuse of axioms or characteristic.
- **The measure.** The term space of a configuration is the number of distinct terms (monomials without coefficients) occurring in it [GKT25, Definition 2.2]; the term space of a refutation is the maximum over its configurations. It is at most each variant of monomial space that counts repetitions or coefficients, so lower bounds carry over to those.

## Results

| | Statement | How it is checked |
| :--- | :--- | :--- |
| **Corollary L++** | For n ≥ 2 and F ∈ {LOP_n, OP_n}: every refutation in a configurational proof system [GKT25, Section 2.1], and every PCR refutation over any field, has term space s > (n − 2)/4, that is, n ≤ 4s + 1, or s ≥ ⌈(n − 1)/4⌉ | **Lean 4**: `main_semantic4`, `main_semantic4_OP`, `main_PCR_term4`, `main_PCR_term4_OP` |
| Corollary L+ | The same with s > (n − 2)/8 | **Lean 4**: `main_semantic8`, `main_semantic8_OP`, `main_PCR_term8`, `main_PCR_term8_OP` |
| Theorem L | The same with s > (n − 2)/12 | **Lean 4**: `main_semantic`, `main_semantic_OP`, `main_PCR_term`, `main_PCR_term_OP`, and `main_PCR`, `main_PCR_OP` (monomials distinct as exponent vectors) |
| Proposition U | For every n ≥ 2 and every field, OP_n (hence LOP_n) has a PCR refutation of term space at most n + 10, with coefficients ±1 | **Paper only** (Section 5 of [PROOF.md](PROOF.md)); `verify.py` runs the refutation rule by rule for small n |

Together: the least term space of a PCR refutation of LOP_n or OP_n lies between (n − 2)/4 and n + 10, so the two bounds agree up to a constant factor. In terms of the number of variables N = n(n − 1), the term space is of order √N; there is no bound linear in N for these formulas. The constants 12, 8 and 4 come from three versions of the same compression step (Remark 4.14 of [PROOF.md](PROOF.md)); the improvement from 12 to 4 changes the constant, not the order of growth.

## Where this sits

- **Known bound.** For the same formula and the same measure, the lower bound known to us in the published literature is Ω(√n): "Over any field, refuting LOP_n requires PCR space Ω(√n)" [GKT25, Corollary 7.2]. It is derived from the graph ordering principle on bounded-degree graphs, through the degree lower bound of Galesi and Lauria and the width-to-space relation [GKT25, Theorem 6.4]. Applied to LOP_n directly, that relation gives nothing, because the wide clauses have width n − 1.
- **Resolution.** For resolution, clause space more than n/2 is known for GT_n [ABRW02, Theorem 3.13].
- **Questions in the literature.** Several sources state the polynomial calculus space of ordering principle formulas as open ([GKT25, Section 1.1], [FLMNV25, Sections 1.1 and 9], [LMNV25, Section 4], [Bon17, Question 5.2]); the passages are quoted in Section 1 of [PROOF.md](PROOF.md). The results here concern the **wide-clause encodings only**. They give the case of graph tautologies GT_n named in [Bon17, Question 5.2]. They do not cover the constant-width versions (the graph ordering principle GOP(G) on bounded-degree graphs, and the 3-CNF version of LOP_n with extension variables), for which most of these passages are naturally read and for which the question remains open; nor Question 5.2 in general, nor functional pigeonhole formulas.
- **Method.** The argument follows the locality-lemma approach of [ABRW02] and of Bonacina and Galesi [BG15]. The new ingredient is the witness structure: instead of products of flippable sets on disjoint blocks, the house is described by binary clauses on pairs that are independent in the graphic matroid of K_n, over the set of linear orders, which is not a product; Hall's theorem is replaced by Rado's theorem in a contraction of that matroid. For the ordinary pigeonhole principle the same skeleton (with a partition matroid) coincides step by step with the known proof [Bon17, Theorem 5.1]. The same skeleton, with a cographic matroid, is used for Tseitin formulas in a companion note [Tse26].
- **Literature search.** Our search covered the sources quoted, citing-paper lists in two bibliographic indexes, the titles of the 2026 ECCC reports, arXiv searches and web keyword searches; it did not cover Google Scholar citation lists or a complete arXiv cs.LO listing. Within that range we did not find a lower bound linear in n stated for these formulas and this measure. This does not establish priority.

## The idea

1. **Reduction to orders (Lemma 4.1).** Restrict every configuration to the n! assignments that encode linear orders. On them, every term becomes a conjunction of "a precedes b" literals, and the wide clause W_i says "i is not the minimum". A refutation of term space s becomes a sequence of sets of orders, each a union of cells of at most s such terms, going from all orders to none, where each step either enlarges the set or removes only orders whose minimum is one fixed element.
2. **Houses.** Carry along a nonempty set of orders H(φ) cut out by "killing 2-clauses" (two literals on distinct pairs are not both true), whose supporting pairs are pairwise distinct and form a forest in K_n. Forests are exactly the freely orientable pair sets (Lemma 4.3), so H(φ) is never empty.
3. **Compression (Lemma 4.6).** After each download of a wide clause W_j, rebuild φ with at most 2s clauses: take a deficiency-maximizing family of supports (two copies per term), choose Rado transversals in the contraction of the graphic matroid, and kill each "wide" term by a 2-clause on two of its pairs. Repair any order of the new house into an order of the old house in the same cell; for the constant 4 the repaired order puts first an element v ≠ j with no incoming arc in the directed graph formed by the pairs that must be preserved (Lemma 4.11); such an element exists in every connected component of that graph, and there are at least two components as soon as n ≥ 2s + |φ| + 2.
4. **Contradiction.** If n ≥ 4s + 2, the invariant survives to the end, where the set of orders is empty but the house is not.

[PROOF.md](PROOF.md) is the full note: definitions, proofs, the upper bound, the formalization, and limits. [STATEMENTS.md](STATEMENTS.md) lists every statement with its check level.

## Lean formalization

[lean/](lean/) has about 3,800 lines (Lean 4, Mathlib rev `d13f23b7`, toolchain v4.34.1). There is no `sorry`, `admit`, `native_decide` or added axiom. All 32 theorems listed in [lean/LOPPCRSpace/Axioms.lean](lean/LOPPCRSpace/Axioms.lean) depend only on `propext`, `Classical.choice` and `Quot.sound` ([lean/axioms.txt](lean/axioms.txt), [lean/build-full.log](lean/build-full.log)).

| Paper ([PROOF.md](PROOF.md)) | Lean file | Declaration |
| :--- | :--- | :--- |
| Definitions (Section 2): LOP_n, OP_n, PCR, term space, semantic refutations | `Statement.lean` | `LOP`, `OP`, `PCRStep`, `termSpace`, `PCRTermRefutation`, `SemanticRefutation` |
| Corollary L++ (n < 4s + 2), semantic form | `LemmaLB4.lean` | `main_semantic4`, `main_semantic4_OP` |
| Corollary L++, PCR term space, any field | `LemmaLB4.lean` | `main_PCR_term4`, `main_PCR_term4_OP` |
| Lemma 4.12 (compression, n ≥ 2s + \|φ\| + 2) and Lemma 4.11 for D = {j} | `LemmaLB4.lean` | `lemmaLB4`, `lemmaO2_order_notMin` |
| Corollary L+ (n < 8s + 2) and Lemma 4.9 | `LemmaLB8.lean` | `main_semantic8`, `main_semantic8_OP`, `main_PCR_term8`, `main_PCR_term8_OP`, `lemmaLB8` |
| Theorem L (n < 12s + 2) | `Main.lean`, `MainTerm.lean` | `main_semantic`, `main_semantic_OP`, `main_PCR_term`, `main_PCR_term_OP`, `main_PCR`, `main_PCR_OP`, `main_PCR_univ`, `main_PCR_OP_univ` |
| Lemma 4.6 (compression) and Theorem 4.8 | `LemmaLB.lean`, `LemmaLBProof.lean`, `Items.lean` | `lemmaLB`, `dynamics`, `semantic_main` |
| Lemma 4.1 (reduction, PCR to semantic) | `Reduction.lean` | `pcr_main_of_semantic`, `pcr_main_OP_of_semantic` |
| Lemmas 4.2, 4.4, 4.5 (graphic matroid, freedom, nonempty houses) | `Graphic.lean`, `OrderO2.lean` | `graphicRank`, `card_verts_le`, `lemmaO2_order`, `house_nonempty` |
| Rado's theorem | `Rado.lean` | `MatroidRado.RankFn.rado` |
| Unit tests (clause sets for n = 2, 3; n! models; unsatisfiability; refutations of OP_2 exist; none in space 0) | `Tests.lean`, `StatementTests.lean`, `SatTests.lean`, `RefutationTests.lean` | `example`s and test lemmas |

All declarations except Rado's theorem are in the namespace `LOPPCRSpace`.

**Not formalized:** Proposition U (the upper bound n + 10, Lemmas 5.1 and 5.2); Lemma 4.11 for |D| ≥ 2 (not needed); the passage from an abstract configurational proof system to the formal `SemanticRefutation` (immediate from the definitions); Remarks 3.1 and 3.2. [DEVIATIONS.md](DEVIATIONS.md) lists every place where the Lean route differs from the written proof.

**Trust base.** The Lean kernel checks the proofs, but it does not check that `Statement.lean` says what the paper says. That file is kept short (definitions and statements only, importing only Mathlib) so that a reader can compare it with Section 2 of the note and with [GKT25, Sections 2 and 7.1.1]. [lean/Challenge.lean](lean/Challenge.lean) restates the main theorems with `sorry` on top of `Statement.lean` alone, and [lean/comparator.json](lean/comparator.json) lists them for a check with Comparator (three standard axioms permitted).

```sh
cd lean && lake exe cache get && lake build && lake env lean LOPPCRSpace/Axioms.lean
```

## Verifier

[verify.py](verify.py) uses only the Python standard library (3.10+) and exact arithmetic. It checks small instances and the arithmetic of the statements, not the theorems:
- the formulas for n ≤ 4: unsatisfiability, the n! models of the narrow clauses, the identity "W_i holds iff i is not the minimum", the renaming of OP_n to GT_n;
- Lemma 4.3 exhaustively for n ≤ 4; Lemmas 4.4 and 4.11 on random instances for n ≤ 6, by brute force over all orders; the example showing that the hypothesis of Lemma 4.11 cannot be weakened;
- the compression construction (Steps 1–3 of Lemma 4.6 under the hypothesis of Lemma 4.12) carried out literally on random instances for n ≤ 6, with its conclusion checked over all orders;
- the least space of the semantic relaxation for n ≤ 4 (Remarks 3.1, 3.2);
- the refutation of Proposition U executed rule by rule over F_2, F_3 and Q for n ≤ 8: it ends with 1 and has term space 7, 12 and n + 10 for n = 2, 3 and n ≥ 4.

```sh
python3 verify.py          # about 10 seconds
python3 verify.py --deep   # larger n, about 1 minute
```

## Scope and limits

- **Elements, not variables.** The bound is linear in the number n of elements and of order √N in the number N = n(n − 1) of variables (and smaller still in terms of the formula size, which is of order n³). By Proposition U, no bound linear in N holds for these formulas.
- **Wide clauses only.** Nothing is claimed for the 3-CNF version with extension variables or for GOP(G) on bounded-degree graphs; the argument as written does not apply to them (Section 7, item 2 of [PROOF.md](PROOF.md)). A lower bound for LOP_n does not imply one for GOP(G).
- **Other families.** Nothing is claimed for functional pigeonhole formulas, for r-semiwide formulas in general, or for the general question whether PCR space is at least linear in resolution width for k-CNF formulas.
- **Constants.** The constant 4 is not shown to be best possible. Any argument that goes only through the reduction of Lemma 4.1 cannot give more than ⌈(n − 1)/2⌉ (Remark 3.2); that value is a limit of the method, not an upper bound on refutations.

## How it was checked

- The derivations were developed with AI assistance (Claude by Anthropic).
- The proofs were checked by AI models of two different families: adversarial same-family checks that rederived every step from scratch, and cross-family checks by Gemini (Google). The constant-4 version had an independent derivation, a same-family check and a cross-family check. The English text of the note was checked again in both families.
- The Lean statements were read against the paper and against [GKT25] by AI models of both families. The full Lean development was rebuilt from scratch.
- The upper bound (Proposition U) is checked on paper by both families and by computation; it is not formalized.
- No human expert has reviewed the proofs, and the note is not peer-reviewed.

## References

- [ABRW02] M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson. Space complexity in propositional calculus. SIAM J. Comput. 31(4) (2002) 1184–1211.
- [BG15] I. Bonacina, N. Galesi. A framework for space complexity in algebraic proof systems. J. ACM 62(3), Article 23, 2015.
- [Bon17] I. Bonacina. Space in Weak Propositional Proof Systems. Springer, 2017.
- [FLMNV25] Y. Filmus, M. Lauria, M. Mikša, J. Nordström, M. Vinyals. Towards an understanding of polynomial calculus: new separations and lower bounds. Theory of Computing 21, Article 4, 2025.
- [GKT25] N. Galesi, L. A. Kołodziejczyk, N. Thapen. Polynomial calculus space and resolution width. Theory of Computing 21, Article 6, 2025.
- [LMNV25] M. Lauria, M. Mikša, J. Nordström, M. Vinyals. A simplified proof for the monomial space complexity of random 4-CNF formulas in polynomial calculus. To appear in Theory of Computing (2026).
- [Tse26] Y. Obuchi. Monomial space lower bounds for PCR refutations of Tseitin formulas: terminal separation and linear bounds on expanders. Research note, 2026. Zenodo, doi 10.5281/zenodo.24968873. https://github.com/ObuchiYuki/tseitin-pcr-linear-space

The full list is in [PROOF.md](PROOF.md).

## How to cite

Use GitHub's "Cite this repository" button, or see [CITATION.cff](CITATION.cff).

> Yuki Obuchi. *Term Space of PCR Refutations of the Linear Ordering Principle with Wide Clauses Is Linear in the Number of Elements.* Research note, 2026. Zenodo. https://doi.org/10.5281/zenodo.24968891. https://github.com/ObuchiYuki/ordering-principle-pcr-space

## Acknowledgments

The argument was found, and the proofs, the verifier and the Lean formalization were drafted and checked, with the help of AI assistants: Claude by Anthropic, and Gemini by Google for the cross-family checks.

## License

Code (`verify.py`, `lean/`): [MIT](LICENSE). Text (README, PROOF.md, STATEMENTS.md, DEVIATIONS.md, `paper/`): [CC BY 4.0](LICENSE-docs).
