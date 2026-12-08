# Statements and check levels

Provenance: the derivations were developed with AI assistance (Claude by Anthropic) and checked by AI models of two different families. "Same-family" checks were made by models of the same family as the derivations, working adversarially and rederiving every step from scratch; "cross-family" checks were made by Gemini (Google). No human expert has reviewed the proofs, and nothing here is peer-reviewed.

Setting for every row: n ≥ 2; LOP_n is the formula of [GKT25, Section 7.1.1] with wide clauses of width n − 1; OP_n is LOP_n without the linearity clauses; s is the term space [GKT25, Definition 2.2] of a refutation, in a configurational proof system [GKT25, Section 2.1] or in PCR over an arbitrary field. Section numbers refer to [PROOF.md](PROOF.md).

| Statement | Paper | Check level | Lean |
| :--- | :--- | :--- | :--- |
| s > (n − 2)/4 for LOP_n and OP_n (configurational systems; PCR over any field) | Corollary L++, Section 4.8 | independent derivation, same-family check and cross-family check of the proof; same-family and cross-family checks of the English text | machine-checked (semantic form and PCR term space); statements read against the paper in both families |
| s > (n − 2)/8 | Corollary L+, Section 4.7 | same-family and cross-family checks of the written proof | machine-checked (semantic form and PCR term space); statements read in both families |
| s > (n − 2)/12 | Theorem L, Sections 3–4 | same-family and cross-family checks of the proof, and again of the written note | machine-checked (semantic form, PCR term space, PCR with monomials distinct as exponent vectors); statements read in both families |
| PCR refutation of OP_n (hence LOP_n) of term space ≤ n + 10, any field, coefficients ±1 | Proposition U, Lemmas 5.1, 5.2 | same-family and cross-family checks (proof and independent rule-by-rule execution for n = 2, …, 12) | not formalized; `verify.py` executes it for n ≤ 8 (n ≤ 12 with `--deep`) |
| Least space of an Ord-sequence (the semantic relaxation of Lemma 4.1) is at most ⌈(n − 1)/2⌉; values 1, 1, 2, 2 for n = 2, …, 5 | Remarks 3.1, 3.2 | same-family and cross-family (proof and exhaustive computation) | not formalized; `verify.py` checks n ≤ 4 (n = 5 with `--deep`) and the construction for n ≤ 7 |
| The hypothesis of Lemma 4.11 cannot be weakened to \|D\| + r(Y ∪ T) ≤ n | Remark 4.14 | same-family | `verify.py` checks the example for n ≤ 6 |

What the rows do not say:
- The bounds are linear in the number n of elements, of order √N in the number N = n(n − 1) of variables; they are not linear in N.
- They concern the wide-clause encodings only, not the 3-CNF version with extension variables and not the graph ordering principle GOP(G) on bounded-degree graphs.
- The value ⌈(n − 1)/2⌉ of the second-to-last row is a limit of the method that passes through Lemma 4.1, not an upper bound on refutations.
- The constant 4 is an improvement of the constant, not of the order of growth.
