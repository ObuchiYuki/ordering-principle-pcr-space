# Term Space of PCR Refutations of the Linear Ordering Principle with Wide Clauses Is Linear in the Number of Elements

Yuki Obuchi. Research note, first published 2026-12-08. https://github.com/ObuchiYuki/ordering-principle-pcr-space

The derivations were developed with AI assistance and checked by AI models of two different families (Section 7, item 10). The note has not been peer-reviewed.

## Abstract

Let $\mathrm{LOP}_n$ be the CNF formula of the linear ordering principle on $n \ge 2$ elements in the encoding with one clause of width $n - 1$ per element (the formula of [GKT25, Corollary 7.2]), and let $\mathrm{OP}_n$ be the formula obtained from it by removing the linearity clauses; up to a renaming of variables, $\mathrm{OP}_n$ is the graph tautology $\mathrm{GT}_n$ of [ABRW02]. We show that every refutation of $\mathrm{LOP}_n$ or of $\mathrm{OP}_n$ in polynomial calculus resolution (PCR), over an arbitrary field, contains a configuration with more than $(n - 2)/12$ distinct terms (monomials without coefficients); a sharper count in the same argument gives $(n - 2)/8$, and, in addition, a modification of the repair step gives $(n - 2)/4$. The same bounds hold for the term space of refutations in every configurational proof system in the sense of Galesi, Kołodziejczyk and Thapen. No assumption is made on the degree or the length of the refutation, on the reuse of axioms, or on the characteristic. In the other direction we give, for every $n$ and every field, a PCR refutation of $\mathrm{OP}_n$ in which every configuration has at most $n + 10$ distinct terms, so the lower and upper bounds agree up to a constant factor. The lower bound known to us in the published literature for these formulas and this measure is $\Omega(\sqrt{n})$ [GKT25, Corollary 7.2]. The result covers, in particular, the case of graph tautologies named in Question 5.2 of [Bon17]. The bound is linear in the number $n$ of elements; since the formulas have $N = n(n - 1)$ variables, it is of the order of $\sqrt{N}$ in terms of the number of variables. It concerns the encoding with wide clauses only. The constant-width versions of the ordering principle (the graph ordering principle over graphs of bounded degree, and the 3-CNF version with extension variables), which the open statements in the literature are for the most part naturally read as concerning, are not covered, and the argument as written does not apply to them; for these versions, and for functional pigeonhole formulas, the question remains open. The proof follows the locality-lemma approach of [ABRW02] and of Bonacina and Galesi, with the product structure of the witnesses replaced by independent sets of the graphic matroid of the complete graph $K_n$: a nonempty set of linear orders, defined by binary clauses on pairwise distinct pairs of elements whose union is a forest in $K_n$, is carried along the refutation, and after each download of a wide clause a compression lemma, based on a deficiency-maximizing family and on Rado's theorem on independent transversals in a contraction of that matroid, replaces it by a set of the same kind with at most $2s$ binary clauses, where $s$ is the space. The lower bounds, with the constants $12$, $8$ and $4$, have machine-checked proofs in Lean 4 with Mathlib, in the semantic form and for PCR term space; the formal statements have been read against the definitions of [GKT25] by AI models, and the upper bound is not formalized (Section 6). The derivations and checks were made with AI assistance; the note has not been peer-reviewed.

## Main results

Throughout, $n \ge 2$ is an integer, $[n] = \{1, \dots, n\}$, $\mathbb{F}$ is an arbitrary field, and $s$ denotes the term space of the refutation under consideration (Section 2.2).

Theorem L (lower bound). Let $n \ge 2$, and let $F$ be either $\mathrm{LOP}_n$ or $\mathrm{OP}_n$ (Section 2.1).

1. In every configurational proof system in the sense of [GKT25, Section 2.1] (each configuration is semantically equivalent, over 0/1 assignments, to a boolean function of at most $s$ terms labelling it, and each rule is sound over 0/1 assignments), every refutation of $F$ has term space
$$s > \frac{n - 2}{12}.$$
2. In particular, for every field $\mathbb{F}$ (characteristic $2$ included), every configurational PCR refutation of $F$ over $\mathbb{F}$ (with twin variables $x_{ij}, \bar{x}_{ij}$; no restriction on degree, length, reuse of axioms, cancellation or deletion) contains a configuration with more than $(n - 2)/12$ distinct terms. The same lower bound therefore holds for the variants of monomial space that count repetitions or coefficients.

Since $s$ and $n$ are integers, the conclusion $s > (n - 2)/12$ is the same as $n \le 12s + 1$, that is, $s \ge (n - 1)/12$.

Lean: `main_semantic`, `main_semantic_OP` (part 1); `main_PCR_term`, `main_PCR_term_OP`, and, for monomials distinct as exponent vectors, `main_PCR`, `main_PCR_OP`, `main_PCR_univ`, `main_PCR_OP_univ` (part 2). See Section 6.

Corollary L+ (a better constant). In both parts of Theorem L the bound can be replaced by
$$s > \frac{n - 2}{8},$$
that is, $n \le 8s + 1$. (Section 4.7. Like Theorem L, this corollary has a machine-checked proof, in the semantic form and for PCR term space; see Section 6.)

Lean: `main_semantic8`, `main_semantic8_OP`, `main_PCR_term8`, `main_PCR_term8_OP`.

Corollary L++ (the constant $4$). In both parts of Theorem L the bound can be replaced by
$$s > \frac{n - 2}{4},$$
that is, $n \le 4s + 1$, or, since $s$ and $n$ are integers, $s \ge \lceil (n - 1)/4 \rceil$. (Section 4.8. The proof is that of Corollary L+ (with the count of the rank of Lemma 4.9) with one change in the repair step of the compression lemma: the element placed at the bottom of the repaired order is a source of a directed graph, instead of an element touched by no pair. This corollary also has a machine-checked proof, in the semantic form and for PCR term space; see Section 6.)

Lean: `main_semantic4`, `main_semantic4_OP` (part 1); `main_PCR_term4`, `main_PCR_term4_OP` (part 2, term space).

Proposition U (upper bound). For every $n \ge 2$ and every field $\mathbb{F}$, the formula $\mathrm{OP}_n$ has a configurational PCR refutation over $\mathbb{F}$ of term space at most $n + 10$. The same refutation is a refutation of $\mathrm{LOP}_n$. All coefficients occurring in it are $1$ and $-1$. (Section 5.)

Not formalized; checked on paper and by the computations of Remark 5.3.

Together: for $F \in \{\mathrm{LOP}_n, \mathrm{OP}_n\}$ and every field, the least term space of a PCR refutation of $F$ lies between $(n - 2)/4$ and $n + 10$. The two bounds agree up to a constant factor; the term space is of order $n$, that is, of order $\sqrt{N}$ in the number $N = n(n - 1)$ of variables.

## 1. Introduction and known bounds

Space in polynomial calculus. The space of a refutation in polynomial calculus resolution (PCR) is, in the form used here, the maximum number of distinct terms (monomials without coefficients) that are kept in memory at one time; it is defined for refutations written as sequences of configurations [GKT25, Definition 2.2], and the statements below are about such configurational refutations. Galesi, Kołodziejczyk and Thapen showed that, for a $k$-CNF formula, PCR space $s$ over any field implies resolution width at most $s^2 - s + k$ [GKT25, Theorem 6.4]; for $k$-CNF formulas with $k$ small compared with the width, PCR space is therefore at least roughly the square root of resolution width.

The linear ordering principle. The formula $\mathrm{LOP}_n$ is the unsatisfiable CNF asserting that there is a linear order on $n$ elements without a maximal element (Section 2.1). In [GKT25, Section 7.1] it is one of the examples named of formulas for which, in the words of that paper, "it has seemed reasonable to expect PCR space lower bounds but, by [17], the general framework for proving such bounds developed in [9] either provably does not work or seems not to" (there [17] is [FLMNV25] and [9] is [BG15]). The bound obtained there is:

"Corollary 7.2. Over any field, refuting $\mathrm{LOP}_n$ requires PCR space $\Omega(\sqrt{n})$." [GKT25, p. 20]

It is derived from the corresponding bound for the graph ordering principle $\mathrm{GOP}(G)$ over suitable graphs of constant degree [GKT25, Theorem 7.1], which in turn follows from the degree lower bound of [GL10] and [GKT25, Theorem 6.4]. Applied directly to $\mathrm{LOP}_n$, Theorem 6.4 gives no information, since for this formula $k = n - 1$.

Statements of the question in the literature. The following passages are quoted from the sources.

- [GKT25, Section 1.1]: "there are CNF formulas for which PCR space lower bounds appear likely to hold, but this framework seems not to work. These include the linear ordering principle and functional pigeonhole principle formulas, as well as versions of them with constant initial width."
- [FLMNV25, Section 1.1]: "there are several formula families with high resolution space complexity for which the polynomial calculus space complexity has remained unknown, e. g., Tseitin formulas (...), ordering principle formulas (saying that a finite ordered set has a minimal element), and functional pigeonhole principle (FPHP) formulas." (The mark (...) stands for an omitted parenthesis.)
- [FLMNV25, Section 9]: "For formulas such as Tseitin formulas, functional PHP formulas, and ordering principle formulas, it seems reasonable to believe that PCR space lower bounds without the square root should hold." And, in the same section: "it is natural to wonder, for instance, whether semiwide CNF formulas as defined in [1] have high space complexity not only in resolution but also in PCR" (there [1] is [ABRW02]).
- [LMNV25, Section 4]: "Determining the space complexity in polynomial calculus also remains open for so-called ordering principle formulas as studied in, e.g., [19, 21], where the only space lower bounds that can be obtained are worse by a square root than what is known for resolution."
- [Bon17, Section 5.4]: "Question 5.2. Is it true that if $F$ is $r$-semiwide then for every polynomial calculus refutation $\pi$ of $F$ $\mathrm{MSp}(\pi) = \Omega(r)$? Then as particular cases of this question we have the previous question about monomial space lower bounds for the functional pigeonhole principle and an analogous question for Graph Tautologies, see [ABRW02, Definition 3.12]." (In the source the formula is displayed, with the number (5.36).)
- [BG12, Section 6], among the classes of formulas proposed as next targets for the framework: "Linear ordering principle on Graphs GOPn (...) or GTn. We think that our characterization could work also for this case provided we have the right definition of graph underlying the principle."

Which versions these passages concern. Question 5.2 of [Bon17] fixes the version: the graph tautologies $\mathrm{GT}_n$ of [ABRW02], which have wide clauses and no linearity clauses. The passages of [FLMNV25] do not fix an encoding. The passage of [LMNV25] refers to work on degree lower bounds (its references [19, 21] are [GL10] and [MN24]); the formulas of [GL10] are graph ordering principle formulas over graphs of constant degree [GKT25, proof of Theorem 7.1], so this passage is naturally read as concerning the constant-width versions. [GKT25] and [BG12] name both kinds of versions.

Resolution. For resolution the corresponding bound is known: the graph tautologies $\mathrm{GT}_n$ are $n/2$-semiwide [ABRW02, Definition 3.12 and the paragraph following it] and hence require clause space more than $n/2$ [ABRW02, Theorem 3.13].

Results. We prove a lower bound of $(n - 2)/12$, with a sharper count $(n - 2)/8$, and with a modified repair step $(n - 2)/4$, on the term space of PCR refutations, over any field, of the linear ordering principle formulas $\mathrm{LOP}_n$ with wide clauses (the formulas of [GKT25, Corollary 7.2], with the same measure and the same quantification over fields) and of their subformulas $\mathrm{OP}_n$, which are the graph tautologies $\mathrm{GT}_n$ of [ABRW02] up to a renaming of variables (Section 7, item 8). The bound holds more generally for term space in configurational proof systems. We also show that $n + 10$ distinct terms suffice (Proposition U), so that for these formulas the term space is of order $n$. The lower bound known to us for these formulas is $\Omega(\sqrt{n})$; within the range of the literature that we have searched (Section 7, item 9), we have not found a linear bound stated. In particular the result gives the case of graph tautologies in [Bon17, Question 5.2]; it does not address that question in general, nor its other named case, the functional pigeonhole principle.

What the results do not say. The bound is linear in the number $n$ of elements, which is the square root of the number $N = n(n - 1)$ of variables; we do not claim a bound linear in the number of variables, and Proposition U shows that there is none for these formulas. The results concern the wide-clause encodings only. The constant-width versions, namely the graph ordering principle $\mathrm{GOP}(G)$ over graphs of bounded degree and the 3-CNF version of $\mathrm{LOP}_n$ with extension variables, are not covered; for $\mathrm{GOP}(G)$ the bound known to us remains the $\Omega(\sqrt{n})$ of [GKT25, Theorem 7.1]. These are the versions for which bounds in terms of resolution width or degree are meaningful, and for them the question quoted above remains open. Functional pigeonhole formulas are not covered either. Finally, the results say nothing about the general question, raised in [GKT25, Sections 1.1 and 8], whether PCR space is at least linear in resolution width for $k$-CNF formulas, and they do not bear on the quadratic loss in [GKT25, Theorem 6.4], which is a statement about $k$-CNF formulas with small $k$ (Section 7).

Method. A nonempty set of total assignments (a house) is carried along the refutation, and a compression lemma replaces it, after each download of a relevant axiom, by a house whose description has size bounded in terms of the current space. Here the assignments are the linear orders of $[n]$, the constraints in the house are binary clauses on pairs of elements, and the matroid that controls the freedom of the house is the graphic matroid of the complete graph $K_n$. The same skeleton is used, with the cographic matroid of the underlying graph, in a companion note on Tseitin formulas [Tse26]. Two points differ from the Tseitin case (Section 7, item 7): the base set of linear orders is not an affine space and its projections do not have uniform fibres, and the cost is charged to the number of elements touched by a set of pairs instead of to the number of pairs. As a consequence the house keeps no record of the wide clauses downloaded so far.

Relation to earlier methods. The argument follows the approach of the locality lemma of [ABRW02] as developed in the framework of Bonacina and Galesi [BG15] (see also [FLMNV25, Appendix A]): a set of at most $2s$ binary clauses is maintained, and is rebuilt from the current configuration by a deficiency argument that assigns two representatives to each term. The difference is in the witnesses. In that framework they are products of flippable sets of partial assignments on disjoint blocks of variables; here they are sets of pairs that are independent in the graphic matroid of $K_n$, over the set of linear orders, which is not a product, and Hall's theorem is replaced by Rado's theorem in a contraction. For the pigeonhole principle the same skeleton, with the partition matroid of the holes, coincides step by step with the known proof [Bon17, Theorem 5.1]. We have not been able to fit the families used here into the framework of [BG15] as it is stated. Whether that framework, in its published form, can give a non-constant bound for these formulas is not known to us; [FLMNV25, Section 9], having shown that it cannot for functional pigeonhole formulas, writes: "Although we have not been able to prove this, we believe that similar impossibility results should hold also for ordering principle formulas". Theorem L is not a consequence of [GKT25, Theorem 6.4], which gives no non-constant bound for $\mathrm{LOP}_n$ directly (the wide clauses have width $n - 1$) and gives the bound of Corollary 7.2 through $\mathrm{GOP}(G)$. We have not examined the relation of the argument to the extensibility argument of [GOR24], which gives a space lower bound for the ordering principle in resolution over linear equations, a system whose space measure is not directly comparable with PCR term space.

## 2. Definitions

### 2.1 The formulas

Definition 2.1 ($\mathrm{LOP}_n$, [GKT25, Section 7.1.1]). Let $n \ge 2$. The variables are $x_{ij}$ for $i, j \in [n]$, $i \ne j$ (there are $n(n - 1)$ of them). $\mathrm{LOP}_n$ is the conjunction of the following clauses.

1. Linearity: $x_{ij} \lor x_{ji}$, for $i \ne j$.
2. Antisymmetry: $\bar{x}_{ij} \lor \bar{x}_{ji}$, for $i \ne j$.
3. Transitivity: $\bar{x}_{ij} \lor \bar{x}_{jk} \lor x_{ik}$, for pairwise distinct $i, j, k$.
4. Wide clauses: $W_i = \bigvee_{j \in [n], j \ne i} x_{ij}$, for $i \in [n]$.

In [GKT25] the variable $x_{ij}$ is read as "$i$ is below $j$", so that $W_i$ says that $i$ is not maximal. $\mathrm{OP}_n$ denotes the conjunction of the clauses of groups 2, 3 and 4 only. Every refutation of $\mathrm{OP}_n$ is a refutation of $\mathrm{LOP}_n$ (it uses a subset of the clauses), so a lower bound on the space of refutations of $\mathrm{LOP}_n$ holds for $\mathrm{OP}_n$ as well; below we work with $\mathrm{LOP}_n$.

For $n = 1$ there are no variables; we assume $n \ge 2$ throughout.

Orientation. In the proof we identify $x_{ij}$ with the statement "$j$ precedes $i$" (Section 2.3). The clauses of groups 1, 2 and 3 are, under this identification, again the linearity, antisymmetry and transitivity of the order, and $W_i$ becomes "$i$ is not the minimum". This is a change of reading of the same formula, not a change of the formula. (Equivalently one may keep the reading of [GKT25] and exchange minimum and maximum, bottom and top, in everything that follows; or rename the variables by $x_{ij} \mapsto x_{ji}$, which maps the groups 1, 2, 3 to themselves and $W_i$ to $\bigvee_{j \ne i} x_{ji}$.)

### 2.2 Proof systems and space

We use the definitions of [GKT25, Sections 2 and 2.1], which we quote.

PCR. Proof lines are polynomials in $\mathbb{F}[x_1, \dots, x_n, \bar{x}_1, \dots, \bar{x}_n]$, "with a formal algebraic variable for every boolean literal", and $\bar{x}$ is treated semantically as the negation of $x$. "A monomial $m$ over $\mathbb{F}$ is a product of literals together with a coefficient from $\mathbb{F}$. The term represented by $m$ is the conjunction of the literals appearing in $m$." The rules are the boolean axioms $x^2 - x$, the complementarity axioms $x + \bar{x} - 1$, linear combination (from $p$ and $q$ infer $ap + bq$, $a, b \in \mathbb{F}$) and multiplication (from $p$ infer $xp$ for a literal $x$). A clause $\bigvee_i y_i$ in literals $y_i$ is translated into the polynomial equation $\prod_i \bar{y}_i = 0$.

Configurational PCR. "In PCR, a configuration is a set of polynomials and a configurational PCR refutation of a CNF $F$ is a sequence $M_0, \dots, M_t$ where $M_0$ is empty, $M_t$ contains the polynomial $1$, and for each $i < t$, configuration $M_{i+1}$ is obtained from $M_i$ by the rules (1)-(3) above, adapted to PCR." The rules (1)-(3) are axiom download, deletion, and inference; in rule (1) "the axioms we can download are polynomials translating the clauses of $F$ and instances of the boolean and complementarity axioms, and in rule (3) we can infer new polynomials by linear combination or multiplication."

"Definition 2.2. The term space of a PCR configuration $M_i$ is the number of distinct terms represented by the monomials in $M_i$. The term space, or simply space, of a PCR refutation is the maximum term space of any configuration $M_i$ in the refutation."

The authors "choose to ignore coefficients and count without repetitions", and note that this measure "is always less than or equal to the other measures, so our lower bounds will carry across."

Configurational proof systems. A configurational proof system is "specified by a class $\Gamma$ of formulas and a set of rules. Each rule is sound (over 0/1 assignments) and takes as premises either a single formula from $\Gamma$, or a formula from $\Gamma$ together with a clause; its conclusion is a formula from $\Gamma$." "A refutation of a CNF $F$ in the system is a sequence $M_0, \dots, M_t$ of formulas from $\Gamma$, called configurations. $M_0$ is the constant $\top$, $M_t$ is the constant $\bot$, and each $M_{i+1}$ is obtained from applying a rule to the previous configuration $M_i$, possibly together with some initial clause $C$ of $F$." "Suppose that each configuration is labelled with a set of terms and is semantically equivalent, over 0/1 assignments, to a boolean function of those terms. Then we can define the term space of a configuration to be the number of terms labelling it, and the term space of a refutation to be the maximum term space of its configurations." Configurational PCR is an example of such a system, and this measure "is a lower bound for both clause space for resolution and monomial space for PCR".

We write $\mathrm{Sol}(M)$ for the set of 0/1 assignments satisfying a configuration $M$ (for PCR: the assignments, with $\bar{x} = 1 - x$, at which every polynomial of $M$ vanishes), and $\mathrm{Sol}(C)$ for the set of assignments satisfying a clause $C$. Soundness of a rule with premise $M_t$ and conclusion $M_{t+1}$ means $\mathrm{Sol}(M_t) \subseteq \mathrm{Sol}(M_{t+1})$; soundness of a rule with premises $M_t$ and $C$ means $\mathrm{Sol}(M_t) \cap \mathrm{Sol}(C) \subseteq \mathrm{Sol}(M_{t+1})$.

### 2.3 Linear orders, pair literals, and sequences of sets of orders

Let $\mathrm{Ord}$ be the set of strict linear orders $\prec$ on $[n]$; $|\mathrm{Ord}| = n!$. For $\prec \in \mathrm{Ord}$ let $\min(\prec)$ be its least element. To $\prec$ we associate the assignment $\alpha^{\prec}$ with
$$\alpha^{\prec}(x_{ij}) = 1 \iff j \prec i .$$
The assignments $\alpha^{\prec}$, $\prec \in \mathrm{Ord}$, are exactly the assignments that satisfy all clauses of groups 1, 2 and 3. Moreover
$$\alpha^{\prec} \text{ satisfies } W_i \iff \text{some } j \ne i \text{ has } j \prec i \iff \min(\prec) \ne i. \tag{2.1}$$

A pair is a two-element subset of $[n]$; $E_n$ is the set of pairs. For a pair $\{a, b\}$ there are two oriented pair literals, $[a \prec b]$ and $[b \prec a]$; on $\mathrm{Ord}$ each is the negation of the other. On the assignments $\alpha^{\prec}$ the four literals on the variables $x_{ab}, x_{ba}$ reduce to these two:
$$x_{ab} = \bar{x}_{ba} = [b \prec a], \qquad \bar{x}_{ab} = x_{ba} = [a \prec b]. \tag{2.2}$$

An Ord-term is a conjunction $m = \prod_{e \in \mathrm{vars}(m)} \ell_{m, e}$, where $\mathrm{vars}(m) \subseteq E_n$ is a set of pairs and $\ell_{m, e}$ is one of the two oriented pair literals on $e$; the empty conjunction is the constant $1$. An Ord-term may be identically $0$ on $\mathrm{Ord}$ (for example $[a \prec b][b \prec c][c \prec a]$); nothing below assumes that it is satisfiable. A dictionary is a finite set of Ord-terms. Two orders are in the same cell of a dictionary $\mathcal{M}$ if every term of $\mathcal{M}$ takes the same value on both.

Definition 2.3 (Ord-sequence). An Ord-sequence of space $s$ is a sequence $S_0, S_1, \dots, S_T$ of subsets of $\mathrm{Ord}$ such that

1. $S_0 = \mathrm{Ord}$ and $S_T = \emptyset$;
2. every $S_t$ is a union of cells of some dictionary $\mathcal{M}_t$ with $|\mathcal{M}_t| \le s$;
3. for every $t < T$, either $S_{t+1} \supseteq S_t$, or there is $j \in [n]$ with $S_{t+1} \supseteq S_t \cap \{\prec \in \mathrm{Ord} : \min(\prec) \ne j\}$.

## 3. Statements in semantic form

Theorem L follows from the next two statements, proved in Section 4.

Lemma 4.1 (reduction). If $\mathrm{LOP}_n$ has a refutation of term space $s$ in a configurational proof system, or a configurational PCR refutation over some field in which every configuration has at most $s$ distinct terms, then there is an Ord-sequence of space $s$.

Theorem 4.8 (semantic form). If there is an Ord-sequence of space $s$ on $[n]$, $n \ge 2$, then $n \le 12s + 1$.

Corollary L+ follows in the same way from Lemma 4.1 and Corollary 4.10 (if there is an Ord-sequence of space $s$, then $n \le 8s + 1$), proved in Section 4.7. Corollary L++ follows from Lemma 4.1 and Corollary 4.13 (if there is an Ord-sequence of space $s$, then $n \le 4s + 1$), proved in Section 4.8.

Remark 3.1 (small $n$). Theorem 4.8 gives $s \ge 2$ from $n = 14$ on, Corollary 4.10 from $n = 10$ on, and Corollary 4.13 from $n = 6$ on. For small $n$ the least space of an Ord-sequence has been determined by exhaustive search: it is $1$ for $n = 2, 3$ and $2$ for $n = 4, 5$. These are values for Ord-sequences; by Lemma 4.1 they are lower bounds on the space of refutations. They are consistent with the theorem and its corollaries and lie in the range where these give only $s \ge 1$.

Remark 3.2 (Ord-sequences of space about $n/2$; a limit of the semantic form). For every $n \ge 2$ there is an Ord-sequence of space $\lceil (n - 1)/2 \rceil$. For $i \in [n]$ let $m_i = \prod_{k \ne i} [i \prec k]$; this Ord-term has the value $1$ exactly on the orders with minimum $i$. Put $s = \lceil (n - 1)/2 \rceil$, so that $n \le 2s + 1$, and $S_t = \{\prec \in \mathrm{Ord} : \min(\prec) \notin \{1, \dots, t\}\}$ for $t = 0, \dots, n$. Then $S_0 = \mathrm{Ord}$, $S_n = \emptyset$ and $S_t = S_{t-1} \cap \{\prec : \min(\prec) \ne t\}$ for $1 \le t \le n$. For $t \le s$ the set $S_t$ is a union of cells of the dictionary $\{m_1, \dots, m_t\}$; for $t \ge s + 1$ it is the set of orders with minimum in $\{t + 1, \dots, n\}$, a union of cells of the dictionary $\{m_{t+1}, \dots, m_n\}$, which has $n - t \le n - s - 1 \le s$ terms. Together with Corollary 4.13, the least space of an Ord-sequence on $[n]$ lies between $\lceil (n - 1)/4 \rceil$ and $\lceil (n - 1)/2 \rceil$; for $n = 2, \dots, 5$ the values of Remark 3.1 equal the upper end. An Ord-sequence is a relaxation of a refutation: its steps are required to be sound only on the assignments $\alpha^{\prec}$, and not over all 0/1 assignments as in [GKT25, Section 2.1] (in the sequence above, for $n \ge 3$, even if each $m_i$ is represented over 0/1 assignments by the monomial $\tilde{m}_i = \prod_{k \ne i} \bar{x}_{ik}$, the negation of $W_i$, the step from $S_s$ to $S_{s+1}$, at which the dictionary changes, is not sound over all 0/1 assignments: the assignment setting every variable to $1$, which is not antisymmetric, satisfies every $W_i$ while making every $\tilde{m}_i$ zero; and if instead $[i \prec k]$ is represented by $x_{ki}$, the same assignment satisfies $W_1$ and all literals of $m_1$ at once, so that already the step from $S_0$ to $S_1$ is not sound over all 0/1 assignments). The sequence above is therefore not a PCR refutation or a refutation in a configurational proof system, and the remark gives no upper bound on the term space of refutations of $\mathrm{LOP}_n$; the upper bound of this note is Proposition U. What the remark shows is a limit of the method: a lower bound obtained through Lemma 4.1 alone cannot exceed $\lceil (n - 1)/2 \rceil$.

## 4. Proof

### 4.1 Reduction to sequences of sets of orders

Proof of Lemma 4.1. Let $M_0, \dots, M_T$ be the refutation. Put
$$S_t = \{\prec \in \mathrm{Ord} : \alpha^{\prec} \in \mathrm{Sol}(M_t)\}.$$

Ends. In a configurational system $M_0 \equiv \top$ and $M_T \equiv \bot$, so $S_0 = \mathrm{Ord}$ and $S_T = \emptyset$. In configurational PCR $M_0 = \emptyset$ and $1 \in M_T$ with $1 \ne 0$ in $\mathbb{F}$, with the same conclusion.

Cells. Let $\mathcal{T}_t$ be the set of terms labelling $M_t$, $|\mathcal{T}_t| \le s$ (for PCR: the terms represented by the monomials occurring in $M_t$; the value of each polynomial of $M_t$ at a 0/1 assignment is determined by the values of these terms, so $\mathrm{Sol}(M_t)$ is determined by them; the exponents play no role on 0/1 assignments). By (2.2), on the assignments $\alpha^{\prec}$ every literal is an oriented pair literal. A term that contains both oriented literals of some pair is identically $0$ on $\mathrm{Ord}$; removing all such terms from $\mathcal{T}_t$ does not change the partition of $\mathrm{Ord}$ into classes of orders on which all terms take the same values. Every remaining term restricts on $\mathrm{Ord}$ to an Ord-term (repeated literals are merged). Let $\mathcal{M}_t$ be the resulting dictionary; $|\mathcal{M}_t| \le |\mathcal{T}_t| \le s$. Since $M_t$ is equivalent over 0/1 assignments to a boolean function of the terms in $\mathcal{T}_t$, the set $S_t$ is a union of cells of $\mathcal{M}_t$. (One may in addition remove from $\mathcal{M}_t$ every term that is identically $0$ on $\mathrm{Ord}$, such as cyclic terms; this is harmless and not needed.)

Steps. Consider the step from $M_t$ to $M_{t+1}$.

- A rule with the single premise $M_t$ (for PCR: linear combination, multiplication, deletion; also the download of a boolean or complementarity axiom, which vanishes at every 0/1 assignment with $\bar{x} = 1 - x$): $\mathrm{Sol}(M_t) \subseteq \mathrm{Sol}(M_{t+1})$, hence $S_t \subseteq S_{t+1}$.
- A rule using a clause $C$ of group 1, 2 or 3: every $\alpha^{\prec}$ satisfies $C$, so $S_{t+1} \supseteq S_t \cap \{\prec : \alpha^{\prec} \in \mathrm{Sol}(C)\} = S_t$.
- A rule using a wide clause $W_j$: by soundness and (2.1), $S_{t+1} \supseteq S_t \cap \{\prec \in \mathrm{Ord} : \min(\prec) \ne j\}$. This includes rules of a configurational system that do not keep $W_j$ itself in memory but pass directly to a consequence.

Thus $S_0, \dots, S_T$ is an Ord-sequence of space $s$. $\square$

The reduction is used in one direction only. The sets $S_t$ record only the behaviour of the configurations on the assignments $\alpha^{\prec}$; nothing is claimed about assignments outside this set.

### 4.2 The graphic matroid of $K_n$

Let $M = M(K_n)$ be the graphic matroid of the complete graph on $[n]$: its ground set is $E_n$, and a set of pairs is independent if and only if it is a forest (contains no cycle of $K_n$). For $B \subseteq E_n$ let $V(B) = \bigcup_{e \in B} e$ be the set of elements touched by $B$, and let $c(B)$ be the number of connected components of the graph $(V(B), B)$. The rank function is
$$r(B) = |V(B)| - c(B).$$
For $X \subseteq E_n$ the contraction $M / X$ has ground set $E_n \setminus X$ and rank function $r_{M/X}(B) = r(X \cup B) - r(X)$; a set $T \subseteq E_n \setminus X$ is independent in $M / X$ if and only if $r(X \cup T) - r(X) = |T|$. We use the submodularity of $r$, and the fact that a subset of a set independent in $M / X$ is independent in $M / X$.

Lemma 4.2 (elements versus rank). For every $B \subseteq E_n$, $|V(B)| \le 2\, r(B)$.

Proof. The graph $(V(B), B)$ has no isolated vertex, so each of its components has at least two vertices and $c(B) \le |V(B)|/2$. Hence $r(B) = |V(B)| - c(B) \ge |V(B)|/2$. $\square$

An orientation of a set $\Phi \subseteq E_n$ is a choice, for each pair of $\Phi$, of one of its two oriented pair literals; $\prec \in \mathrm{Ord}$ realizes the orientation if all chosen literals are true in $\prec$.

Lemma 4.3 (Lemma O1: free sets are forests). For $\Phi \subseteq E_n$, every one of the $2^{|\Phi|}$ orientations of $\Phi$ is realized by some $\prec \in \mathrm{Ord}$ if and only if $\Phi$ is a forest.

Proof. If $\Phi$ contains a cycle, an orientation of $\Phi$ that directs this cycle cyclically is not realized, by transitivity and irreflexivity. Conversely let $\Phi$ be a forest and fix an orientation; it defines a directed graph on $[n]$ with at most one arc per pair. If this graph had a directed cycle, a directed cycle with the least number of vertices would be vertex-simple of length at least $3$, and its underlying pairs would form a cycle of $K_n$ inside $\Phi$, a contradiction. So the directed graph is acyclic, and a topological ordering of it is a linear order realizing the orientation. $\square$

Lemma 4.4 (Lemma O2: freedom over a contraction, with a prescribed minimum). Let $Y, T \subseteq E_n$ with $Y \cap T = \emptyset$ and $r(Y \cup T) - r(Y) = |T|$. Let $\prec' \in \mathrm{Ord}$, let $\tau$ be an orientation of $T$, and let $v \in [n] \setminus (V(Y) \cup V(T))$. Then there is $\prec \in \mathrm{Ord}$ that agrees with $\prec'$ on every pair of $Y$, realizes $\tau$ on $T$, and has $\min(\prec) = v$.

Proof. Direct each pair of $Y$ according to $\prec'$ and each pair of $T$ according to $\tau$. Since $Y \cap T = \emptyset$, this gives a directed graph $\vec{G}$ on $[n]$ with at most one arc per pair. Suppose $\vec{G}$ has a directed cycle, and let $C$ be a directed cycle with the least number of vertices. Then $C$ is vertex-simple of length at least $3$, so the set $E(C)$ of its underlying pairs is a cycle of $K_n$, that is, a circuit of $M$. If $E(C) \subseteq Y$, all arcs of $C$ follow $\prec'$, which is impossible since $\prec'$ is a strict linear order. So there is $t \in E(C) \cap T$. The two ends of $t$ are joined by the path $E(C) \setminus \{t\} \subseteq (Y \cup T) \setminus \{t\}$, hence
$$r(Y \cup T) = r((Y \cup T) \setminus \{t\}) \le r(Y) + |T| - 1,$$
contradicting the hypothesis. So $\vec{G}$ is acyclic. The vertex $v$ is isolated in $\vec{G}$, since it is touched neither by $Y$ nor by $T$. Put $v$ at the bottom and let the remaining elements follow in a topological ordering of $\vec{G} - v$. The resulting linear order $\prec$ has the required properties. $\square$

Placing $v$ at the bottom changes only pairs that contain $v$, and none of these lies in $Y \cup T$.

### 4.3 Houses

A killing 2-clause is a clause $c = (\lnot \ell_1 \lor \lnot \ell_2)$, where $\ell_1, \ell_2$ are oriented pair literals on two distinct pairs; $\mathrm{supp}(c)$ is the set of these two pairs. The literals $\ell_1, \ell_2$ are the literals killed by $c$: the clause says that they are not both true.

A finite set $\varphi$ of killing 2-clauses is admissible if

- the $2|\varphi|$ pairs occurring in the supports of its clauses are pairwise distinct, that is, $|\Phi| = 2|\varphi|$ for $\Phi = \bigcup_{c \in \varphi} \mathrm{supp}(c)$, and
- $\Phi$ is a forest, that is, $r(\Phi) = |\Phi|$.

For $D \subseteq [n]$ and an admissible $\varphi$, the house is
$$H(D, \varphi) = \{\prec \in \mathrm{Ord} : \min(\prec) \notin D \text{ and } \prec \text{ satisfies every clause of } \varphi\}.$$
By (2.1), $\min(\prec) \notin D$ says that $\alpha^{\prec}$ satisfies $W_d$ for every $d \in D$. Only $D = \emptyset$ and $D = \{j\}$ occur below, and $H(\emptyset, \varphi) \cap \{\prec : \min(\prec) \ne j\} = H(\{j\}, \varphi)$.

Lemma 4.5 (houses are nonempty). If $\varphi$ is admissible, then $H(\emptyset, \varphi) \ne \emptyset$.

Proof. For each $c = (\lnot \ell_1 \lor \lnot \ell_2) \in \varphi$ orient the pair of $\ell_1$ so that $\ell_1$ is false, and orient the other pair of $\mathrm{supp}(c)$ arbitrarily. Since the pairs of distinct clauses are distinct, this is an orientation of $\Phi$; since $\Phi$ is a forest, it is realized by some $\prec$ (Lemma 4.3), and $\prec$ satisfies every clause of $\varphi$. $\square$

### 4.4 The compression lemma

We use Rado's theorem on independent transversals [Rad42] in the following form. Let $N$ be a matroid with rank function $\rho$ and let $(A_i)_{i \in I}$ be a finite family of subsets of its ground set. If $\rho(\bigcup_{i \in I'} A_i) \ge |I'|$ for every $I' \subseteq I$, then there is an injective map $\varrho$ on $I$ with $\varrho(i) \in A_i$ for all $i$ such that $\varrho(I)$ is independent in $N$.

Lemma 4.6 (Lemma LB: compression). Let $n \ge 2$ and $s \ge 0$. Let $\mathcal{M}_0$ be a dictionary with $s_0 = |\mathcal{M}_0| \le s$, let $S \subseteq \mathrm{Ord}$ be a union of cells of $\mathcal{M}_0$, let $j \in [n]$, and let $\varphi$ be an admissible set of killing 2-clauses with support $\Phi$. Assume
$$H(\{j\}, \varphi) \subseteq S \qquad \text{and} \qquad n \ge 8s + 2|\varphi| + 2.$$
Then there is an admissible set $\varphi'$ of killing 2-clauses with $|\varphi'| \le 2s$ and $H(\emptyset, \varphi') \subseteq S$.

Proof.

Step 1 (a deficiency-maximizing family). Consider the following indexed family of items, each with a support in $E_n$: for every term $m \in \mathcal{M}_0$ two items $m^{(1)}, m^{(2)}$, both with support $\mathrm{vars}(m)$; for every clause $c \in \varphi$ one item with support $\mathrm{supp}(c)$. Let $I_{\mathrm{all}}$ be the set of all items, $|I_{\mathrm{all}}| = 2s_0 + |\varphi|$. For $I \subseteq I_{\mathrm{all}}$ put
$$U(I) = \bigcup_{i \in I} \mathrm{supp}(i), \qquad f(I) = |I| - r(U(I)),$$
and choose $J \subseteq I_{\mathrm{all}}$ maximizing $f$. Since $f(\emptyset) = 0$, we have $f(J) \ge 0$.

If exactly one of the two copies of a term $m$ were in $J$, adding the other would leave $U(J)$ unchanged and increase $|J|$ by one, contradicting maximality. So for each term either both copies are in $J$ (the term is narrow; let $a$ be the number of narrow terms) or neither is (the term is wide; there are $s_0 - a$ wide terms). Let $\varphi_K \subseteq \varphi$ be the set of clauses whose item is in $J$ (the kept clauses), $b = |\varphi_K|$, $\Phi_K = \bigcup_{c \in \varphi_K} \mathrm{supp}(c)$, and $\varphi_D = \varphi \setminus \varphi_K$ (the dropped clauses). Put $X = U(J)$. Then:

- $\mathrm{vars}(m) \subseteq X$ for every narrow term $m$, and $\Phi_K \subseteq X$;
- $f(J) = 2a + b - r(X) \ge 0$, that is, $r(X) \le 2a + b$;
- $\Phi_K \subseteq \Phi$ is a forest consisting of $2b$ distinct pairs, so $2b = r(\Phi_K) \le r(X) \le 2a + b$; hence
$$b \le 2a \qquad \text{and} \qquad r(X) \le 4a.$$

(A term with $|\mathrm{vars}(m)| \le 1$, in particular the constant $1$, is always narrow: adding its two copies to a family not containing them increases the size by $2$ and the rank by at most $1$.)

Step 2 (Rado's theorem in $M / X$). Let $I_{\mathrm{rem}} = I_{\mathrm{all}} \setminus J$. For every $I \subseteq I_{\mathrm{rem}}$, maximality gives $f(J \cup I) \le f(J)$, that is,
$$r_{M/X}\Bigl(\bigcup_{i \in I} (\mathrm{supp}(i) \setminus X)\Bigr) = r(X \cup U(I)) - r(X) \ge |I|.$$
By Rado's theorem applied to the matroid $M / X$ and the family $(\mathrm{supp}(i) \setminus X)_{i \in I_{\mathrm{rem}}}$, there is an injective map $\varrho : I_{\mathrm{rem}} \to E_n \setminus X$ with $\varrho(i) \in \mathrm{supp}(i) \setminus X$ such that $\varrho(I_{\mathrm{rem}})$ is independent in $M / X$. Put

- $P = \{\varrho(m^{(1)}), \varrho(m^{(2)}) : m \text{ wide}\}$, so $|P| = 2(s_0 - a)$; for a wide term $m$ write $e_{m,1} = \varrho(m^{(1)})$ and $e_{m,2} = \varrho(m^{(2)})$, two distinct pairs of $\mathrm{vars}(m) \setminus X$;
- $T = \{t_c : c \in \varphi_D\}$ with $t_c = \varrho(c) \in \mathrm{supp}(c) \setminus X$, so $|T| = |\varphi_D|$.

By injectivity $P \cap T = \emptyset$; also $(P \cup T) \cap X = \emptyset$ and $r(X \cup P \cup T) - r(X) = |P| + |T|$. Put $Y = X \cup P$. Since subsets of a set independent in $M / X$ are independent in $M / X$,
$$r(Y) = r(X) + |P| \qquad \text{and} \qquad r(Y \cup T) - r(Y) = |T|,$$
and $Y \cap T = \emptyset$.

Step 3 (the new clauses). For each wide term $m$ let
$$\kappa_m = (\lnot \ell_{m, e_{m,1}} \lor \lnot \ell_{m, e_{m,2}}),$$
the killing 2-clause on the two literals of $m$ on the pairs $e_{m,1}, e_{m,2}$, and put
$$\varphi' = \varphi_K \cup \{\kappa_m : m \text{ wide}\}, \qquad \Phi' = \Phi_K \cup P.$$
We check that $\varphi'$ is admissible and small.

- Distinct pairs. $\Phi_K \subseteq X$ consists of $2b$ distinct pairs, $P \subseteq E_n \setminus X$ consists of $2(s_0 - a)$ distinct pairs, and the two sets are disjoint. So the $2|\varphi'|$ pairs of $\varphi'$ are pairwise distinct.
- Forest. Apply submodularity of $r$ to $X$ and $\Phi_K \cup P$. Since $X \cap (\Phi_K \cup P) = \Phi_K$ and $X \cup (\Phi_K \cup P) = Y$,
$$r(X) + r(\Phi_K \cup P) \ge r(Y) + r(\Phi_K) = r(X) + |P| + |\Phi_K| ,$$
so $r(\Phi') \ge |P| + |\Phi_K| = |\Phi'|$, that is, $\Phi'$ is a forest.
- Size. $|\varphi'| = b + (s_0 - a) \le s_0 + a \le 2s_0 \le 2s$, using $b \le 2a$ and $a \le s_0$.

Step 4 (a free element). By Step 1 and Step 2, $r(Y) = r(X) + |P| \le 4a + 2(s_0 - a) = 2a + 2s_0 \le 4s$, so $|V(Y)| \le 8s$ by Lemma 4.2. Each pair touches two elements, so $|V(T)| \le 2|T| \le 2|\varphi|$. Therefore
$$|V(Y) \cup V(T) \cup \{j\}| \le 8s + 2|\varphi| + 1 < n,$$
and there is an element
$$v \in [n] \setminus (V(Y) \cup V(T) \cup \{j\}).$$
(The numerical hypothesis of the lemma is used only here, to guarantee that such a $v$ exists.)

Step 5 (repair, and equality of values). Let $\prec' \in H(\emptyset, \varphi')$ be arbitrary; we show $\prec' \in S$.

For each dropped clause $c = (\lnot \ell_{c,1} \lor \lnot \ell_{c,2}) \in \varphi_D$, the pair $t_c$ carries one of the two killed literals of $c$, say $\ell_{c,i}$; let $\tau(t_c)$ be the orientation of $t_c$ in which $\ell_{c,i}$ is false (so that the disjunct $\lnot \ell_{c,i}$ of $c$ is true). This defines an orientation $\tau$ of $T$. By Lemma 4.4, applied to $Y$, $T$, $\prec'$, $\tau$ and $v$, there is $\prec \in \mathrm{Ord}$ that agrees with $\prec'$ on $Y$, realizes $\tau$ on $T$, and has $\min(\prec) = v$.

The order $\prec$ lies in $H(\{j\}, \varphi)$:

- $\min(\prec) = v \ne j$;
- a kept clause $c \in \varphi_K$ has $\mathrm{supp}(c) \subseteq \Phi_K \subseteq X \subseteq Y$ and is satisfied by $\prec'$ (it belongs to $\varphi'$), hence by $\prec$;
- a dropped clause $c \in \varphi_D$ is satisfied by $\prec$ because its disjunct on $t_c$ is true in $\prec$, whatever happens on the other pair of $\mathrm{supp}(c)$.

Hence $\prec \in H(\{j\}, \varphi) \subseteq S$.

Every term of $\mathcal{M}_0$ takes the same value on $\prec$ and on $\prec'$:

- a narrow term $m$ has $\mathrm{vars}(m) \subseteq X \subseteq Y$, and $\prec$, $\prec'$ agree on $Y$;
- for a wide term $m$, the order $\prec'$ satisfies $\kappa_m$, so one of the literals $\ell_{m, e_{m,1}}, \ell_{m, e_{m,2}}$ of $m$ is false in $\prec'$; since $e_{m,1}, e_{m,2} \in P \subseteq Y$, the same literal is false in $\prec$. A conjunction with a false literal is $0$, so $m$ is $0$ on both orders.

So $\prec$ and $\prec'$ lie in the same cell of $\mathcal{M}_0$. Since $S$ is a union of cells and $\prec \in S$, also $\prec' \in S$. This proves $H(\emptyset, \varphi') \subseteq S$. $\square$

Remark 4.7. Steps 1 to 3 use only general matroid facts (maximality of $J$, Rado's theorem in a contraction, submodularity); they do not use any property of terms beyond their supports, and in particular they do not use that a term is satisfiable on $\mathrm{Ord}$. A cyclic term such as $[a \prec b][b \prec c][c \prec a]$ is treated like any other: if it is narrow it has value $0$ on both orders in Step 5, and if it is wide then $\kappa_m$ is a killing 2-clause on two of its pairs (two pairs always form a forest), and the argument is unchanged.

### 4.5 Proof of Theorem 4.8 and of Theorem L

Proof of Theorem 4.8. Let $S_0, \dots, S_T$ be an Ord-sequence of space $s$, and suppose that $n \ge 12s + 2$. We construct, for $t = 0, \dots, T$, an admissible set $\varphi_t$ of killing 2-clauses with
$$|\varphi_t| \le 2s \qquad \text{and} \qquad H(\emptyset, \varphi_t) \subseteq S_t .$$

- $t = 0$: take $\varphi_0 = \emptyset$; $H(\emptyset, \emptyset) = \mathrm{Ord} = S_0$.
- A step with $S_{t+1} \supseteq S_t$: take $\varphi_{t+1} = \varphi_t$.
- A step with $S_{t+1} \supseteq S_t \cap \{\prec : \min(\prec) \ne j\}$: then
$$S_{t+1} \supseteq H(\emptyset, \varphi_t) \cap \{\prec : \min(\prec) \ne j\} = H(\{j\}, \varphi_t).$$
The set $S_{t+1}$ is a union of cells of a dictionary with at most $s$ terms, and $n \ge 12s + 2 \ge 8s + 2|\varphi_t| + 2$. Lemma 4.6, applied to $S = S_{t+1}$, $j$ and $\varphi = \varphi_t$, gives an admissible $\varphi_{t+1}$ with $|\varphi_{t+1}| \le 2s$ and $H(\emptyset, \varphi_{t+1}) \subseteq S_{t+1}$.

At $t = T$ we obtain $H(\emptyset, \varphi_T) \subseteq S_T = \emptyset$, while $H(\emptyset, \varphi_T) \ne \emptyset$ by Lemma 4.5. This contradiction shows $n \le 12s + 1$. $\square$

Proof of Theorem L. Let $F = \mathrm{LOP}_n$. By Lemma 4.1 a refutation of term space $s$ in a configurational proof system, or a configurational PCR refutation over a field with at most $s$ distinct terms in every configuration, yields an Ord-sequence of space $s$; by Theorem 4.8, $n \le 12s + 1$, that is, $s > (n - 2)/12$. A refutation of $\mathrm{OP}_n$ is a refutation of $\mathrm{LOP}_n$, so the same bound holds for $\mathrm{OP}_n$. Term space is at most each of the variants of monomial space that count repetitions or coefficients (Section 2.2). $\square$

### 4.6 Two remarks on the dynamics

Why the house keeps no set $D$. The invariant of the proof of Theorem 4.8 mentions no set of downloaded wide clauses: the set $D = \{j\}$ appears only between a download and the compression that follows it. The reason is that the repair in Step 5 of Lemma 4.6 restores all wide clauses at once: an order whose minimum is an element $v$ satisfies $W_i$ for every $i \ne v$. In $K_n$ the element $v$ forms a pair with every other element, and since $Y \cup T$ touches at most $8s + 2|\varphi| \le 12s$ elements, a $v$ outside $V(Y) \cup V(T) \cup \{j\}$ exists as soon as $n \ge 12s + 2$. In the Tseitin argument of [Tse26] an axiom involves only the constantly many edges at one vertex, the protected set can cover all of them, and a record of the affected vertices has to be kept; the same difficulty would arise for $\mathrm{GOP}(G)$ over a graph of constant degree, where an axiom involves only the neighbours of one element. No analogue of this arises here.

Repeated downloads of the same wide clause. Forgetting $D$ does not mean discarding the effect of earlier downloads. The inclusion $H(\emptyset, \varphi_t) \subseteq S_t$ says that every order satisfying $\varphi_t$ satisfies the current configuration; whatever part of the information "$j$ is not the minimum" is still present in memory is reflected in the terms of the current dictionary and, through the clauses $\kappa_m$, in $\varphi_t$. If $W_j$ is downloaded again, the identity $H(\emptyset, \varphi_t) \cap \{\min \ne j\} = H(\{j\}, \varphi_t)$ and Lemma 4.6 apply as before, with no hypothesis on earlier steps.

### 4.7 A better constant

The constant $12$ of Theorem 4.8 is the sum of $8$ (from $|V(Y)| \le 2\, r(Y) \le 8s$) and $4$ (from $|V(T)| \le 2|\varphi| \le 4s$). Counting the elements touched by $Y \cup T$ at once, and using the bound $r(X) \le 2a + b$ of Step 1 in place of its consequence $r(X) \le 4a$, gives the constant $8$.

Lemma 4.9 (variant of Lemma 4.6). Lemma 4.6 remains true if its hypothesis $n \ge 8s + 2|\varphi| + 2$ is replaced by $n \ge 4s + 2|\varphi| + 2$.

Proof. The construction of Steps 1 to 3 is unchanged. By Step 2, $r(X \cup P \cup T) = r(X) + |P| + |T|$. By Step 1, $r(X) \le 2a + b$; moreover $|P| = 2(s_0 - a)$ and $|T| = |\varphi_D| = |\varphi| - b$. Hence
$$r(Y \cup T) \le (2a + b) + 2(s_0 - a) + (|\varphi| - b) = 2s_0 + |\varphi| .$$
Since $V(Y) \cup V(T) = V(Y \cup T)$, Lemma 4.2 gives $|V(Y) \cup V(T)| \le 2\, r(Y \cup T) \le 4s_0 + 2|\varphi| \le 4s + 2|\varphi|$. Therefore $|V(Y) \cup V(T) \cup \{j\}| \le 4s + 2|\varphi| + 1 < n$, and an element $v \in [n] \setminus (V(Y) \cup V(T) \cup \{j\})$ exists. Step 5 uses only the existence of such a $v$. $\square$

Corollary 4.10. If there is an Ord-sequence of space $s$ on $[n]$, $n \ge 2$, then $n \le 8s + 1$. Consequently the bound $s > (n - 2)/8$ holds in both parts of Theorem L.

Proof. Repeat the proof of Theorem 4.8 under the assumption $n \ge 8s + 2$. Since $|\varphi_t| \le 2s$, we have $n \ge 4s + 2|\varphi_t| + 2$ at every step, so Lemma 4.9 applies in place of Lemma 4.6, and the same contradiction is reached. The consequence for Theorem L follows from Lemma 4.1 as in Section 4.5. $\square$

### 4.8 The constant $4$

The constant $8$ of Corollary 4.10 still contains the factor $2$ of Lemma 4.2: the repair of Lemma 4.4 uses an element touched neither by $Y$ nor by $T$, and a set of pairs of rank $r$ can touch $2r$ elements. This factor disappears if the element placed at the bottom is not required to be untouched. It is enough that, once the pairs of $Y$ are directed by the given order and the pairs of $T$ by the prescribed orientation, no pair of $Y \cup T$ is directed towards it, and elements of this kind can be found in every connected component of the graph $([n], Y \cup T)$, which has $n - r(Y \cup T)$ components.

Lemma 4.11 (Lemma O2′: freedom over a contraction, with the minimum outside a given set). Let $Y, T \subseteq E_n$ with $Y \cap T = \emptyset$ and $r(Y \cup T) - r(Y) = |T|$, and let $D \subseteq [n]$ with
$$|D| + r(Y \cup T) \le n - 1 .$$
Let $\prec' \in \mathrm{Ord}$ and let $\tau$ be an orientation of $T$. Then there is $\prec \in \mathrm{Ord}$ that agrees with $\prec'$ on every pair of $Y$, realizes $\tau$ on $T$, and has $\min(\prec) \notin D$.

Proof. Direct each pair of $Y$ according to $\prec'$ and each pair of $T$ according to $\tau$, as in the proof of Lemma 4.4; let $\vec{G}$ be the resulting directed graph on $[n]$. The argument given there, up to the sentence "So $\vec{G}$ is acyclic", does not involve the element $v$ of that lemma, and shows that $\vec{G}$ is acyclic. Consider the undirected graph $([n], Y \cup T)$, in which an element touched by no pair is a connected component by itself. In the notation of Section 4.2 it has $c(Y \cup T)$ components that contain a pair and $n - |V(Y \cup T)|$ components that are single untouched elements, so the number of its connected components is
$$c = n - |V(Y \cup T)| + c(Y \cup T) = n - r(Y \cup T) \ge |D| + 1 .$$
For each connected component $K$, the restriction of $\vec{G}$ to $K$ is a nonempty finite acyclic directed graph, so it has a vertex $v_K \in K$ with no incoming arc (if $K$ is a single element, $v_K$ is that element). No pair of $Y \cup T$ joins two different components, so $v_K$ has no incoming arc in $\vec{G}$ either. The elements $v_K$, one for each component, are pairwise distinct, and there are at least $|D| + 1$ of them; hence at least one of them, say $v$, is not in $D$. Put $v$ at the bottom and let the remaining elements follow in a topological ordering of $\vec{G} - v$. The resulting linear order $\prec$ is compatible with every arc of $\vec{G}$: the arcs at $v$ all leave $v$, and $v$ precedes every other element; the remaining arcs are arcs of $\vec{G} - v$. So $\prec$ agrees with $\prec'$ on $Y$, realizes $\tau$ on $T$, and $\min(\prec) = v \notin D$. $\square$

For $D = \{j\}$ the numerical hypothesis of Lemma 4.11 reads $r(Y \cup T) \le n - 2$: the graph $([n], Y \cup T)$ has at least two connected components.

Lemma 4.12 (second variant of Lemma 4.6). Lemma 4.6 remains true if its hypothesis $n \ge 8s + 2|\varphi| + 2$ is replaced by $n \ge 2s + |\varphi| + 2$.

Proof. The construction of Steps 1 to 3 is unchanged, and, as in the proof of Lemma 4.9, $r(Y \cup T) \le 2s_0 + |\varphi| \le 2s + |\varphi|$. Hence
$$|\{j\}| + r(Y \cup T) \le 2s + |\varphi| + 1 \le n - 1 .$$
Step 4 is not needed. In Step 5, let $\prec' \in H(\emptyset, \varphi')$ be arbitrary and define the orientation $\tau$ of $T$ as there. By Step 2, $Y \cap T = \emptyset$ and $r(Y \cup T) - r(Y) = |T|$. Lemma 4.11, applied to $Y$, $T$, $D = \{j\}$, $\prec'$ and $\tau$, gives $\prec \in \mathrm{Ord}$ that agrees with $\prec'$ on $Y$, realizes $\tau$ on $T$, and has $\min(\prec) \ne j$. The remainder of Step 5 uses only these three properties of $\prec$. In the verification that $\prec \in H(\{j\}, \varphi)$, the item on the minimum uses $\min(\prec) \ne j$ (and not which element the minimum is), the item on kept clauses uses the agreement on $Y$, and the item on dropped clauses uses the orientation $\tau$; the equality of the values of the terms of $\mathcal{M}_0$ on $\prec$ and $\prec'$ uses the agreement on $Y$. Hence $\prec' \in S$, as before. $\square$

Corollary 4.13. If there is an Ord-sequence of space $s$ on $[n]$, $n \ge 2$, then $n \le 4s + 1$. Consequently the bound $s > (n - 2)/4$ holds in both parts of Theorem L.

Proof. Repeat the proof of Theorem 4.8 under the assumption $n \ge 4s + 2$. Since $|\varphi_t| \le 2s$, we have $n \ge 2s + |\varphi_t| + 2$ at every step, so Lemma 4.12 applies in place of Lemma 4.6, and the same contradiction is reached. The consequence for Theorem L follows from Lemma 4.1 as in Section 4.5. $\square$

Remark 4.14 (where the constants $12$, $8$ and $4$ come from). The three versions differ only in the way in which the numerical hypothesis of the compression lemma provides an element that can be placed at the bottom of the repaired order.

- Constant $12$ (Lemma 4.6): an element outside $V(Y) \cup V(T) \cup \{j\}$ is used, and the elements touched by $Y$ and by $T$ are counted separately, $|V(Y)| \le 2\, r(Y) \le 8s$ and $|V(T)| \le 2|\varphi|$. The hypothesis is $n \ge 8s + 2|\varphi| + 2$.
- Constant $8$ (Lemma 4.9): the same kind of element is used, and the elements touched by $Y \cup T$ are counted at once, $|V(Y \cup T)| \le 2\, r(Y \cup T) \le 4s + 2|\varphi|$. The hypothesis is $n \ge 4s + 2|\varphi| + 2$.
- Constant $4$ (Lemma 4.12): an element other than $j$ with no incoming arc is used; it exists as soon as $([n], Y \cup T)$ has at least two connected components, and the number of components is $n - r(Y \cup T) \ge n - 2s - |\varphi|$. The hypothesis is $n \ge 2s + |\varphi| + 2$.

In all three versions the dynamics keeps $|\varphi_t| \le 2s$, and the conclusion is obtained by inserting this into the hypothesis. The passage from $12$ to $8$ replaces two separate counts by one count of rank; the passage from $8$ to $4$ replaces the inequality $|V(B)| \le 2\, r(B)$ of Lemma 4.2 by the identity "number of components $= n - r(B)$". The remaining $4$ is the sum of $2$, for the two copies of each term in Step 1 (the summand $2s$ in $r(Y \cup T) \le 2s + |\varphi|$), and $2$, for the bound $|\varphi| \le 2s$. The numerical hypothesis of Lemma 4.11 cannot be weakened to $|D| + r(Y \cup T) \le n$: if $Y$ is a Hamiltonian path of $K_n$, $T = \emptyset$, $\prec'$ is the order in which the path is traversed from one end $u$ to the other, and $D = \{u\}$, then every order that agrees with $\prec'$ on $Y$ has minimum $u$.

## 5. The upper bound

In this section the variables are those of Definition 2.1 as written, and only clauses of groups 2, 3 and 4 are used. For a clause $C = y_1 \lor \dots \lor y_r$ in literals $y_i$ let $\mu(C) = \prod_i \bar{y}_i$ be the monomial translating it (coefficient $1$; here $\bar{y}$ denotes the twin literal of $y$, and the monomial of the empty clause is $1$). For $k \le n$ and $i \in [k]$ put
$$A_k(i) = \bigvee_{j \in [k],\, j \ne i} x_{ij},$$
so that $A_n(i) = W_i$, $A_k(i) = A_{k-1}(i) \lor x_{ik}$ for $i < k$, and $A_1(1)$ is the empty clause.

Lemma 5.1 (a resolution refutation). $\mathrm{OP}_n$ has a configurational resolution refutation of clause space at most $n + 3$.

Proof. Download $W_1, \dots, W_n$; the memory then holds $A_n(1), \dots, A_n(n)$ (stage $n$). At stage $k$, for $k = n, \dots, 2$, the memory holds $k$ clauses, among them $A_k(k) = \bigvee_{j < k} x_{kj}$. For $i = 1, \dots, k - 1$ in turn, the clause $A_k(i)$ is replaced by $A_{k-1}(i)$ as follows. Start with the working clause $w = A_k(k)$ (the clause $A_k(k)$ itself stays in memory). For $j = 1, \dots, k - 1$ in turn:

- (a) download the transitivity clause $\bar{x}_{ik} \lor \bar{x}_{kj} \lor x_{ij}$ if $j \ne i$, or the antisymmetry clause $\bar{x}_{ik} \lor \bar{x}_{ki}$ if $j = i$, and apply the resolution rule to it and $A_k(i) = A_{k-1}(i) \lor x_{ik}$ on the variable $x_{ik}$. The result is $d_j = A_{k-1}(i) \lor \bar{x}_{kj}$ (for $j \ne i$ the literal $x_{ij}$ already occurs in $A_{k-1}(i)$). Delete the downloaded clause.
- (b) apply the resolution rule to $w$ and $d_j$ on the variable $x_{kj}$; in the result, the literal $x_{kj}$ of $w$ is replaced by the literals of $A_{k-1}(i)$. Delete the previous $w$ (unless it is $A_k(k)$) and $d_j$; the result is the new $w$.

After the indices $j_1, \dots, j_r$ have been treated, $w = A_{k-1}(i) \lor \bigvee_{j < k,\, j \notin \{j_1, \dots, j_r\}} x_{kj}$; after all $j < k$, $w = A_{k-1}(i)$. Delete $A_k(i)$ and keep $w$ as $A_{k-1}(i)$. When all $i < k$ have been treated, delete $A_k(k)$; this is stage $k - 1$. In (a) the negative literals of the downloaded clause are $\bar{x}_{ik}$ and $\bar{x}_{kj}$ ($\bar{x}_{ik}$ and $\bar{x}_{ki}$ if $j = i$), and $A_k(i)$ contains $x_{ik}$ but not $x_{kj}$; in (b) the only negative literal is $\bar{x}_{kj}$ in $d_j$. So in each application of the resolution rule the only pair of complementary literals in the two premises is the pair to which the rule is applied, and no tautological clause arises. At stage $2$, $i = 1$, the clause obtained is $A_1(1)$, the empty clause. At any moment the memory holds at most the $k$ clauses of the stage, the working clause, one downloaded clause or $d_j$, and one newly derived clause, that is, at most $n + 3$ clauses. $\square$

Lemma 5.2 (simulation of one resolution step). Let $x$ be a variable, and let $C$, $D$ be clauses that contain neither $x$ nor $\bar{x}$ and such that $C \lor D$ contains no pair of complementary literals. Suppose that a PCR configuration contains the monomials $\mu(C \lor x) = \mu(C)\,\bar{x}$ and $\mu(D \lor \bar{x}) = \mu(D)\,x$. Then there is a sequence of PCR steps (download of a complementarity axiom, multiplication by a literal, linear combination with coefficients $1$ and $-1$, deletion) which leads to the same configuration with the monomial $\mu(C \lor D)$ added, and during which the configuration never contains more than $8$ distinct terms besides those of the initial configuration. No boolean axiom is used, and all monomials that occur are multilinear.

Proof. Let $L = \mu(C \lor D)$, the product of the literals occurring in $\mu(C)$ or in $\mu(D)$, each once. By the hypotheses, $L$ contains neither $x$ nor $\bar{x}$.

(1) Starting from $\mu(C)\,\bar{x}$, multiply by the literals of $\mu(D)$ that do not occur in $\mu(C)$, one at a time, deleting each intermediate polynomial that does not belong to the initial configuration once the next one is derived (in particular, $\mu(C)\,\bar{x}$ is not deleted; the same convention applies in (2) to (4): a polynomial that belongs to the initial configuration is never deleted). The result is $P = L\bar{x}$. At most $2$ additional terms are present at any moment. (If there is no literal to multiply by, $P$ is the given monomial itself.)

(2) In the same way derive $Q = Lx$ from $\mu(D)\,x$. During this, the additional terms are that of $P$ and at most $2$ more.

(3) Download the complementarity axiom $x + \bar{x} - 1$ and multiply it by the literals of $L$, one at a time, deleting the previous polynomial after each multiplication. Each of these polynomials has $3$ terms, and at most two of them are present at the same time. The result is $A = Lx + L\bar{x} - L$. During this, the additional terms are those of $P$ and $Q$ and at most $6$ more, that is, at most $8$.

(4) Derive $R_1 = P + Q$ and then $R_2 = R_1 - A = L$. Delete whichever of $A$, $R_1$, $P$, $Q$ do not belong to the initial configuration. During this step the additional terms are $Lx$, $L\bar{x}$ and $L$.

No polynomial is ever multiplied by a literal that already occurs in one of its monomials, so all exponents are $1$ and no boolean axiom is needed. Polynomials of the initial configuration that are kept under the convention of (1) contribute no additional terms, and $L$, which contains neither $x$ nor $\bar{x}$, is none of the polynomials deleted; so the final configuration is the initial one with $L$ added. The identity $Lx + L\bar{x} - (Lx + L\bar{x} - L) = L$ holds over the integers, hence over every field. $\square$

Proof of Proposition U. Follow the refutation of Lemma 5.1, keeping each clause $C$ of the memory as the monomial $\mu(C)$. The download of a clause of $\mathrm{OP}_n$ is the download of its monomial. Each application of the resolution rule in (a) and (b) is replaced by the steps of Lemma 5.2, whose hypotheses hold by the remark on complementary literals in the proof of Lemma 5.1; deletions are deletions. At stage $k$, during the simulation of a step (a) the monomials that persist are those of the $k$ clauses of the stage, of $w$ (if it is not $A_k(k)$) and of the downloaded clause; during the simulation of a step (b) they are those of the $k$ clauses of the stage, of $w$ and of $d_j$. In both cases there are at most $k + 2$ of them, and Lemma 5.2 adds at most $8$ distinct terms. Hence every configuration has at most $k + 10 \le n + 10$ distinct terms. At the end the monomial of the empty clause, the polynomial $1$, is in memory. Only clauses of groups 2, 3 and 4 are downloaded, so this is a refutation of $\mathrm{OP}_n$ and of $\mathrm{LOP}_n$, over every field, with coefficients $1$ and $-1$. $\square$

Remark 5.3 (computations, and the constant). The refutation of this proof has been executed rule by rule for $n = 2, \dots, 12$ over $\mathbb{F}_2$, $\mathbb{F}_3$ and $\mathbb{Q}$ (the only downloads allowed being monomials of clauses of $\mathrm{OP}_n$ and complementarity axioms, with multiplications and linear combinations computed explicitly); it ends with the polynomial $1$, and its term space is exactly $n + 10$ for $n \ge 4$ (and $7$, $12$ for $n = 2$, $3$). Since every polynomial that occurs has at most $3$ monomials, the same refutation has $n + O(1)$ monomials in every configuration also when monomials are counted with repetitions. A variant of the resolution refutation with a different order of the steps (elements eliminated in another order, the antisymmetry clause used before the transitivity clauses; clause space $n + 1$) was run in the same way for $n = 3, \dots, 8$ over $\mathbb{Q}$ and $\mathbb{F}_2$ and used term space $n + 8$; we have not proved that constant for all $n$, and we make no claim about the least possible additive constant. These computations are not part of the proof.

## 6. Formalization

The lower bounds have machine-checked proofs in Lean 4 with Mathlib, in the directory `lean/` of the repository. The development consists of a statement file, 16 proof and test modules (including the proof of Rado's theorem), an axiom file and a root module; it contains no `sorry`, `admit` or `native_decide` and no added axiom, and each of the main theorems depends only on the three standard axioms of Lean with Mathlib (propositional extensionality, the axiom of choice, quotient soundness). We describe item by item what is covered; formal statements are given in the notation of this note, not verbatim. All definitions and top-level statements are in `lean/LOPPCRSpace/Statement.lean`, which imports only Mathlib.


Formal notions. A semantic refutation of space $s$ of a CNF is a sequence of sets of total 0/1 assignments, starting with the set of all assignments and ending with the empty set, in which each set is a union of cells of a dictionary of at most $s$ terms and each step either enlarges the set or keeps at least its intersection with the set of assignments satisfying one clause of the formula. This is the formal counterpart of term space in the configurational systems of [GKT25, Section 2.1] (the definition is over all 0/1 assignments, not only over the assignments $\alpha^{\prec}$). The formal PCR system is the one of Section 2.2: twin variables, boolean and complementarity axioms, one monomial per clause, linear combination, multiplication by a literal, deletion, with no restriction on degree or length; a refutation starts with the empty configuration and ends with a configuration containing $1$. Two space measures of a configuration are defined: the term space, in which the term of a monomial is the set of its literals with exponents forgotten, as in [GKT25, Definition 2.2]; and the number of monomials distinct as exponent vectors, which counts $x$ and $x^2$ separately and is at least the term space.

Machine-checked statements. For every $n \ge 2$ and every $s$:

- (constant $12$, semantic form) if $\mathrm{LOP}_n$ has a semantic refutation of space $s$, then $n < 12s + 2$; the same for $\mathrm{OP}_n$;
- (constant $12$, PCR, term space) for every field $\mathbb{F}$, if $\mathrm{LOP}_n$ has a PCR refutation over $\mathbb{F}$ in which every configuration has term space at most $s$, then $n < 12s + 2$; the same for $\mathrm{OP}_n$;
- (constant $12$, PCR, exponent vectors) the same two statements with the number of monomials distinct as exponent vectors in place of term space; these follow from the previous item;
- (constant $8$, semantic form) if $\mathrm{LOP}_n$ has a semantic refutation of space $s$, then $n < 8s + 2$; the same for $\mathrm{OP}_n$;
- (constant $8$, PCR, term space) for every field $\mathbb{F}$, if $\mathrm{LOP}_n$ has a PCR refutation over $\mathbb{F}$ in which every configuration has term space at most $s$, then $n < 8s + 2$; the same for $\mathrm{OP}_n$;
- (constant $4$, semantic form) if $\mathrm{LOP}_n$ has a semantic refutation of space $s$, then $n < 4s + 2$; the same for $\mathrm{OP}_n$;
- (constant $4$, PCR, term space) for every field $\mathbb{F}$, if $\mathrm{LOP}_n$ has a PCR refutation over $\mathbb{F}$ in which every configuration has term space at most $s$, then $n < 4s + 2$; the same for $\mathrm{OP}_n$.

The inequalities $n < 12s + 2$, $n < 8s + 2$ and $n < 4s + 2$ are $s > (n - 2)/12$, $s > (n - 2)/8$ and $s > (n - 2)/4$. The semantic statements correspond to part 1 of Theorem L, of Corollary L+ and of Corollary L++, and to Theorem 4.8, Corollary 4.10 and Corollary 4.13 combined with Lemma 4.1; the term space statements correspond to part 2. The PCR statements quantify over fields in an arbitrary universe (with decidable equality, which is no restriction classically). The compression lemma is formalized in three forms, with the hypotheses $n \ge 8s + 2|\varphi| + 2$ (Lemma 4.6), $n \ge 4s + 2|\varphi| + 2$ (Lemma 4.9) and $n \ge 2s + |\varphi| + 2$ (Lemma 4.12). In the development the four main theorems with the constant $4$ are named `main_semantic4`, `main_semantic4_OP`, `main_PCR_term4` and `main_PCR_term4_OP` (file `LemmaLB4.lean`), and the compression lemma with the third hypothesis is `lemmaLB4`. The theorems with the constant $8$ are `main_semantic8`, `main_semantic8_OP`, `main_PCR_term8` and `main_PCR_term8_OP` (file `LemmaLB8.lean`); those with the constant $12$ are `main_semantic`, `main_semantic_OP`, `main_PCR_term`, `main_PCR_term_OP`, `main_PCR`, `main_PCR_OP`, `main_PCR_univ` and `main_PCR_OP_univ` (files `Main.lean` and `MainTerm.lean`).

Audit of the formal statements. That a proof is machine-checked says nothing about whether the formal statement says what the paper statement says; this is examined separately, by reading the formal definitions against the definitions of [GKT25]. The readings described below were made by AI models of both families (Section 7, item 10), on the development before its statement files were merged into the single file `Statement.lean` of this repository; the merge moved the definitions and statements verbatim and changed only comments.

- Audited: the three statements formalized at the outset, namely the semantic form for $\mathrm{LOP}_n$ and the PCR form with exponent vectors for $\mathrm{LOP}_n$ and for $\mathrm{OP}_n$, each with the constant $12$ and, in the PCR form, for fields in the lowest universe. Independent readings agree that the formal formulas coincide with Definition 2.1 clause by clause, including the orientation of the wide clauses; that the formal PCR system and the semantic refutations cover the systems of [GKT25, Sections 2 and 2.1]; and that the statements cannot hold vacuously. They noted three points in which these statements differed from Theorem L as stated: the space measure (exponent vectors instead of term space, so that the PCR statement was, read literally, on the weaker side), the absence of a separately stated semantic form for $\mathrm{OP}_n$, and the universe of the field.
- Audited: the statements added to remove these three points (the term space statements, the semantic form for $\mathrm{OP}_n$, the statements over fields in an arbitrary universe), the statements with the constants $8$ and $4$, and the added unit tests. The audit found that the formal term space is the term space of [GKT25, Definition 2.2], that these statements agree with Theorem L, Corollary L+ and Corollary L++ as stated, and that none of them can hold vacuously.

Unit tests. The development checks, for $n = 2, 3$, that the formal clause sets equal explicitly written sets of clauses and that variants with a changed sign or orientation are not among them; that the clauses of groups 1 to 3 have exactly $n!$ satisfying assignments and that $\mathrm{LOP}_n$ and $\mathrm{OP}_n$ are unsatisfiable, while $\mathrm{LOP}_3$ without its transitivity clauses is satisfiable; that $\mathrm{OP}_2$ has a semantic refutation of space $1$ and, over every field, a PCR refutation in the formal system; and that there is no refutation of space $0$.

Outside the formalization. Proposition U (the upper bound; Lemmas 5.1 and 5.2) is not formalized. The statements for monomials counted with repetitions are not formalized separately.

Differences between the formal proof and Section 4. The formal proof does not normalize terms (terms are sets of literals on ordered pairs, and the distinction between narrow and wide terms is made through the set of underlying pairs; compare the last sentence of the paragraph "Cells" in the proof of Lemma 4.1 and Remark 4.7). Lemma 4.4 is proved by a different route (a linear functional vanishing on $Y$ with prescribed values on $T$, and a lexicographic key, instead of a shortest directed cycle). Of Lemma 4.3 only the direction used in the proof (forests are freely orientable; Lemma 4.5) is formalized. The free element in Step 4 is obtained by counting the elements touched by $Y \cup T$ at once, in the forms of the compression lemma with the constants $12$ and $8$; for the constant $8$ the count is that of Lemma 4.9. For the constant $4$, Lemma 4.11 is formalized only for $D = \{j\}$, the case used in Lemma 4.12 (the general case $|D| \ge 2$ is not formalized), and by a route that uses neither directed graphs nor sources: the vectors $e_v - e_j$, $v \ne j$, have rank $n - 1$, so if $r(Y \cup T) + 2 \le n$ one of them lies outside the span of $Y \cup T$; a linear functional that vanishes on this span and not on that vector is added, with a suitable weight, to the potential used in the formal proof of Lemma 4.4, and the resulting order agrees with the given order on $Y$, realizes the given orientation on $T$, and places $v$ before $j$. In the formal version the element $v$ precedes $j$ but need not be the minimum; this is what the clause $W_j$ requires. The count of the rank, $r(Y \cup T) \le 2s + |\varphi|$, is the one already formalized for the constant $8$. The graphic matroid of $K_n$ is represented by the vectors $e_a - e_b$ over $\mathbb{Q}$, and Rado's theorem is taken, with its machine-checked proof, from the formal development accompanying [Tse26] (file `Rado.lean`).

## 7. Limits and remaining questions

1. Elements versus variables. The bounds are linear in the number $n$ of elements and of order $\sqrt{N}$ in the number $N = n(n - 1)$ of variables. By Proposition U no bound linear in $N$ holds for these formulas.

2. Wide clauses only. Theorem L is a statement about the formula of [GKT25, Corollary 7.2], whose clauses $W_i$ have width $n - 1$, and about its subformula $\mathrm{OP}_n$. Let $\mathrm{eLOP}_n$ be the 3-CNF version in which each $W_j$ is split into a chain of clauses of width at most $3$ by means of extension variables. The argument above does not apply to $\mathrm{eLOP}_n$ as written. We record two descriptions of where it stops. (i) If the extension variables are interpreted on $\mathrm{Ord}$ as the conjunctions they stand for, their negations restrict on $\mathrm{Ord}$ to disjunctions of pair literals, not to Ord-terms, so a monomial containing a negated extension variable cannot be set to $0$ by a killing 2-clause on two pairs (Steps 3 and 5 of Lemma 4.6), and the chain clauses are not valid on all of $\mathrm{Ord}$ (Lemma 4.1); if instead the extension variables are kept as independent variables, the chain clauses are not valid on the base set and have to be recorded in the house, and we do not see how to bound the record that has to be kept along a chain of implications (compare Section 4.6). (ii) The information of one wide clause arrives in many downloads, intermediate states have to be kept in the house, the coordinates that are freely orientable on the enlarged base set no longer form the forest matroid (Lemma 4.3), and the repair by a bottom element can conflict with values of extension variables inside $Y$. We know of no general theorem that transfers a PCR space lower bound from a formula with wide clauses to its 3-CNF version in this situation: the transfer theorem [FLNRT15, Theorem 7.4] is for weight-constrained formulas [FLNRT15, Definition 7.1], in which every wide clause is accompanied by the binary clauses forbidding two of its literals to be true together, and $\mathrm{LOP}_n$ is not of this kind (several elements may lie below a given one). $\mathrm{GOP}(G)$ over graphs of constant degree [GKT25, Theorem 7.1] is not covered either: the substitution in the proof of [GKT25, Corollary 7.2] turns refutations of $\mathrm{LOP}_n$ into refutations of $\mathrm{GOP}(G)$, so a lower bound for $\mathrm{LOP}_n$ does not by itself give one for $\mathrm{GOP}(G)$, and in our argument an axiom of $\mathrm{GOP}(G)$, which involves only the neighbours of one element, can be enclosed by the protected set (Section 4.6). For $\mathrm{GOP}(G)$ the bound known to us remains $\Omega(\sqrt{n})$ [GKT25, Theorem 7.1]; in [GKT25, Section 7.1.1] we have not found a bound stated for the 3-CNF version of $\mathrm{LOP}_n$. For the constant-width versions the question of a linear bound remains open.

3. The general question on width. Whether PCR space $s$ implies resolution width $O(s) + O(k)$ for $k$-CNF formulas [GKT25, Sections 1.1 and 8] is not addressed: $\mathrm{LOP}_n$ has $k = n - 1$, a range in which that inequality says nothing. If that inequality holds, a bound of the form of Theorem L (with another constant) would follow from it along the route of [GKT25, Corollary 7.2]; Theorem L is thus on the side of the consequences of that statement and is neither evidence for it nor against it.

4. Functional pigeonhole formulas. The argument rests on two properties of the base set $\mathrm{Ord}$: the sets of coordinates on which it is freely orientable are the independent sets of a matroid (Lemma 4.3), and this freedom persists over contractions (Lemma 4.4). For the functional pigeonhole principle, with the base set of partial injective maps, the corresponding sets are the matchings of a complete bipartite graph, which do not form a matroid; the argument stops at the analogue of Lemma 4.3 and at the use of Rado's theorem.

5. The pigeonhole principle (a consistency test, not a claim of this note). For the ordinary pigeonhole principle, with the base set of assignments placing at most one pigeon in each hole, the corresponding sets form the partition matroid of the holes, and the skeleton of the argument coincides step by step with the known proof of the linear lower bound on monomial space [Bon17, Theorem 5.1], which that source attributes to [ABRW02]: the ideal there corresponds to the base set here, the blocks to the classes of the partition matroid, Hall's theorem to Rado's theorem, and an unused hole to a free element. This is an agreement with a known result and not a new statement.

6. Transitivity. If the transitivity clauses are removed from $\mathrm{LOP}_n$, the formula is satisfiable for $n \ge 3$ (by any tournament in which every element has an element below it; such tournaments exist for every $n \ge 3$), there are no refutations, and the statement is vacuous. The proof never uses unsatisfiability; it uses that every $\alpha^{\prec}$ satisfies all clauses other than the wide ones (Lemma 4.1). If narrow clauses not valid on $\mathrm{Ord}$ are added, that step fails, as it should.

7. Relation to the companion note on Tseitin formulas. Steps 1 to 3 of Lemma 4.6 are those of the compression lemma of [Tse26], carried out in the graphic matroid of $K_n$ instead of a cographic matroid; they use general matroid facts only. Two points do not follow from the Tseitin case. (a) The base set is not affine and its fibres are not uniform: the projection of $\mathrm{Ord}$ to the three pairs of a triangle has $6$ elements, which is not a power of $2$. What is used instead is the conditional surjectivity of Lemma 4.4. (b) In $K_n$ a set $X$ of pairs can contain a clique, so $|X|$ can be quadratic in $r(X)$ and no bound of the form $|X| \le K\, r(X)$ holds; the proof needs only the number of touched elements, $|V(Y)| \le 2\, r(Y)$ (Lemma 4.2), or, for the constant $4$, the number $n - r(Y \cup T)$ of connected components of $([n], Y \cup T)$ (Lemma 4.11). Since a wide clause is a spanning star, no expansion constant and no record of enclosed vertices is needed (Section 4.6).

8. Graph tautologies and Question 5.2 of [Bon17]. The graph tautology $\mathrm{GT}_n$ of [ABRW02, Definition 3.12] consists of the transitivity clauses, the antisymmetry clauses, and the clauses $\bigvee_{k \ne j} x_{kj}$ for $j \in [n]$; it has no linearity clauses. The renaming of variables $x_{ij} \mapsto x_{ji}$ maps the transitivity clauses to transitivity clauses, the antisymmetry clauses to antisymmetry clauses, and $W_i$ to $\bigvee_{j \ne i} x_{ji}$, so it maps $\mathrm{OP}_n$ to $\mathrm{GT}_n$. As sets of clauses, $\mathrm{LOP}_n$ is $\mathrm{GT}_n$ (after this renaming) together with the linearity clauses; a refutation of $\mathrm{GT}_n$ is a refutation of $\mathrm{LOP}_n$, so the lower bound for $\mathrm{LOP}_n$ gives the one for $\mathrm{GT}_n$, and not conversely. (The sources differ in the reading of the wide clauses: in [ABRW02] the clause $\bigvee_{k \ne j} x_{kj}$ says that $j$ is not a source node, in [BN21, Section 7.4.2, (7.11)] the wide clause says that an element is not minimal, and in [GKT25] that it is not maximal; these formulas are mapped to one another by the renaming above. The handbook chapter [BN21, Section 7.4.2] remarks that variants of ordering principle formulas appear under the names least number principle formula and graph tautology formula.) The polynomial calculus of [Bon17, Chapter 4] has twin variables, translates a clause into one monomial, and is presented by sequences of configurations with download, erasure and inference; its measure $\mathrm{MSp}$ is the number of distinct monomials [Bon17, Section 4.3]. This is configurational PCR, and $\mathrm{MSp}$ is at least the term space. Hence Theorem L gives $\mathrm{MSp}(\pi) > (n - 2)/12$, and Corollary L++ gives $\mathrm{MSp}(\pi) > (n - 2)/4$, for every refutation $\pi$ of $\mathrm{GT}_n$ in that system, which is the case of graph tautologies in Question 5.2 (with $r$ of order $n$). Question 5.2 in general, for all $r$-semiwide formulas, and its other named case, the functional pigeonhole principle [Bon17, Question 5.1], are not addressed (item 4).

9. Literature search. Our search covered the sources quoted in Section 1, the lists of citing papers available in two bibliographic indexes, the titles of the 2026 reports of ECCC, searches of arXiv through its API, and keyword searches on the web. It did not cover the citation lists of Google Scholar, a complete listing of the arXiv category cs.LO, or a second pass over the 2025 reports of ECCC, and it covered Zenodo, ResearchGate and AI-assisted notes of 2026 only as far as web searches found them. Statements such as "known to us" are to be read with this range. We make no claim of priority.

10. Verification. The derivations were developed with AI assistance (Claude by Anthropic). The proofs were checked by AI models of two different families: adversarial checks by models of the same family that rederived every step from scratch, and cross-family checks by Gemini (Google). For the constant $4$ (Section 4.8), a derivation, a same-family check and a cross-family check were made independently of one another. The English text of this note was checked again in the same two ways. Theorem L, Corollary L+ and Corollary L++ are machine-checked within the scope described in Section 6, and the formal statements were read against this note and against [GKT25] by AI models of both families. Proposition U is checked on paper only (by both families) and by the computations of Remark 5.3; it is not formalized. No human expert has reviewed the proofs, and the note has not been peer-reviewed. Numerical experiments (exhaustive verification of Lemmas 4.3 and 4.4 for small $n$; random and exhaustive tests of Lemma 4.6 for $n \le 8$, in which deliberately broken variants of the construction were detected; a trace of repeated downloads for $n = 38$, $s = 3$; exhaustive ($n = 4$) and random ($n \le 10$) tests of the step of Lemma 4.11 that bounds the number of sources from below by the number of components, and exhaustive and random tests of Lemma 4.12 for $n \le 14$, in both of which variants with the numerical hypothesis weakened by one were detected, and a trace of repeated downloads for $n = 14$, $s = 3$; the construction of Remark 3.2 checked step by step for $n \le 8$; the computations of Remark 5.3) support individual steps; they are not part of the proofs. The script `verify.py` of the repository repeats a part of them (Section 8).

11. The constant. Corollary L++ changes the constant of the lower bound and not its order: the bounds $(n - 2)/12$, $(n - 2)/8$ and $(n - 2)/4$ are all linear in $n$. We do not know the least term space of a refutation of $\mathrm{LOP}_n$ or $\mathrm{OP}_n$ beyond the fact that it lies between $(n - 2)/4$ and $n + 10$. By Remark 3.2, an argument that passes through Lemma 4.1 alone cannot give more than $\lceil (n - 1)/2 \rceil$.

## 8. The verifier

The script `verify.py` of the repository (Python standard library only, exact arithmetic) checks: the formulas $\mathrm{LOP}_n$ and $\mathrm{OP}_n$ for $n \le 4$ (unsatisfiability, the $n!$ models of the narrow clauses, identity (2.1), the renaming to $\mathrm{GT}_n$, satisfiability without the transitivity clauses); Lemma 4.3 exhaustively for $n \le 4$; Lemmas 4.4 and 4.11 on random instances for $n \le 6$, by brute force over all orders, and the example at the end of Remark 4.14; the construction of Steps 1 to 3 of Lemma 4.6 under the hypothesis of Lemma 4.12, carried out literally on random instances for $n \le 6$, with the conclusion checked over all orders; the least space of an Ord-sequence for $n \le 4$ (Remark 3.1) and the construction of Remark 3.2; the refutation of Proposition U, executed rule by rule over $\mathbb{F}_2$, $\mathbb{F}_3$ and $\mathbb{Q}$ for $n \le 8$, with term space $7$, $12$ and $n + 10$ as in Remark 5.3; and the arithmetic of the statements. With the option `--deep` it uses larger $n$ ($n = 5$ for Remark 3.1, $n \le 7$ for Lemmas 4.4, 4.11 and 4.12, $n \le 12$ for Proposition U). It checks small instances only; it does not check the theorems.

## Acknowledgements

The argument was found, and the proofs, the verifier and the Lean formalization were drafted and checked, with the help of AI assistants: Claude by Anthropic, and Gemini by Google for the cross-family checks.

## References

- [ABRW02] M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson. Space complexity in propositional calculus. SIAM J. Comput. 31(4) (2002) 1184–1211. doi 10.1137/S0097539700366735.
- [BG12] I. Bonacina, N. Galesi. Pseudo-partitions, transversality and locality: a combinatorial characterization for the space measure in algebraic proof systems. Electronic Colloquium on Computational Complexity, Report TR12-119, September 2012.
- [BG15] I. Bonacina, N. Galesi. A framework for space complexity in algebraic proof systems. J. ACM 62(3), Article 23, pp. 1–20, 2015. doi 10.1145/2699438.
- [BN21] S. Buss, J. Nordström. Proof complexity and SAT solving. Chapter 7 in: A. Biere, M. Heule, H. van Maaren, T. Walsh (eds.), Handbook of Satisfiability, 2nd edition, IOS Press, 2021, pp. 233–350. doi 10.3233/FAIA200990.
- [Bon17] I. Bonacina. Space in Weak Propositional Proof Systems. Springer, Cham, 2017. doi 10.1007/978-3-319-73453-8.
- [Tse26] Y. Obuchi. Monomial space lower bounds for PCR refutations of Tseitin formulas: terminal separation and linear bounds on expanders. Research note, 2026. Zenodo, doi 10.5281/zenodo.24968873. https://github.com/ObuchiYuki/tseitin-pcr-linear-space.
- [FLMNV25] Y. Filmus, M. Lauria, M. Mikša, J. Nordström, M. Vinyals. Towards an understanding of polynomial calculus: new separations and lower bounds. Theory of Computing 21, Article 4, pp. 1–48, 2025. doi 10.4086/toc.2025.v021a004.
- [FLNRT15] Y. Filmus, M. Lauria, J. Nordström, N. Ron-Zewi, N. Thapen. Space complexity in polynomial calculus. SIAM J. Comput. 44(4) (2015) 1119–1153. doi 10.1137/120895950.
- [GKT25] N. Galesi, L. A. Kołodziejczyk, N. Thapen. Polynomial calculus space and resolution width. Theory of Computing 21, Article 6, pp. 1–29, 2025. doi 10.4086/toc.2025.v021a006.
- [GL10] N. Galesi, M. Lauria. Optimality of size-degree tradeoffs for polynomial calculus. ACM Trans. Comput. Logic 12(1), Article 4, pp. 1–22, 2010. doi 10.1145/1838552.1838556.
- [GOR24] S. Gryaznov, S. Ovcharov, A. Riazanov. Resolution over linear equations: combinatorial games for tree-like size and space. ACM Trans. Comput. Theory 16(3), Article 15, pp. 1–15, 2024. doi 10.1145/3675415. arXiv:2404.08370.
- [LMNV25] M. Lauria, M. Mikša, J. Nordström, M. Vinyals. A simplified proof for the monomial space complexity of random 4-CNF formulas in polynomial calculus. Manuscript dated December 29, 2025; to appear in Theory of Computing (2026).
- [MN24] M. Mikša, J. Nordström. A generalized method for proving polynomial calculus degree lower bounds. J. ACM 71(6), Article 37, pp. 1–43, 2024. Preliminary version in CCC 2015.
- [Rad42] R. Rado. A theorem on independence relations. Quart. J. Math. Oxford Ser. 13(1) (1942) 83–89. doi 10.1093/qmath/os-13.1.83.
