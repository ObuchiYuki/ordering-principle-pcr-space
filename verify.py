#!/usr/bin/env python3
"""Independent checks for "Term space of PCR refutations of the linear ordering principle".

Standard library only, exact arithmetic (integers, fractions, integers mod p).
Exit code 0 means every check passed.

What this script checks (small instances and the arithmetic of the statements only; it
does not and cannot check the theorems for all n):

  A. The formulas LOP_n, OP_n for small n: unsatisfiable; the assignments satisfying the
     narrow clauses (groups 1-3) are exactly the n! assignments alpha^< of linear orders;
     identity (2.1) "alpha^< satisfies W_i iff min(<) != i"; dropping transitivity makes
     LOP_n satisfiable for n >= 3 (Section 7, item 6).
  B. Lemma 4.3 (free sets are forests), exhaustively for small n.
  C. Lemma 4.4 and Lemma 4.11 (freedom over a contraction) on random instances, by brute
     force over all linear orders; the Hamiltonian-path example of Remark 4.14 showing
     that the hypothesis of Lemma 4.11 cannot be weakened by one.
  D. The compression lemma in the form of Lemma 4.12 (hypothesis n >= 2s + |phi| + 2,
     the form behind the constant 4): the construction of Steps 1-3 is carried out
     literally (a deficiency maximizer, Rado transversals by brute force), and the
     conclusion H(empty, phi') subset S is checked over all linear orders.
  E. Remark 3.1 and Remark 3.2: least space of an Ord-sequence for n = 2..4 (n = 5 with
     --deep) by exhaustive search; the construction of Remark 3.2 step by step; the
     assignment used in the parenthetical remark of Remark 3.2.
  F. Proposition U: the refutation of Lemmas 5.1 and 5.2 is executed rule by rule over
     F_2, F_3 and Q, and its term space is compared with n + 10.
  G. The arithmetic of the statements: s > (n-2)/c  <=>  n <= c*s + 1, the integer forms,
     and the thresholds of Remark 3.1.

Usage:  python3 verify.py         (well under a minute)
        python3 verify.py --deep  (larger n and more random trials)
"""

import itertools
import random
import sys
from fractions import Fraction
from math import ceil, factorial

DEEP = "--deep" in sys.argv
FAILURES = []


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)
        print("FAIL:", msg)
    return cond


def section(title):
    print("==", title)


# ---------------------------------------------------------------------------
# Formulas. A literal is (var, value) with var = (i, j), i != j, meaning x_ij = value.
# ---------------------------------------------------------------------------

def variables(n):
    return [(i, j) for i in range(n) for j in range(n) if i != j]


def lop_groups(n):
    lin = [frozenset({((i, j), True), ((j, i), True)}) for i in range(n) for j in range(n) if i < j]
    anti = [frozenset({((i, j), False), ((j, i), False)}) for i in range(n) for j in range(n) if i < j]
    trans = [frozenset({((i, j), False), ((j, k), False), ((i, k), True)})
             for i in range(n) for j in range(n) for k in range(n) if len({i, j, k}) == 3]
    wide = [frozenset({((i, j), True) for j in range(n) if j != i}) for i in range(n)]
    return lin, anti, trans, wide


def sat_clause(C, a):
    return any(a[v] == b for (v, b) in C)


def all_assignments(n):
    vs = variables(n)
    for bits in itertools.product((False, True), repeat=len(vs)):
        yield dict(zip(vs, bits))


def alpha_of(order):
    """order: tuple listing the elements from the least to the greatest.
    alpha(x_ij) = 1 iff j precedes i."""
    pos = {e: k for k, e in enumerate(order)}
    n = len(order)
    return {(i, j): pos[j] < pos[i] for i in range(n) for j in range(n) if i != j}


def check_formulas():
    section("A. formulas LOP_n, OP_n")
    for n in ([2, 3, 4] + ([5] if DEEP else [])):
        lin, anti, trans, wide = lop_groups(n)
        narrow = lin + anti + trans
        lop = narrow + wide
        op = anti + trans + wide
        if n <= 4:
            sat_narrow = []
            for a in all_assignments(n):
                if all(sat_clause(C, a) for C in narrow):
                    sat_narrow.append(tuple(sorted(a.items())))
            check(len(sat_narrow) == factorial(n), f"n={n}: narrow clauses have n! models")
            orders = {tuple(sorted(alpha_of(o).items())) for o in itertools.permutations(range(n))}
            check(set(sat_narrow) == orders, f"n={n}: models of narrow clauses are the alpha^<")
            check(not any(all(sat_clause(C, a) for C in lop) for a in all_assignments(n)),
                  f"n={n}: LOP_n unsatisfiable")
            check(not any(all(sat_clause(C, a) for C in op) for a in all_assignments(n)),
                  f"n={n}: OP_n unsatisfiable")
            if n >= 3:
                notrans = lin + anti + wide
                check(any(all(sat_clause(C, a) for C in notrans) for a in all_assignments(n)),
                      f"n={n}: LOP_n without transitivity satisfiable")
        for o in itertools.permutations(range(n)):
            a = alpha_of(o)
            check(all(sat_clause(C, a) for C in narrow), f"n={n}: alpha^< satisfies narrow")
            for i in range(n):
                check(sat_clause(wide[i], a) == (o[0] != i), f"n={n}: identity (2.1)")
        # the renaming x_ij -> x_ji maps OP_n to GT_n (ABRW Def. 3.12, Section 7 item 8)
        ren = lambda C: frozenset({((v[1], v[0]), b) for (v, b) in C})
        gt = set(anti) | set(trans) | {frozenset({((k, j), True) for k in range(n) if k != j})
                                       for j in range(n)}
        check({ren(C) for C in op} == gt, f"n={n}: renaming maps OP_n to GT_n")
    print("   ok" if not FAILURES else "   (failures above)")


# ---------------------------------------------------------------------------
# Graphic matroid of K_n. A pair is a frozenset {a, b}.
# ---------------------------------------------------------------------------

def rank(pairs):
    parent = {}

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    r = 0
    for p in pairs:
        a, b = tuple(p)
        parent.setdefault(a, a)
        parent.setdefault(b, b)
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[ra] = rb
            r += 1
    return r


def all_pairs(n):
    return [frozenset(p) for p in itertools.combinations(range(n), 2)]


def positions(order):
    return {e: k for k, e in enumerate(order)}


def lit_true(lit, pos):
    """lit = (a, b) meaning [a < b]."""
    return pos[lit[0]] < pos[lit[1]]


def check_O1():
    section("B. Lemma 4.3: all orientations realized iff forest")
    for n in ([3, 4] + ([5] if DEEP else [])):
        orders = [positions(o) for o in itertools.permutations(range(n))]
        E = all_pairs(n)
        for k in range(len(E) + 1):
            for Phi in itertools.combinations(E, k):
                forest = rank(Phi) == len(Phi)
                realized_all = True
                for signs in itertools.product((0, 1), repeat=len(Phi)):
                    lits = [tuple(sorted(p)) if s == 0 else tuple(sorted(p))[::-1]
                            for p, s in zip(Phi, signs)]
                    if not any(all(lit_true(l, pos) for l in lits) for pos in orders):
                        realized_all = False
                        break
                check(forest == realized_all, f"n={n}: Lemma 4.3 for {sorted(map(sorted, Phi))}")
    print("   ok" if not FAILURES else "   (failures above)")


def random_orientation(p, rng):
    a, b = tuple(p)
    return (a, b) if rng.random() < 0.5 else (b, a)


def check_O2(rng):
    section("C. Lemmas 4.4 and 4.11 (random instances, brute force over orders)")
    trials = 1500 if DEEP else 300
    ns = [4, 5, 6] + ([7] if DEEP else [])
    count4, count11 = 0, 0
    for n in ns:
        perms = list(itertools.permutations(range(n)))
        poss = [positions(o) for o in perms]
        E = all_pairs(n)
        for _ in range(trials):
            Y = set(rng.sample(E, rng.randint(0, min(len(E), n + 1))))
            rest = [e for e in E if e not in Y]
            T = []
            for e in rng.sample(rest, len(rest)):
                if len(T) >= rng.randint(0, 3):
                    break
                if rank(list(Y) + T + [e]) - rank(Y) == len(T) + 1:
                    T.append(e)
            rY = rank(Y)
            if rank(list(Y) + T) - rY != len(T):
                continue
            prev = poss[rng.randrange(len(poss))]
            tau = [random_orientation(e, rng) for e in T]

            def ok(pos):
                for e in Y:
                    a, b = tuple(e)
                    if (pos[a] < pos[b]) != (prev[a] < prev[b]):
                        return False
                return all(lit_true(l, pos) for l in tau)
            # Lemma 4.11
            rYT = rank(list(Y) + T)
            dmax = n - 1 - rYT
            if dmax >= 0:
                D = set(rng.sample(range(n), rng.randint(0, dmax)))
                found = any(ok(pos) and perms[k][0] not in D for k, pos in enumerate(poss))
                check(found, f"Lemma 4.11 n={n} Y={Y} T={T} D={D}")
                count11 += 1
            # Lemma 4.4
            touched = set().union(*Y, *T) if (Y or T) else set()
            free = [v for v in range(n) if v not in touched]
            if free:
                v = rng.choice(free)
                found = any(ok(pos) and perms[k][0] == v for k, pos in enumerate(poss))
                check(found, f"Lemma 4.4 n={n} Y={Y} T={T} v={v}")
                count4 += 1
        # Remark 4.14: Hamiltonian path, T empty, D = {u}: |D| + r = n and the minimum is forced.
        path = [frozenset({k, k + 1}) for k in range(n - 1)]
        prev = positions(tuple(range(n)))
        agreeing = [o for o, pos in zip(perms, poss)
                    if all((pos[min(e)] < pos[max(e)]) == (prev[min(e)] < prev[max(e)]) for e in path)]
        check(len(agreeing) == 1 and agreeing[0][0] == 0, f"Remark 4.14 example n={n}")
    print(f"   ok ({count4} instances of Lemma 4.4, {count11} of Lemma 4.11)"
          if not FAILURES else "   (failures above)")


# ---------------------------------------------------------------------------
# D. Compression lemma, form of Lemma 4.12.
# An Ord-term is a dict pair -> literal (a, b) meaning [a < b].
# A killing clause is a pair of literals (l1, l2) on distinct pairs: "not both true".
# ---------------------------------------------------------------------------

def term_val(m, pos):
    return all(lit_true(l, pos) for l in m.values())


def kc_sat(c, pos):
    return not (lit_true(c[0], pos) and lit_true(c[1], pos))


def admissible(phi):
    prs = [frozenset(l) for c in phi for l in c]
    return len(set(prs)) == len(prs) and rank(prs) == len(prs)


def compression_trial(n, perms, poss, rng, s, nphi):
    E = all_pairs(n)
    # random admissible phi
    for _ in range(50):
        prs = rng.sample(E, 2 * nphi)
        if rank(prs) == len(prs):
            break
    else:
        return None
    phi = [((tuple(random_orientation(prs[2 * k], rng))), tuple(random_orientation(prs[2 * k + 1], rng)))
           for k in range(nphi)]
    assert admissible(phi)
    # random dictionary of s Ord-terms (possibly unsatisfiable on Ord, possibly constant 1)
    M0 = []
    for _ in range(s):
        k = rng.choice([0, 1, 2, 2, 3, 3, 4])
        ps = rng.sample(E, k)
        M0.append({p: random_orientation(p, rng) for p in ps})
    j = rng.randrange(n)
    # S = union of the cells of M0 that meet H({j}, phi)
    sig = [tuple(term_val(m, pos) for m in M0) for pos in poss]
    inH = [perms[k][0] != j and all(kc_sat(c, pos) for c in phi) for k, pos in enumerate(poss)]
    good = {sig[k] for k in range(len(poss)) if inH[k]}
    S = [sig[k] in good for k in range(len(poss))]
    # Step 1: items and a deficiency maximizer
    items = []
    for t, m in enumerate(M0):
        items.append(("m", t, 1, frozenset(m)))
        items.append(("m", t, 2, frozenset(m)))
    for c_idx, c in enumerate(phi):
        items.append(("c", c_idx, 0, frozenset({frozenset(c[0]), frozenset(c[1])})))
    best, maximizers = None, []
    for mask in range(1 << len(items)):
        I = [items[i] for i in range(len(items)) if mask >> i & 1]
        U = set().union(*[it[3] for it in I]) if I else set()
        f = len(I) - rank(U)
        if best is None or f > best:
            best, maximizers = f, [mask]
        elif f == best:
            maximizers.append(mask)
    mask = rng.choice(maximizers)
    J = [items[i] for i in range(len(items)) if mask >> i & 1]
    Jset = set(J)
    for t in range(len(M0)):
        a1 = ("m", t, 1, frozenset(M0[t])) in Jset
        a2 = ("m", t, 2, frozenset(M0[t])) in Jset
        check(a1 == a2, "Step 1: both copies or neither")
    X = set().union(*[it[3] for it in J]) if J else set()
    rX = rank(X)
    narrow = {it[1] for it in J if it[0] == "m"}
    kept = [phi[it[1]] for it in J if it[0] == "c"]
    a, b = len(narrow), len(kept)
    check(b <= 2 * a and rX <= 2 * a + b, "Step 1: b <= 2a, r(X) <= 2a + b")
    # Step 2: Rado transversal in M / X, by brute force
    rem = [it for it in items if it not in Jset]
    choices = [sorted(it[3] - X, key=sorted) for it in rem]
    sols = []
    for pick in itertools.product(*choices):
        if len(set(pick)) == len(pick) and rank(list(X) + list(pick)) - rX == len(pick):
            sols.append(pick)
            if len(sols) > 20:
                break
    if not check(len(sols) > 0, "Step 2: Rado transversal exists"):
        return False
    pick = rng.choice(sols)
    rho = dict(zip(rem, pick))
    # Step 3: new clauses
    phi_new = list(kept)
    for t, m in enumerate(M0):
        if t in narrow:
            continue
        e1 = rho[("m", t, 1, frozenset(m))]
        e2 = rho[("m", t, 2, frozenset(m))]
        phi_new.append((m[e1], m[e2]))
    check(admissible(phi_new), "Step 3: phi' admissible")
    check(len(phi_new) <= 2 * s, "Step 3: |phi'| <= 2s")
    # rank count of Lemmas 4.9 / 4.12
    P = [rho[it] for it in rem if it[0] == "m"]
    T = [rho[it] for it in rem if it[0] == "c"]
    check(rank(list(X) + P + T) <= 2 * s + nphi, "r(Y u T) <= 2s + |phi|")
    # conclusion H(empty, phi') subset S
    for k, pos in enumerate(poss):
        if all(kc_sat(c, pos) for c in phi_new):
            if not check(S[k], f"Lemma 4.12 conclusion n={n} s={s} |phi|={nphi}"):
                return False
    return True


def check_compression(rng):
    section("D. Compression lemma, hypothesis n >= 2s + |phi| + 2 (Lemma 4.12)")
    ns = [4, 5, 6] + ([7] if DEEP else [])
    trials = 120 if DEEP else 40
    done = 0
    for n in ns:
        perms = list(itertools.permutations(range(n)))
        poss = [positions(o) for o in perms]
        for s in range(0, 4):
            for nphi in range(0, 4):
                if n < 2 * s + nphi + 2 or 2 * s + nphi > 7:
                    continue
                for _ in range(trials):
                    r = compression_trial(n, perms, poss, rng, s, nphi)
                    if r is not None:
                        done += 1
    print(f"   ok ({done} random instances)" if not FAILURES else "   (failures above)")


# ---------------------------------------------------------------------------
# E. Ord-sequences: least space for small n; Remark 3.2.
# ---------------------------------------------------------------------------

def least_space_ord_sequence(n, smax):
    perms = list(itertools.permutations(range(n)))
    poss = [positions(o) for o in perms]
    N = len(perms)
    full = (1 << N) - 1
    E = all_pairs(n)
    # all Ord-terms, as bitmasks of the orders where they are 1
    term_masks = set()
    for choice in itertools.product((None, 0, 1), repeat=len(E)):
        lits = [tuple(sorted(p)) if c == 0 else tuple(sorted(p))[::-1]
                for p, c in zip(E, choice) if c is not None]
        mask = 0
        for k, pos in enumerate(poss):
            if all(lit_true(l, pos) for l in lits):
                mask |= 1 << k
        term_masks.add(mask)
    term_masks = sorted(term_masks)
    notmin = []
    for j in range(n):
        m = 0
        for k, o in enumerate(perms):
            if o[0] != j:
                m |= 1 << k
        notmin.append(m)
    for s in range(0, smax + 1):
        # sets that are unions of cells of some dictionary of at most s terms
        fam = set()
        for D in itertools.combinations_with_replacement(term_masks, s) if s else [()]:
            cells = {}
            for k in range(N):
                key = tuple((t >> k) & 1 for t in D)
                cells[key] = cells.get(key, 0) | (1 << k)
            cl = list(cells.values())
            for sel in itertools.product((0, 1), repeat=len(cl)):
                u = 0
                for c, b in zip(cl, sel):
                    if b:
                        u |= c
                fam.add(u)
        fam = list(fam)
        # reachability from full to 0
        seen = {full}
        stack = [full]
        while stack:
            S = stack.pop()
            if S == 0:
                return s
            needs = [S & m for m in notmin] + [S]
            for T in fam:
                if T in seen:
                    continue
                if any(T & r == r for r in needs):
                    seen.add(T)
                    stack.append(T)
        if 0 in seen:
            return s
    return None


def check_ord_sequences():
    section("E. Ord-sequences (Remarks 3.1 and 3.2)")
    expected = {2: 1, 3: 1, 4: 2, 5: 2}
    for n in ([2, 3, 4] + ([5] if DEEP else [])):
        if n <= 4:
            v = least_space_ord_sequence(n, 2)
        else:
            # space 1 is excluded by exhaustive search; space 2 = ceil((n-1)/2) is attained
            # by the construction of Remark 3.2, checked below
            v = least_space_ord_sequence(n, 1)
            v = 2 if v is None else v
        check(v == expected[n], f"least space of an Ord-sequence n={n}: got {v}")
        check(v >= ceil((n - 1) / 4) and v <= ceil((n - 1) / 2), f"n={n}: within the bounds")
    # Remark 3.2 construction, step by step
    for n in range(2, 8):
        s = ceil((n - 1) / 2)
        perms = list(itertools.permutations(range(n)))

        def m(i, o):
            return o[0] == i  # m_i = prod_{k != i} [i < k] is 1 iff min = i
        S = [{o for o in perms if o[0] not in range(t)} for t in range(n + 1)]
        check(S[0] == set(perms) and S[n] == set(), f"Remark 3.2 ends n={n}")
        for t in range(1, n + 1):
            check(S[t] == {o for o in S[t - 1] if o[0] != t - 1}, f"Remark 3.2 step n={n} t={t}")
        for t in range(n + 1):
            dic = list(range(t)) if t <= s else list(range(t, n))
            check(len(dic) <= s, f"Remark 3.2 dictionary size n={n} t={t}")
            cells = {}
            for o in perms:
                cells.setdefault(tuple(m(i, o) for i in dic), set()).add(o)
            check(all(c <= S[t] or not (c & S[t]) for c in cells.values()),
                  f"Remark 3.2 union of cells n={n} t={t}")
    # the assignment in the parenthetical of Remark 3.2 (n >= 3): all variables 1
    for n in range(3, 7):
        lin, anti, trans, wide = lop_groups(n)
        a = {v: True for v in variables(n)}
        check(all(sat_clause(W, a) for W in wide), "all-ones satisfies every W_i")
        # tilde m_i = prod_{k != i} xbar_ik is 0 at all-ones
        check(all(any(a[(i, k)] for k in range(n) if k != i) for i in range(n)),
              "all-ones makes every tilde m_i zero")
        check(not all(sat_clause(C, a) for C in anti), "all-ones is not antisymmetric")
        # [1 < k] represented by x_k1: all literals of m_1 are 1 and W_1 holds
        check(all(a[(k, 0)] for k in range(1, n)) and sat_clause(wide[0], a),
              "all-ones satisfies W_1 and all literals of m_1 (x_k1 representation)")
    print("   ok" if not FAILURES else "   (failures above)")


# ---------------------------------------------------------------------------
# F. Proposition U: the refutation of Lemmas 5.1 and 5.2, executed rule by rule.
# PCR variables: ("x", i, j) and ("nx", i, j) (the twin). A term is a frozenset of PCR
# variables; a polynomial is a dict term -> nonzero coefficient.
# ---------------------------------------------------------------------------

class Field:
    def __init__(self, p):
        self.p = p

    def norm(self, c):
        return c % self.p if self.p else Fraction(c)

    def name(self):
        return f"F_{self.p}" if self.p else "Q"


def twin(v):
    return ("nx" if v[0] == "x" else "x", v[1], v[2])


def mono_of_clause(C):
    """mu(C) = prod of the twins of the literals of C. A clause literal is (i, j, positive)."""
    return frozenset(("nx", i, j) if pos else ("x", i, j) for (i, j, pos) in C)


class Config:
    def __init__(self, F, n):
        self.F = F
        self.n = n
        self.polys = {}       # name -> poly
        self.next = 0
        self.max_terms = 0
        self.ops = 0

    def terms(self):
        return len({t for p in self.polys.values() for t in p})

    def _record(self):
        self.ops += 1
        self.max_terms = max(self.max_terms, self.terms())

    def _add(self, poly):
        name = self.next
        self.next += 1
        self.polys[name] = poly
        self._record()
        return name

    def download_clause(self, C):
        # only clauses of OP_n may be downloaded
        clause = frozenset(C)
        lits = frozenset(((i, j), pos) for (i, j, pos) in C)
        assert lits in self.allowed, "download of a clause not in OP_n"
        return self._add({mono_of_clause(clause): self.F.norm(1)})

    def download_compl(self, v):
        x = ("x", v[1], v[2])
        return self._add({frozenset({x}): self.F.norm(1), frozenset({twin(x)}): self.F.norm(1),
                          frozenset(): self.F.norm(-1)})

    def mul(self, name, v):
        p = self.polys[name]
        q = {}
        for t, c in p.items():
            assert v not in t, "multiplication creating an exponent 2"
            q[t | {v}] = c
        return self._add(q)

    def lin(self, n1, a, n2, b):
        p, q = self.polys[n1], self.polys[n2]
        r = {}
        for t, c in p.items():
            r[t] = self.F.norm(r.get(t, 0) + a * c)
        for t, c in q.items():
            r[t] = self.F.norm(r.get(t, 0) + b * c)
        r = {t: c for t, c in r.items() if c != 0}
        return self._add(r)

    def delete(self, name):
        del self.polys[name]
        self._record()


def resolve(cfg, nP0, nQ0, var, initial):
    """Lemma 5.2. P0 = mu(C) xbar_var ... in the convention of mono_of_clause:
    P0 is the monomial of (C v x), Q0 that of (D v not x), var = ("x", i, j)."""
    (tP,) = cfg.polys[nP0].keys()
    (tQ,) = cfg.polys[nQ0].keys()
    x, nx = var, twin(var)
    assert nx in tP and x in tQ
    muC, muD = tP - {nx}, tQ - {x}
    L = muC | muD
    assert x not in L and nx not in L

    def extend(start, missing):
        cur = start
        for v in sorted(missing):
            nxt = cfg.mul(cur, v)
            if cur not in initial:
                cfg.delete(cur)
            cur = nxt
        return cur
    nP = extend(nP0, muD - muC)          # L * xbar
    nQ = extend(nQ0, muC - muD)          # L * x
    nA = cfg.download_compl(x)
    for v in sorted(L):
        nxt = cfg.mul(nA, v)
        cfg.delete(nA)
        nA = nxt
    nR1 = cfg.lin(nP, 1, nQ, 1)
    nR2 = cfg.lin(nR1, 1, nA, -1)
    assert cfg.polys[nR2] == {L: cfg.F.norm(1)}
    for nm in (nA, nR1, nP, nQ):
        if nm not in initial and nm in cfg.polys:
            cfg.delete(nm)
    return nR2


def run_prop_U(n, F):
    lin, anti, trans, wide = lop_groups(n)
    cfg = Config(F, n)
    cfg.allowed = set(anti) | set(trans) | set(wide)   # OP_n only
    # clause literal convention for downloads: (i, j, positive)

    def C(lits):
        return [(i, j, pos) for (i, j, pos) in lits]
    A = {}
    for i in range(n):
        A[i] = cfg.download_clause(C([(i, j, True) for j in range(n) if j != i]))
    for k in range(n - 1, 0, -1):          # stage k+1 in 1-based terms: element k is eliminated
        Akk = A[k]
        newA = {}
        for i in range(k):
            w = Akk
            for j in range(k):
                if j != i:
                    nd = cfg.download_clause(C([(i, k, False), (k, j, False), (i, j, True)]))
                else:
                    nd = cfg.download_clause(C([(i, k, False), (k, i, False)]))
                # resolve A_k(i) (contains x_ik) with the downloaded clause on x_ik
                initial = set(cfg.polys)
                d = resolve(cfg, A[i], nd, ("x", i, k), initial)
                cfg.delete(nd)
                # resolve w (contains x_kj) with d (contains xbar_kj) on x_kj
                initial = set(cfg.polys)
                nw = resolve(cfg, w, d, ("x", k, j), initial)
                if w != Akk:
                    cfg.delete(w)
                cfg.delete(d)
                w = nw
            cfg.delete(A[i])
            newA[i] = w
        cfg.delete(Akk)
        A = newA
    final = cfg.polys[A[0]]
    ok = final == {frozenset(): F.norm(1)}
    return ok, cfg.max_terms, cfg.ops


def check_prop_U():
    section("F. Proposition U (refutation of OP_n executed rule by rule)")
    ns = list(range(2, 13 if DEEP else 9))
    for F in (Field(2), Field(3), Field(0)):
        vals = []
        for n in ns:
            ok, mt, ops = run_prop_U(n, F)
            check(ok, f"{F.name()} n={n}: ends with the polynomial 1")
            check(mt <= n + 10, f"{F.name()} n={n}: term space {mt} <= n + 10")
            if n >= 4:
                check(mt == n + 10, f"{F.name()} n={n}: term space {mt} == n + 10 (Remark 5.3)")
            vals.append(mt)
        check(vals[:2] == [7, 12], f"{F.name()}: term space 7, 12 for n = 2, 3 (Remark 5.3)")
        print(f"   {F.name()}: term space for n = {ns[0]}..{ns[-1]}: {vals}")
    print("   ok" if not FAILURES else "   (failures above)")


# ---------------------------------------------------------------------------
# G. Arithmetic of the statements.
# ---------------------------------------------------------------------------

def check_arith():
    section("G. arithmetic of the statements")
    for c in (12, 8, 4):
        for n in range(2, 400):
            for s in range(0, 120):
                lhs = Fraction(s) > Fraction(n - 2, c)
                check(lhs == (n <= c * s + 1), f"s>(n-2)/{c} <=> n<=cs+1")
                check(lhs == (n < c * s + 2), f"s>(n-2)/{c} <=> n<cs+2 (Lean form)")
                if c == 4:
                    check(lhs == (s >= ceil(Fraction(n - 1, 4))), "integer form ceil((n-1)/4)")
    # Remark 3.1: first n with s >= 2 forced
    for c, first in ((12, 14), (8, 10), (4, 6)):
        n0 = min(n for n in range(2, 100) if not (n <= c * 1 + 1))
        check(n0 == first, f"Remark 3.1: constant {c} gives s >= 2 from n = {first}")
    # Remark 4.14: 4 = 2 + 2; the dynamics hypothesis n >= 4s+2 implies n >= 2s+|phi|+2 for |phi| <= 2s
    for s in range(0, 50):
        for phi in range(0, 2 * s + 1):
            check(4 * s + 2 >= 2 * s + phi + 2, "Corollary 4.13 arithmetic")
            check(12 * s + 2 >= 8 * s + 2 * phi + 2, "Theorem 4.8 arithmetic")
            check(8 * s + 2 >= 4 * s + 2 * phi + 2, "Corollary 4.10 arithmetic")
    print("   ok" if not FAILURES else "   (failures above)")


def main():
    rng = random.Random(20261208)
    check_arith()
    check_formulas()
    check_O1()
    check_O2(rng)
    check_compression(rng)
    check_ord_sequences()
    check_prop_U()
    if FAILURES:
        print(f"\nFAILED: {len(FAILURES)} check(s)")
        sys.exit(1)
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
