"""Checks the four graphs on eight vertices of Section 12 of the paper.
Linear programs in floating point only suggest the numbers. Every inequality is then checked with fractions.
Needs NumPy and SciPy. Usage: python four_graphs.py"""
import itertools
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

Q3 = '02 03 06 14 15 17 24 26 27 35 36 37 46 47 56 57'
CASES = {  # name: (edges, three times the marginals, upper bound for L_T, lower bound for L_G)
    'Q':  ('01 12 23 03 14 24 34 05 25 35 06 16 36 07 17 27', (1, 1, 2, 2, 2, 2, 1, 1), F(7, 3), F(8, 3)),
    'Q2': ('01 05 07 16 17 24 25 27 34 36 37 45 46 56 57 67', (1, 1, 2, 2, 2, 2, 2, 1), F(3), F(10, 3)),
    'Q3': (Q3, (1, 1, 1, 2, 1, 2, 1, 1), F(1), F(4, 3)),
    'Q4': (Q3 + ' 01', (1, 1, 1, 2, 1, 2, 1, 1), F(1), F(4, 3)),
}
for name, (edges, x3, lt, lg) in CASES.items():
    E = [(int(e[0]), int(e[1])) for e in edges.split()]
    x = [F(a, 3) for a in x3]
    pairs = lambda s: itertools.combinations(s, 2)
    T = [t for t in itertools.combinations(range(8), 3) if all(p in E for p in pairs(t))]
    assert not any(all(p in E for p in pairs(k)) for k in itertools.combinations(range(8), 4))  # no K4
    # a point of the relaxation with sum lt
    A = [[-1.0 if set(e) <= set(t) else 0.0 for e in E] for t in T]
    r = linprog([1] * len(E), A_ub=A, b_ub=[float(1 - sum(x[i] for i in t)) for t in T],
                bounds=[(float(max(0, x[i] + x[j] - 1)), float(min(x[i], x[j]))) for i, j in E], method='highs-ds')
    y = {e: F(v).limit_denominator(60) for e, v in zip(E, r.x)}
    assert all(max(0, x[i] + x[j] - 1) <= y[i, j] <= min(x[i], x[j]) for i, j in E)
    assert all(sum(y[p] for p in pairs(t)) >= sum(x[i] for i in t) - 1 for t in T)
    assert sum(y.values()) == lt
    # a linear lower bound for the number of edges inside every vertex set, with value lg at x
    S = list(itertools.product((0, 1), repeat=8))
    c = [sum(s[i] * s[j] for i, j in E) for s in S]
    g = linprog(c, A_eq=np.vstack([np.ones(256), np.array(S).T]), b_eq=[1.0] + [float(a) for a in x],
                bounds=(0, None), method='highs-ds')
    d = [F(v).limit_denominator(60) for v in g.eqlin.marginals]
    assert all(ci >= d[0] + sum(a * b for a, b in zip(d[1:], s)) for s, ci in zip(S, c))
    assert d[0] + sum(a * b for a, b in zip(d[1:], x)) == lg
    # on every induced subgraph an edge-disjoint triangle packing is as large as the least number of bad edges
    for U in range(256):
        e = [(i, j) for i, j in E if U >> i & 1 and U >> j & 1]
        bip = min(sum((s >> i ^ s >> j) & 1 == 0 for i, j in e) for s in range(128))
        t = [q for q in T if all(U >> i & 1 for i in q)]
        assert bip == 0 or any(len({p for q in C for p in pairs(q)}) == 3 * bip for C in itertools.combinations(t, bip))
    print(name, 'L_T <=', lt, ' L_G >=', lg, ' bip = packing number on all 256 induced subgraphs')
