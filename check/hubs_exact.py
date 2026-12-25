"""Exact checks for Theorems 4 and 5 and for the further graphs named in Section 8 of the paper.
Linear programs in floating point only suggest certificates. Every inequality is then checked with integers or fractions.
Needs NumPy and SciPy. Usage: python hubs_exact.py"""
from fractions import Fraction as F
from itertools import product
import numpy as np
from scipy.optimize import linprog

def feasible(x, y, edges, triangles, four=False):
    """McCormick, the triangle inequality of the paper and, if four is set, the other three for every triangle."""
    for i, j in edges:
        assert max(F(0), x[i] + x[j] - 1) <= y[i, j] <= min(x[i], x[j])
    for i, j, k in triangles:
        p, q, r = y[i, j], y[i, k], y[j, k]
        assert p + q + r >= x[i] + x[j] + x[k] - 1
        if four:
            assert p + q - r <= x[i] and p + r - q <= x[j] and q + r - p <= x[k]
    return sum(y[e] for e in edges)

def join(n, E, p):
    """H on 0..n-1 joined to the independent vertices n..n+p-1."""
    return E + [(i, n + k) for i in range(n) for k in range(p)], [(i, j, n + k) for i, j in E for k in range(p)]

def least(n, edges, weight):
    """min over all vertex sets S of e(S) - weight(S)."""
    S = (np.arange(1 << n)[:, None] >> np.arange(n)) & 1
    return int((sum(S[:, i] * S[:, j] for i, j in edges) - S @ np.array(weight)).min())

print('Theorem 4, necessity: D_m with m-1 hubs, all marginals 1/2')
for m in range(2, 7):
    c, d, n = [2 + i for i in range(m)], [2 + m + i for i in range(m)], 2 + 2 * m
    cd = [(c[i], d[j]) for i in range(m) for j in range(m) if j not in (i, (i + 1) % m)]
    E = [(0, 1)] + [(0, v) for v in c] + [(1, v) for v in d] + cd
    edges, tri = join(n, E, m - 1)
    x = [F(1, 2)] * (n + m - 1)
    y = {e: F(1, 2) if e in cd or (e[0] < 2 and e[1] >= n) else F(0) for e in edges}
    upper = feasible(x, y, edges, tri)
    assert upper == F(m * m - 2, 2)
    line = f'  m={m}: L_T <= {upper}'
    if n + m - 1 <= 19:
        w = [m, m] + [m - 1] * (2 * m) + [m + 1] * (m - 1)
        assert least(n + m - 1, edges, w) == -m * m
        lower = sum(F(v, 2) for v in w) - m * m
        assert lower == F(m * m - 1, 2)
        line += f', L_G >= {lower}'
    print(line)

print('Theorem 5: W with hubs of marginals 2/3 and 1/3')
E = [(0, 4), (1, 4), (1, 5), (0, 5), (0, 6), (2, 4), (1, 7), (3, 5)]
t = F(1, 3)
x = [t, 2 * t, t, 2 * t] * 2 + [2 * t, t]
edges, tri = join(8, E, 2)
y = {e: F(0) for e in edges}
for e in [(1, 5), (1, 7), (3, 5), (0, 8), (4, 8), (1, 8), (5, 8), (3, 8), (7, 8), (1, 9), (5, 9)]:
    y[e] = t
upper = feasible(x, y, edges, tri, four=True)
w = [2, 3, 1, 2] * 2 + [5, 3]
low = least(10, edges, w)
lower = sum(a * b for a, b in zip(w, x)) + low
assert (upper, low, lower) == (F(11, 3), -9, 4)
print(f'  L_T <= {upper}, also with all four triangle inequalities; L_G >= {lower}')

print('No decreasing sequence of minimizers for c = 0, 1, 2 (two hubs)')
LADDER = [(10, [(0, 1), (2, 3), (4, 5), (6, 7), (0, 2), (2, 4), (4, 6), (1, 3), (3, 5), (5, 7), (0, 8), (6, 9)], [2, 1, 3, 2, 3, 2, 2, 1, 1, 1]),
          (10, [(0, 1), (2, 3), (4, 5), (6, 7), (0, 2), (2, 4), (4, 6), (1, 3), (3, 5), (5, 7), (0, 8), (7, 9)], [3, 3, 2, 3, 2, 3, 1, 2, 2, 1])]
G = {'W': (8, [(0, 1), (1, 2), (1, 3), (0, 4), (2, 5), (0, 6), (2, 6), (6, 7)], [2, 2, 3, 1, 1, 2, 3, 2]),
     'K_{2,3} with four leaves': (9, [(0, 1), (1, 2), (1, 3), (1, 4), (0, 5), (2, 6), (3, 7), (0, 8), (2, 8), (3, 8)], [2, 2, 2, 3, 1, 1, 1, 2, 3]),
     'two 4-cycles with three leaves': (9, [(0, 1), (1, 2), (1, 3), (0, 4), (4, 5), (4, 6), (2, 7), (0, 8), (2, 8), (5, 8)], [3, 3, 2, 2, 2, 1, 1, 1, 2])}
G.update({f'three 4-cycles in a row, form {i + 1}': v for i, v in enumerate(LADDER)})
for name, (n, E, nu) in G.items():
    m, w = len(E), len(E) + n
    phi = [-least(n, E, [v - c for v in nu]) for c in range(3)]
    A, b = [], []
    for c in range(3):
        for i in range(n):
            r = [0] * (3 * w)
            for e, ends in enumerate(E):
                if i in ends: r[c * w + e] = 1
            r[c * w + m + i] = 1; A.append(r); b.append(nu[i] - c)
        for e in range(m):
            r = [0] * (3 * w); r[c * w + e] = -1; A.append(r); b.append(-1)
    for c in range(2):
        for e in range(m):
            r = [0] * (3 * w); r[c * w + e] = 1; r[(c + 1) * w + e] = -1; A.append(r); b.append(0)
    s = linprog(-np.array(b, float), A_ub=np.array(A, float).T, b_ub=np.ones(3 * w), bounds=(0, None), method='highs-ds')
    z = [F(float(v)).limit_denominator(12) for v in s.x]
    assert min(z) >= 0 and all(sum(z[i] * A[i][j] for i in range(len(A)) if A[i][j]) <= 1 for j in range(3 * w))
    cost = sum(p * q for p, q in zip(z, b))
    assert cost > sum(phi)
    print(f'  {name}: n={n}, least values {phi} with sum {sum(phi)}, every decreasing sequence costs at least {cost}')
print('all checks passed')
