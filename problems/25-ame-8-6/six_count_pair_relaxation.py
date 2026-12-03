"""Numerical feasibility screen for two disjoint marked pairs."""

from six_count import transform, tensor, polynomial
from itertools import product
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from split_purity import inventories
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


# Each ordered argument i, j specifies none, trits, bits, or both for an
# entire marked pair. t counts these same choices on the four other sites.
def key(t, i, j):
    return min((t, min(i, j), max(i, j)), (t[::-1], 3 - max(i, j), 3 - min(i, j)))


def dims(t, i, j):
    a, b, c, d = t
    return 2 ** (c + d + 2 * (i // 2 + j // 2)) * 3 ** (b + d + 2 * (i % 2 + j % 2))


def fixed(t, i, j):
    vals = set()
    for u, I, J in ((t, i, j), (t[::-1], 3 - i, 3 - j)):
        a, b, c, d = u
        for x, y in ((I, J), (J, I)):
            if b + c + d + 2 * (bool(x) + bool(y)) <= 4:
                vals.add(F(1, dims(u, x, y)))
            if c == 4 and x == y == 2:
                vals.add(F(1, 16))
            if c == 4 and x == 2 and y == 0:
                vals.add(F(1, 16))
            if x == 0 and y % 2 and b + d == 4 and d + 2 * (y // 2) != 3:
                k = d + 2 * (y // 2)
                vals.add(F(1, 36 * 2 ** min(k, 6 - k)))
            if x == 1 and y in (0, 2) and c == 4:
                vals.add(F(1, 36 * (4 if y == 0 else 1)))
            if x in (0, 1) and y == 0 and a + c == 4:
                vals.add(F(1, dims(u, x, y)))
    assert len(vals) <= 1, (t, i, j, vals)
    return next(iter(vals), None)


ts = list(inventories(4))
ks = sorted({key(t, i, j) for t, i, j in product(ts, range(4), range(4))})
fx = {k: fixed(*k) for k in ks}
free = [k for k in ks if fx[k] is None]
idx = {k: i for i, k in enumerate(free)}


@lru_cache(None)
def tr(m, D):
    return tensor(transform(m[0], D[0]), transform(m[1], D[1]))


def sectors(m):
    return [
        i
        for i in range(4)
        if not ("n" in m and (m[0] == "n" and i // 2 or m[1] == "n" and i % 2))
    ]


def modes():
    # First T, then the omitted pair X, then the other marked pair Y.
    for a in "spx":
        yield a * 2, a * 2, a * 2
    for a, b in [("s", "p"), ("p", "s")]:
        yield a + b, "nn", a + b
    # After removing the TY trits the three blocks B_TY, B_X and T_X
    # are fully separable, so sectors can be transposed independently.
    for a, b, c in product("sp", repeat=3):
        yield a + "n", b + c, a + "n"
    # The Cartesian decomposition separates the three global bit blocks.
    for a, b, c in product("sp", repeat=3):
        yield a + "n", b + "n", c + "n"


def row(t, i, j, m, n, o):
    p = polynomial(t, tr(m, (2, 3)))
    v = Counter()
    for u, z in p.items():
        for x, c in enumerate(tr(n, (4, 9))[i]):
            for y, d in enumerate(tr(o, (4, 9))[j]):
                if c * d:
                    v[key(u, x, y)] += z * c * d
    return v


A = []
B = []
for m, n, o in modes():
    for t, i, j in product(ts, sectors(n), sectors(o)):
        if any(k and z not in sectors(m) for z, k in enumerate(t)):
            continue
        r = row(t, i, j, m, n, o)
        v = np.zeros(len(free))
        c = F(0)
        for k, z in r.items():
            if k in idx:
                v[idx[k]] = z
            else:
                c += z * fx[k]
        h = max(abs(v))
        if h == 0:
            assert c >= 0
            continue
        A.append(-v / h)
        B.append(float(c / h))
A = csr_matrix(A)
B = np.array(B)
res = linprog(np.zeros(len(free)), A_ub=A, b_ub=B, bounds=(0, 1))
print(A.shape, res.message, flush=True)
