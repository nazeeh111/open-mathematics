"""Independent exact Q(phi) enumeration; phi**2=phi+1. No external packages."""

from fractions import Fraction as F
from itertools import combinations
from collections import Counter


class Q:
    def __init__(self, a=0, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, o):
        o = cv(o)
        return Q(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, o):
        return self + -cv(o)

    def __rsub__(self, o):
        return cv(o) + -self

    def __mul__(self, o):
        o = cv(o)
        return Q(
            self.a * o.a + self.b * o.b, self.a * o.b + self.b * o.a + self.b * o.b
        )

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = cv(o)
        den = o.a * o.a + o.a * o.b - o.b * o.b
        if not den:
            raise ZeroDivisionError
        return self * Q((o.a + o.b) / den, -o.b / den)

    def __eq__(self, o):
        o = cv(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def __repr__(self):
        return f"({self.a}+{self.b}phi)"


def cv(x):
    return x if isinstance(x, Q) else Q(x)


def add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def mul(c, p):
    return (c * p[0], c * p[1])


def det(p, q):
    return p[0] * q[1] - p[1] * q[0]


def intersection(p, u, q, v):
    d = det(u, v)
    if d == 0:
        return None
    return add(p, mul(det(sub(q, p), v) / d, u))


Z, O, T = Q(), Q(1), Q(0, 1)
D = [(O, Z), (Z, O), (O, O), (O, 1 - T), (O, -T)]


def permitted(p, q):
    return p != q and any(det(sub(q, p), d) == 0 for d in D)


def common(p, q):
    return {
        x
        for u in D
        for v in D
        if (x := intersection(p, u, q, v)) is not None and x != p and x != q
    }


a, b = (Z, Z), (O, Z)
# In a proper drawing, a middle vertex cannot be collinear with a,b:
# the triangle a,b,m would put one vertex on its opposite edge.
M = common(a, b)
assert len(M) == 12
# All 10 chords of an affine regular pentagon give exactly this palette.
P = [(Z, Z), (O, Z), (O, O), (Z, T), (1 - T, O)]
assert all(permitted(p, q) for p, q in combinations(P, 2))
counts = Counter()
witnesses = []
for mids in combinations(sorted(M, key=repr), 3):
    counts["middle triples"] += 1
    # A proper outer vertex cannot be collinear with all three middle neighbors.
    # Thus at least one of the THREE pairs gives nonparallel pencil lines.
    # Taking their union explicitly handles coincident lines for other pairs.
    C = {
        x
        for i, j in combinations(range(3), 2)
        for x in common(mids[i], mids[j])
        if x not in (a, b, *mids) and all(permitted(x, m) for m in mids)
    }
    counts["triples with candidate outer vertex"] += bool(C)
    counts["candidate outer vertices total"] += len(C)
    counts["triples with at least two candidates"] += len(C) >= 2
    for p, q in combinations(C, 2):
        counts["outer vertex pairs"] += 1
        if permitted(p, q):
            counts["pairs with allowed 56 slope"] += 1
            witnesses.append((mids, p, q))
print(dict(counts))
print(
    "middle positions:", len(M), "fully direction-compatible witnesses:", len(witnesses)
)


def sign(x):
    # 2*x = A+B*sqrt(5); decide signs using exact rational squares.
    A, B = 2 * x.a + x.b, x.b
    if not B:
        return (A > 0) - (A < 0)
    if not A:
        return (B > 0) - (B < 0)
    if (A > 0) == (B > 0):
        return (A > 0) - (A < 0)
    gap = A * A - 5 * B * B
    return ((A > 0) - (A < 0)) * ((gap > 0) - (gap < 0))


def blocked(p, q, r):
    u, v = sub(p, r), sub(q, r)
    return det(u, v) == 0 and sign(u[0] * v[0] + u[1] * v[1]) <= 0


proper = []
bad = Counter()
for mids, p, q in witnesses:
    V = [a, b, *mids, p, q]
    E = [(0, 1), (5, 6)] + [(i, j) for i in (0, 1, 5, 6) for j in (2, 3, 4)]
    violations = [
        (i, j, k)
        for i, j in E
        for k in range(7)
        if k not in (i, j) and blocked(V[i], V[j], V[k])
    ]
    if not violations:
        proper.append(V)
    else:
        bad["invalid vertex-on-edge drawings"] += 1
print(dict(bad), "proper witnesses:", len(proper))
assert not proper
