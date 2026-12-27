"""Independent F5 arithmetic for Prop. 7 and Lemma 8. Python stdlib only."""

from collections import defaultdict
from functools import cache
from itertools import combinations, product
from math import comb, prod


def rank(rows):
    pivots = {}
    for row in rows:
        row = [x % 5 for x in row]
        for j, x in enumerate(row):
            if x:
                if j not in pivots:
                    pivots[j] = [a * pow(x, -1, 5) % 5 for a in row]
                    break
                row[:] = [(a - x * b) % 5 for a, b in zip(row, pivots[j])]
    return len(pivots)


def directions(d):
    return [v for v in product(range(5), repeat=d) if next((x for x in v if x), 0) == 1]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % 5


def parameters():
    # F5 coefficients indexed by t-exponent, including terms killed by s^4,t^4.
    both = [[int(i == j) for j in range(6)] for i in (0, 1, 4, 5)]
    both += [
        [comb(4, j - k) if 0 <= j - k <= 4 else 0 for j in range(6)] for k in range(2)
    ]
    assert rank(both) == 5 and rank(both + [[0, 0, 1, 0, 0, 0]]) == 6
    assert rank(both + [[0, 0, 1, -1, 0, 0]]) == 5
    for f in product(range(5), repeat=6):

        def ev(z, f=f):
            return sum(a * z**j for j, a in enumerate(f))

        assert (f[2] + f[3] + sum((z * z + z) * ev(z) for z in [1, 2, 3])) % 5 == 0
    print("B5 dimension 1; quintics checked:", 5**6)
    # Multiplication by ell from successive homogeneous pieces of A0.
    A = list(product(range(4), repeat=3))
    ann = []
    for m in range(10):
        source = [v for v in A if sum(v) == m]
        target = [v for v in A if sum(v) == m + 1]
        matrix = [
            [int(all(x <= y for x, y in zip(v, w))) for w in target] for v in source
        ]
        ann.append(len(source) - rank(matrix))
    assert ann == [0, 0, 0, 0, 1, 2, 4, 3, 2, 1]
    print("ann(ell) dimensions:", ann)
    # Relative derivative of F. Formal symbols record u and v powers,
    # which exterior factor (da or db), and the two eta indices.
    falling = [1, 3, 1, 1]
    coeff = defaultdict(int)
    for c, d in product(range(4), repeat=2):
        if c + d > 4:
            continue
        n = falling[c] * falling[d]
        if c < 3:
            coeff[2 - c, 3 - d, "a", c, d] += n * (3 - c)
        if d < 3:
            coeff[3 - c, 2 - d, "b", c, d] += n * (3 - d)
        if c:
            coeff[3 - c, 3 - d, "a", c - 1, d] -= n
        if d:
            coeff[3 - c, 3 - d, "b", c, d - 1] -= n
    assert {k: v % 5 for k, v in coeff.items() if v % 5} == {
        (1, 0, "a", 1, 3): 1,
        (1, 0, "b", 2, 2): 1,
        (0, 1, "a", 2, 2): 1,
        (0, 1, "b", 3, 1): 1,
    }
    print("formal relative derivative = u O23 + v O32")


def transfer():
    # For K = F5^3, transverse coordinate fixed to 1, compare all lifts of G
    # over all ordered pairs of distinct outside labels. Inside labels cancel.
    total = 0
    for normal in directions(3):
        ns = [dot(normal, a) for a in product(range(5), repeat=3)]
        for i, av in enumerate(ns):
            for j, bv in enumerate(ns):
                if i == j:
                    continue
                least = min(
                    int((av + c) % 5 != 0) + int((bv + c) % 5 != 0) for c in range(5)
                )
                assert least == int(av != bv)
                total += 1
    print("hyperplane families checked:", total, "extensions:", 5 * total)


# Exterior polynomial forms in X0,...,X4, with u,s,t coefficients. Symbols
# are kept untruncated through interpolation, then reduced on entering A0.
SLOT = range(5)
ZERO = (0,) * 5
PARAM = (0,) * 3


def unit(n, i):
    return tuple(int(j == i) for j in range(n))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


@cache
def wedge(m, n):
    if m & n:
        return 0
    return (-1) ** sum((n & ((1 << j) - 1)).bit_count() for j in SLOT if m & (1 << j))


class Form(dict):
    def __init__(self, raw=()):
        super().__init__((k, v % 5) for k, v in dict(raw).items() if v % 5)

    def __add__(a, b):
        out = defaultdict(int, a)
        for k, v in b.items():
            out[k] += v
        return Form(out)

    def __neg__(a):
        return Form((k, -v) for k, v in a.items())

    def __sub__(a, b):
        return a + (-b)

    def __mul__(a, b):
        if isinstance(b, int):
            return Form((k, x * b) for k, x in a.items())
        out = defaultdict(int)
        for (A, m, P), x in a.items():
            for (B, n, Q), y in b.items():
                z = wedge(m, n)
                if z:
                    out[add(A, B), m | n, add(P, Q)] += x * y * z
        return Form(out)

    __rmul__ = __mul__

    def __pow__(a, d):
        assert d >= 0
        return prod([a] * d, start=one)

    def D(a):
        out = defaultdict(int)
        for (A, m, P), x in a.items():
            for j, d in enumerate(A):
                if d and not m & (1 << j):
                    B = A[:j] + (d - 1,) + A[j + 1 :]
                    out[B, m | (1 << j), P] += x * d * wedge(1 << j, m)
        return Form(out)

    def ev(a, z):
        out = defaultdict(int)
        for (A, m, P), x in a.items():
            assert P[0] == 0
            out[A, m, PARAM] += x * z ** P[2]
        return Form(out)

    def trunc(a):
        return Form((k, v) for k, v in a.items() if max(k[2]) <= 3)

    def piece(a, d):
        return Form((k, v) for k, v in a.items() if sum(k[2]) == d)

    def convert(a, labels):
        out = Form()
        for (A, m, P), v in a.trunc().items():
            out += Form({(A, m, PARAM): v}) * factors(P, labels)
        return out

    def grade(a, j, w, par):
        assert a and all(
            m.bit_count() == j and sum(A) + j == w and sum(P) == par for A, m, P in a
        )


def variable(A=ZERO, m=0, P=PARAM):
    return Form({(A, m, P): 1})


one = variable()
x, X, Y, Z, T = [variable(A=unit(5, i)) for i in SLOT]
dx, dX, dY, dZ, dT = [variable(m=1 << i) for i in SLOT]
u, s, t = [variable(P=unit(3, i)) for i in range(3)]
ell = u + s + t


def factors(P, labels):
    return prod(([1, 3, 1, 1][e] * L ** (3 - e) for L, e in zip(labels, P)), start=one)


def vector(linear):
    return tuple(linear.get((unit(5, i), 0, PARAM), 0) for i in SLOT)


@cache
def terms(A, n, limit):
    # Substitute X -> X + z*n. Keep terms of z-degree at least limit. In
    # characteristic 5, formal coefficients are essential (not point evaluation).
    out = []
    ranges = [range(min(d, sum(A) - limit) + 1) if h else [d] for d, h in zip(A, n)]
    for B in product(*ranges):
        k = sum(A) - sum(B)
        if k < limit:
            continue
        v = prod(comb(a, b) * h ** (a - b) for a, b, h in zip(A, B, n)) % 5
        if v:
            out.append((k, B, v))
    return out


def bounds(f, labels, ambient=False, new=False):
    # All hyperplanes in H or V, checking every exterior and parameter coefficient.
    cols = [vector(L) for L in labels]
    if not ambient:
        assert all(A[0] == 0 and not m & 1 for A, m, P in f)
    maxd = max(sum(A) for A, m, P in f)
    for a in directions(5 if ambient else 4):
        n = a if ambient else (0,) + a
        limit = 3 * sum(dot(n, L) != 0 for L in cols)
        if new and not any(n[1:]):
            limit += 1  # allowed only at H
        if limit > maxd:
            continue
        out = defaultdict(int)
        for (A, m, P), value in f.items():
            for k, B, c in terms(A, n, limit):
                out[k, B, m, P] += c * value
        assert all(v % 5 == 0 for v in out.values()), (n, limit)


def chain():
    # Check on each parameter monomial, also in linearly dependent cases.
    total = 0
    for p, q in [(X, Y), (X, -X), (Form(), Y), (X, X), (Form(), Form())]:
        labels = (x, x + p, x + q)
        twist = ell * dx + s * p.D() + t * q.D()
        for e in product(range(4), repeat=3):
            g = variable(P=e) * (X * Z * dT + Y * T * dx * dZ)
            assert g.convert(labels).D() == (g.D() + twist * g).convert(labels)
            total += 1
    print("conversion chain identity checked on", total, "inputs")


def worked_example():
    # H rank four. Every four members of this six-label list are independent,
    # so T_L=0, d=2 and degree <=8 is unrestricted. Set i=2,W=5.
    U = X + Y + Z + T
    V = X + 2 * Y + 3 * Z + 4 * T
    L = [X, Y, Z, T, U, V]
    assert all(rank(map(vector, subset)) == 4 for subset in combinations(L, 4))
    labels = (x, x + X, x + Y)
    E = L + list(labels)
    tau = s * dX + t * dY
    beta = Z**4 * dT
    omega = Z**4 * dZ
    P = X + 2 * Y
    alpha = beta.D()
    zeta = -2 * P * omega
    f = [(X + z * Y).D() * (beta + (omega if z == 2 else Form())) for z in [1, 2, 3]]
    delta = f[0] - 2 * f[1] + f[2]
    assert delta and delta == zeta.D() and not delta.D()
    f[0] -= delta
    f2 = [-(X + Y).D() * zeta, Form(), Form()]
    assert f2[0] and f[0] - 2 * f[1] + f[2] == Form()
    R = (t - s) * (t - 2 * s) * (t - 3 * s)
    K = X * Y * Z**3 * T**3 * dT
    theta = [
        alpha,
        tau * beta + (3 * s - t) * P.D() * omega,
        (3 * s - t) * tau * P * omega + (t - s) * (t - 3 * s) * P.D() * P * omega,
        3 * R * dY * P**2 * omega,
        s * R * (K.D() - dY * P**3 * omega),
    ]
    for m, g in enumerate(theta):
        g.grade(2, 5 + m, m)
        bounds(g, L)
        if m:
            assert g.D() == -tau * theta[m - 1]
        for z in [1, 2, 3]:
            assert g.ev(z) == [alpha, f[z - 1], f2[z - 1], Form(), Form()][m]
    print("nonzero Delta, second correction, and full theta recursion OK")
    nabla = lambda f: (f.D() + tau * f).trunc()
    a = sum(theta, Form()).trunc()
    sigma = s**2 * t**3 - s**3 * t**2
    F = (dX - dY) * K.D() - dX * dY * P**3 * omega
    assert nabla(a) and nabla(a) == sigma * F
    # Use the same theta on K=H as the smaller polynomial data for (4).
    # The new transverse direction is x. The pair of outside labels is y,z.
    y, z = labels[1:]
    h = X - Y
    rel = (u**3 * a).convert(labels)
    rel.grade(2, 11, 0)
    leading_rel = y**3 * z**3 * alpha
    projection = Form((key, val) for key, val in rel.D().items() if not key[1] & 1)
    assert projection and projection == h * F
    # F = dh wedge a closed form. 1/2 = 3 and 1/3 = 2 in F5.
    rho = 3 * h**2 * (K.D() - 2 * P.D() * P**3 * omega)
    assert rho.D() == projection
    bounds(rho, L + [h])
    outer = L + [y, z]
    bounds(rel - leading_rel - rho, outer, ambient=True)
    bounds(leading_rel - (y**3 * z**3 * beta).D(), outer, ambient=True)
    rep = (rel - rho).D()
    assert rep and not dx * rep
    rep.grade(3, 11, 0)
    bounds(rep, outer, ambient=True)
    print("nonzero relative obstruction, correction, and dx-killed representative OK")
    # Find one preimage of sigma by Gaussian elimination, no inverse for ell.
    piv = {}
    for e in product(range(4), repeat=3):
        if sum(e) != 4:
            continue
        v = variable(P=e)
        w = (ell * v).trunc()
        while w:
            key = min(w)
            if key not in piv:
                c = pow(w[key], -1, 5)
                piv[key] = (c * w, c * v)
                break
            x0, y0 = piv[key]
            v -= w[key] * y0
            w -= w[key] * x0
    rem, pre = sigma, Form()
    while rem:
        key = min(rem)
        x0, y0 = piv[key]
        pre += rem[key] * y0
        rem -= rem[key] * x0
    assert len(piv) == 11 and (ell * pre).trunc() == sigma
    b = pre * F
    b.grade(3, 10, 4)
    residual = nabla(b)
    assert residual and not residual.piece(4)
    # Choose different primitives via nonzero closed terms to exercise
    # every correction and a nontrivial gamma. V_m has scalar degree m+4.
    last = None
    for m in range(5, 9):
        assert residual and not (ell * residual).trunc()
        assert residual == residual.piece(m) and not residual.D()
        Rm = (ell**4 * [u, u**2, u**2 * s, u**2 * s**2][m - 5]).trunc()
        Vm = (
            X * Y * Z * T**2 * U**2 * V**2 * [one, Z, Y * Z, X * Y * Z][m - 5] * dZ * dT
        )
        assert Rm and not (ell * Rm).trunc()
        step = (s + t) * pre * dX * dY * K if m == 5 else tau * last
        step = (step + Rm * Vm.D()).trunc()
        step.grade(3, 6 + m, m)
        assert step.D() == -residual and not (ell * step).trunc()
        bounds(step, L)
        b += step
        last = Rm * Vm
        residual = nabla(b)
    assert (ell * b).trunc() == nabla(a)
    bounds(b, L)
    residual.grade(4, 15, 9)
    gamma = residual.convert(labels)
    psi = -(tau * last).convert(labels)
    assert gamma and not gamma.D() and psi.D() == gamma
    bounds(gamma, L)
    bounds(psi, L + [X])
    bounds(psi, E, ambient=True)
    lift = (dx * a + b).convert(labels)
    assert lift.D() == gamma
    closed = lift - psi
    closed.grade(3, 15, 0)
    assert not closed.D()
    leading = x**3 * (x + X) ** 3 * (x + Y) ** 3 * dx * alpha
    bounds(closed, E, ambient=True, new=True)
    bounds(closed - leading, E, ambient=True)
    assert Form((k, v) for k, v in closed.items() if k[0][0] >= 9) == x**9 * dx * alpha
    print(
        "rank-four example: nonzero residual degrees 5..9; gamma terms",
        len(gamma),
        "; closed lift terms",
        len(closed),
    )
    print("all hyperplane bounds and x^9 dx alpha leading coefficient OK")


if __name__ == "__main__":
    parameters()
    transfer()
    chain()
    worked_example()
