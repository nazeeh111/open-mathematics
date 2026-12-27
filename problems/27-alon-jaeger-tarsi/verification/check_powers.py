"""Test truncated products, swapped bases, Frobenius and the sharp threshold."""

from itertools import combinations, product
from math import factorial
from random import Random

rng = Random(98903)


class Field:
    """Base-p digits are coefficients in the quotient by a monic modulus."""

    def __init__(self, p, mod):
        a, q = len(mod), p ** len(mod)
        self.q, self.p, self.b = q, p, q // p
        elements = range(q)
        digits = [[x // p**i % p for i in range(a)] for x in elements]

        def pack(v):
            return sum((c % p) * p**i for i, c in enumerate(v))

        def mul(x, y):
            v = [0] * (2 * a - 1)
            for i, u in enumerate(x):
                for j, w in enumerate(y):
                    v[i + j] += u * w
            for i in reversed(range(a, 2 * a - 1)):
                for j, c in enumerate(mod):
                    v[i - a + j] -= v[i] * c
            return pack(v[:a])

        self.add = [
            [pack([u + v for u, v in zip(x, y)]) for x in digits] for y in digits
        ]
        self.neg = [r.index(0) for r in self.add]
        self.mul = [[mul(x, y) for x in digits] for y in digits]
        self.inv = [0] + [r.index(1) for r in self.mul[1:]]
        self.powers = []
        for x in elements:
            row = [1]
            for _ in elements:
                row.append(self.mul[x][row[-1]])
            assert row[q] == x
            self.powers.append(row)
        assert {row[self.b] for row in self.powers} == set(elements)


def add_term(f, poly, key, value):
    c = f.add[poly.get(key, 0)][value]
    if c:
        poly[key] = c
    else:
        poly.pop(key, None)


def rank(f, vectors, cap=None):
    """Incremental sparse elimination over the whole field."""
    pivots = {}
    for row in vectors:
        while row:
            j = min(row)
            if j not in pivots:
                scale = f.mul[f.inv[row[j]]]
                pivots[j] = {k: scale[v] for k, v in row.items()}
                break
            scale = f.mul[f.neg[row[j]]]
            for k, v in pivots[j].items():
                add_term(f, row, k, scale[v])
        if cap is not None and len(pivots) == cap:
            break
    return len(pivots)


def forms(f, n):
    """One representative of each projective class, including coordinate forms."""
    return [
        (0,) * i + (1,) + suffix
        for i in range(n)
        for suffix in product(range(f.q), repeat=n - i - 1)
    ]


def binary_checks(f):
    q = f.q
    all_forms = forms(f, 2)
    ntests = 0
    failures_at_next = 0
    for (a, b), (c, d) in combinations(all_forms, 2):
        # XY times (aX+bY)(cX+dY) in order of increasing X exponent.
        coeff = (f.mul[b][d], f.add[f.mul[a][d]][f.mul[b][c]], f.mul[a][c])
        for deg in (q - 4, q - 3):
            total = deg + 4
            vectors = (
                {
                    i + j: v
                    for j, v in enumerate(coeff, 1)
                    if v and max(i + j, total - i - j) < q
                }
                for i in range(deg + 1)
            )
            defect = deg + 1 - rank(f, vectors)
            assert defect == int(deg == q - 3 and all((a, b, c, d))), (
                q,
                a,
                b,
                c,
                d,
                deg,
                defect,
            )
            failures_at_next += defect
        ntests += 1
    # Directly multiply the q+1 linear factors, without truncation.
    prod = {0: 1}  # implicit first factor y
    for s in range(q):
        out = {}
        for i, v in prod.items():
            add_term(f, out, i + 1, v)
            add_term(f, out, i, f.mul[v][f.neg[s]])
        prod = out
    assert prod == {q: 1, 1: f.neg[1]}
    print(
        f"F{q} binary: {ntests} projective pairs injective at q-4, "
        f"{failures_at_next} kernels of dimension one at q-3, pencil identity verified."
    )


def affine_checks(f):
    q, d = f.q, f.q - 4
    mons = [(i, k - i) for k in range(d + 1) for i in range(k + 1)]
    ev = {
        (x, y): {
            j: f.mul[f.powers[x][u]][f.powers[y][v]] for j, (u, v) in enumerate(mons)
        }
        for x, y in product(range(1, q), repeat=2)
    }
    tests = 0

    def value(form, x, y):
        return f.add[f.mul[form[0]][x]][f.mul[form[1]][y]]

    for m, n in combinations(forms(f, 2), 2):
        rows = [(value(m, x, y), value(n, x, y), row) for (x, y), row in ev.items()]
        for v, w in product(range(q), repeat=2):
            vectors = (row.copy() for a, b, row in rows if a != v and b != w)
            assert rank(f, vectors, len(mons)) == len(mons), (q, m, n, v, w)
            tests += 1
    print(
        f"F{q} affine: {tests} normalized pairs and shifts, evaluation rank {len(mons)} throughout."
    )


def compose(n, total):
    if n == 1:
        yield (total,)
    else:
        for i in range(total + 1):
            for tail in compose(n - 1, total - i):
                yield (i,) + tail


def expand(f, matrix, exps, cap):
    """Multiply powers of row forms one linear factor at a time, truncating each variable."""
    n = len(matrix)
    terms = {(0,) * n: 1}
    for row, e in zip(matrix, exps):
        for _ in range(e):
            out = {}
            for a, c in terms.items():
                for j, v in enumerate(row):
                    if v and a[j] + 1 < cap:
                        add_term(f, out, a[:j] + (a[j] + 1,) + a[j + 1 :], f.mul[c][v])
            terms = out
    return terms


def independent(f, rows):
    return rank(f, ({j: c for j, c in enumerate(row) if c} for row in rows)) == len(
        rows
    )


def ternary_checks(f):
    q = f.q
    monomials = list(compose(3, q - 4))
    tested = 0
    if q == 4:
        bases = combinations(forms(f, 3), 3)
    else:
        bases = [
            tuple(tuple(rng.randrange(q) for _ in range(3)) for _ in range(3))
            for _ in range(20)
        ]
    for mat in bases:
        if not independent(f, mat):
            continue
        yprod = expand(f, mat, (1, 1, 1), q)

        def vectors(yprod=yprod):
            for x, y, z in monomials:
                yield {
                    (a + 1 + x, b + 1 + y, c + 1 + z): v
                    for (a, b, c), v in yprod.items()
                    if max(a + 1 + x, b + 1 + y, c + 1 + z) < q
                }

        assert rank(f, vectors()) == len(monomials), (q, mat)
        tested += 1
    if q == 4:
        assert tested == 1120
    print(f"F{q} ternary: {tested} bases, degree q-4 rank {len(monomials)} throughout.")


def graded_checks(f):
    q, b, p = f.q, f.b, f.p
    # Use a coefficient outside the prime field, and a non-diagonal basis.
    matrix = ((1, p), (1, 1))
    twisted = tuple(tuple(f.powers[c][b] for c in r) for r in matrix)
    assert matrix != twisted and independent(f, matrix) and independent(f, twisted)
    mismatch_without_twist = count = 0
    for ij in product(range(q), repeat=2):
        lo = tuple(i % b for i in ij)
        hi = tuple(i // b for i in ij)
        direct = expand(f, matrix, ij, q)
        order = min(u // b + v // b for u, v in direct)
        assert order == sum(hi)
        symbol = {
            (u % b, v % b, u // b, v // b): c
            for (u, v), c in direct.items()
            if u // b + v // b == order
        }
        low = expand(f, matrix, lo, b)

        def candidate(high_basis, hi=hi, low=low):
            high = expand(f, high_basis, hi, p)
            return {i + j: f.mul[u][v] for i, u in low.items() for j, v in high.items()}

        assert symbol == candidate(twisted)
        mismatch_without_twist += int(symbol != candidate(matrix))
        count += 1
    assert mismatch_without_twist
    print(
        f"F{q} symbols: {count} match, {mismatch_without_twist} disagree if twist omitted."
    )


def derivative(f, poly, direction, iterations):
    for _ in range(iterations):
        out = {}
        for e, c in poly.items():
            for i, k in enumerate(e):
                if k:
                    add_term(
                        f,
                        out,
                        e[:i] + (k - 1,) + e[i + 1 :],
                        f.mul[f.mul[c][k]][direction[i]],
                    )
        poly = out
    return poly


def derivative_checks(f):
    p, q = f.p, f.q
    n = 5

    def exponent(i, r, j=None):
        return tuple(r * int(k == i) + int(k == j) for k in range(n))

    for _ in range(10):
        direction = tuple(rng.randrange(1, q) for _ in range(n - 1)) + (1,)
        basis = tuple(
            tuple(int(i == j) for j in range(n - 1)) + (f.neg[direction[i]],)
            for i in range(n - 1)
        ) + ((0,) * (n - 1) + (1,),)
        for t, h, steps in [(2, p - 1, p - 2)] + ([(4, p, p - 3)] if p >= 5 else []):
            if t <= h:
                wprod = expand(f, basis, (1,) * t + (0,) * (n - 1 - t) + (h - t,), p)
                assert wprod and not derivative(f, wprod, direction, steps)
            pairs = (
                [(i, None) for i in range(n)]
                if h == p - 1
                else [(i, j) for i in range(n) for j in range(n) if i != j]
            )
            zsum = {exponent(i, p - 1, j): rng.randrange(1, q) for i, j in pairs}
            result = derivative(f, zsum, direction, steps)
            for i, j in pairs:
                factor = factorial(p - 1) // factorial(p - 1 - steps) % p
                expected = f.mul[f.mul[zsum[exponent(i, p - 1, j)]][factor]][
                    f.powers[direction[i]][steps]
                ]
                assert result[exponent(i, p - 1 - steps, j)] == expected
    print(
        f"F{q} derivatives: 10 mixed directions verified for h=p-1"
        + (" and h=p." if p >= 5 else ".")
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for p, mod in [
        (2, [1, 1]),
        (2, [1, 1, 0]),
        (3, [1, 0]),
        (2, [1, 1, 0, 0]),
        (5, [2, 0]),
        (3, [2, 2, 0]),
        (7, [1, 0]),
    ]:
        field = Field(p, mod)
        binary_checks(field)
        if field.q <= 9:
            affine_checks(field)
        if field.q <= 25:
            ternary_checks(field)
        if field.q <= 27:
            graded_checks(field)
        derivative_checks(field)
    print("PASS")
