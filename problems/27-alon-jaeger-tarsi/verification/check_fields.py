"""Exact small-field checks of both polynomial arguments and affine coverage.
Uses no downloaded data or external packages. Run with python3 -B check_fields.py.
"""

from itertools import product
from math import factorial, prod


def finite_field(p, modulus):
    # Digits from constant coefficient upwards. Empty modulus means a prime field.
    d = len(modulus) - 1 if modulus else 1
    q = p**d

    def vector(x):
        return [x // p**j % p for j in range(d)]

    def number(a):
        return sum(x % p * p**j for j, x in enumerate(a))

    def mul(x, y):
        a = [0] * (2 * d - 1)
        for i, u in enumerate(vector(x)):
            for j, v in enumerate(vector(y)):
                a[i + j] += u * v
        for k in range(2 * d - 2, d - 1, -1):
            z = a[k]
            for j, c in enumerate(modulus):
                a[k - d + j] -= c * z
        return number(a[:d])

    add = [
        [number([i + j for i, j in zip(vector(x), vector(y))]) for y in range(q)]
        for x in range(q)
    ]
    mult = [[mul(x, y) for y in range(q)] for x in range(q)]
    assert all(sorted(row) == list(range(q)) for row in mult[1:] + add)
    for x, y, z in product(range(q), repeat=3):
        assert mult[x][add[y][z]] == add[mult[x][y]][mult[x][z]]
        assert mult[mult[x][y]][z] == mult[x][mult[y][z]]
    return q, add, mult


def power_table(p):
    # Coefficient of X^k Y^(r-k) in (aX+bY)^r by multiplication.
    out = {}
    for a, b in product(range(p), repeat=2):
        row = [[1]]
        for _ in range(p - 2):
            z = row[-1]
            row.append([(b * x + a * y) % p for x, y in zip(z + [0], [0] + z)])
        out[a, b] = row
    return out


def weights2(p, tuples, torus):
    # By torus orthogonality the coefficient of the reduced indicator is
    # the sum of these weights over solutions. The normalizer (p-1)^4 is 1.
    table = {}
    for s in tuples:
        i, j, k, l = s
        u = [pow(x, -i, p) * pow(y, -j, p) % p for x, y in torus]
        v = [pow(x, -k, p) * pow(y, -l, p) % p for x, y in torus]
        table[s] = [a * b % p for a in u for b in v]
    return table


def dimension_two(p, modulus=()):
    q, add, mult = finite_field(p, modulus)
    m = q - 1
    T = list(product(range(1, q), repeat=2))
    offsets = list(product(range(q), repeat=2))
    lookup = {v: j for j, v in enumerate(T)}
    shift = [
        [lookup.get((add[x][c], add[y][d]), -1) for x, y in offsets] for c, d in offsets
    ]
    allowed = [
        sum(1 << k for k, row in enumerate(shift) if row[y] >= 0) for y in range(q * q)
    ]
    all_offsets = (1 << (q * q)) - 1
    # Each matrix row is evaluated independently and cached.
    rows = {(a, b): [add[mult[a][x]][mult[b][y]] for x, y in T] for a, b in offsets}
    if q == p:
        tuples = [s for s in product(range(m), repeat=4) if sum(s) == 2 * m]
        powers = power_table(p)
        table = weights2(p, tuples, T)
        factor = {
            s: factorial(m) ** 2 * pow(prod(map(factorial, s)), -1, p) % p
            for s in tuples
        }
    tested = distinct = chosen = nonzero = 0
    for a, b, c, d in product(range(q), repeat=4):
        if mult[a][d] == mult[b][c]:
            continue
        tested += 1
        au = [q * x + y for x, y in zip(rows[a, b], rows[c, d])]
        coverage = 0
        for pos in au:
            coverage |= allowed[pos]
        assert coverage == all_offsets, (q, a, b, c, d)
        if q != p:
            # Nonzero degree-two coefficient in the Frobenius quotient.
            mid = add[mult[a][d]][mult[b][c]]
            assert mid or (p > 2 and (mult[a][c] or mult[b][d]))
            continue
        V1 = powers[-a % p, -c % p]
        V2 = powers[-b % p, -d % p]
        # Check every admissible column multiplicity against the actual torus
        # indicator, cycling the offset across invertible matrices.
        row = shift[tested % (q * q)]
        roots = [h * m * m + row[y] for h, y in enumerate(au) if row[y] >= 0]
        picked = None
        for s in tuples:
            i, j, k, _ = s
            target = m - k
            score = (
                sum(
                    V1[i][r] * V2[j][target - r]
                    for r in range(max(0, target - j), min(i, target) + 1)
                )
                % p
            )
            expect = score * factor[s] % p
            weights = table[s]
            actual = sum(weights[z] for z in roots) % p
            assert actual == expect, (p, (a, b, c, d), s, actual, expect)
            distinct += 1
            if score:
                nonzero += 1
                if picked is None:
                    picked = weights, expect
        assert picked is not None
        # For one nonzero coefficient per matrix, verify independence of c directly.
        weights, expect = picked
        for row in shift:
            actual = (
                sum(
                    weights[h * m * m + row[y]] for h, y in enumerate(au) if row[y] >= 0
                )
                % p
            )
            assert actual == expect
            chosen += 1
    assert tested == (q * q - 1) * (q * q - q)
    print(
        "F",
        q,
        "GL2",
        tested,
        "all c",
        tested * q * q,
        "all multiplicity checks",
        distinct,
        "nonzero",
        nonzero,
        "selected coefficient checks at every c",
        chosen,
        flush=True,
    )


def column_coefficient(A, s, p):
    n = len(A)
    unit = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    cols = [tuple(-a % p for a in row) for row in zip(*A)] + unit
    poly = {(0,) * n: 1}
    for exponent, col in zip(s, cols):
        for _ in range(exponent):
            out = {}
            for u, coef in poly.items():
                for j, y in enumerate(col):
                    if y and u[j] < p - 1:
                        v = u[:j] + (u[j] + 1,) + u[j + 1 :]
                        out[v] = (out.get(v, 0) + coef * y) % p
            poly = out
    return poly.get((p - 1,) * n, 0)


def odd_dimension(A, p):
    n, m = len(A), p - 1
    for s in product(range(1, m), repeat=2 * n):
        if sum(s) != n * m:
            continue
        coef = column_coefficient(A, s, p)
        if coef:
            break
    else:
        raise AssertionError("No admissible nonzero coefficient")
    expected = (
        (-1) ** n * factorial(m) ** n * pow(prod(map(factorial, s)), -1, p) * coef % p
    )
    torus = list(product(range(1, p), repeat=n))

    def matvec(u):
        return tuple(sum(a * x for a, x in zip(row, u)) % p for row in A)

    lhs = [
        (matvec(u), prod(pow(x, -j, p) for x, j in zip(u, s[:n])) % p) for u in torus
    ]
    rhs = {v: prod(pow(y, -j, p) for y, j in zip(v, s[n:])) % p for v in torus}
    checked = 0
    for c in product(range(p), repeat=n):
        actual = (
            sum(
                w * rhs.get(tuple((x + y) % p for x, y in zip(au, c)), 0)
                for au, w in lhs
            )
            % p
        )
        assert actual == expected != 0
        checked += 1
    print(
        "F",
        p,
        "n",
        n,
        "all c",
        checked,
        "s",
        s,
        "column and indicator",
        coef,
        expected,
        flush=True,
    )


def boundary():
    A = ((1, 1), (1, -1))
    assert all(
        any(sum(a * x for a, x in zip(row, u)) % 3 == 0 for row in A)
        for u in product((1, 2), repeat=2)
    )
    print("F3 counterexample as a negative control passed")


if __name__ == "__main__":
    boundary()
    for p in (5, 7):
        odd_dimension(((1,),), p)
        # Distinct Vandermonde rows give a nonsymmetric, invertible test.
        odd_dimension(tuple((1, t, t * t % p) for t in (1, 2, 3)), p)
        dimension_two(p)
    for p, f in ((2, [1, 1, 1]), (2, [1, 1, 0, 1]), (3, [1, 0, 1])):
        dimension_two(p, f)
