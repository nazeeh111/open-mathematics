"""Compare the two products directly over F5 and its quadratic extension."""

from itertools import combinations_with_replacement, product
from math import factorial


def tables(q):
    # Codes a + 5*b represent a + b*T, with T^2 = 2 over F_5.
    assert q in (5, 25)
    el = range(q)
    add = [[(x % 5 + y % 5) % 5 + 5 * ((x // 5 + y // 5) % 5) for y in el] for x in el]
    mul = [
        [
            (x % 5 * (y % 5) + 2 * (x // 5) * (y // 5)) % 5
            + 5 * ((x % 5 * (y // 5) + y % 5 * (x // 5)) % 5)
            for y in el
        ]
        for x in el
    ]
    for x in range(1, q):
        assert sorted(mul[x]) == list(el)
    return add, mul


def multiply(factors, caps, add, mul):
    """Direct product of linear forms in the monomial basis."""
    poly = {(0,) * len(caps): 1}
    for form in factors:
        out = {}
        for mon, coeff in poly.items():
            for i, a in enumerate(form):
                if not a or mon[i] >= caps[i]:
                    continue
                key = mon[:i] + (mon[i] + 1,) + mon[i + 1 :]
                out[key] = add[out.get(key, 0)][mul[coeff][a]]
        poly = {key: coeff for key, coeff in out.items() if coeff}
    return poly


def enumerate_cases(q, n):
    add, mul = tables(q)
    points = [
        (0,) * i + (1,) + v
        for i in range(n)
        for v in product(range(q), repeat=n - i - 1)
    ]
    basis = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    assert set(basis) <= set(points)

    def orthogonal(a, b):
        total = 0
        for x, y in zip(a, b):
            total = add[total][mul[x][y]]
        return total == 0

    # In dimension three test every projective line (vector plane).
    planes = (
        [frozenset(x for x in points if orthogonal(x, y)) for y in points]
        if n == 3
        else []
    )
    assert not planes or all(len(s) == q + 1 for s in planes)
    total = eligible = full = witnesses = omitted = 0
    for r in range(n + 2) if n else [0]:
        for tail in combinations_with_replacement(points, r):
            total += 1
            forms = basis + list(tail)
            if any(forms.count(v) > 3 for v in forms):
                continue
            if len(forms) >= 6 and any(
                sum(x in plane for x in forms) > 5 for plane in planes
            ):
                continue
            eligible += 1
            full += len(forms) == 2 * n + 1
            result = multiply(forms, (4,) * n, add, mul)
            assert result, (q, n, forms)
            # B = [-tail | I_r]. Choose a witness with the final r
            # exponents all 3. Its transpose coefficient is computed
            # separately by multiplying actual columns in r variables.
            mon, value = next(iter(result.items()))
            s = tuple(t - 1 for t in mon) + (3,) * r
            assert sum(s) == 4 * r and all(0 <= a <= 3 for a in s)
            cols = [tuple(mul[4][v[i]] for v in tail) for i in range(n)]
            cols.extend(tuple(int(i == j) for j in range(r)) for i in range(r))
            assert all(a == 0 for col, a in zip(cols, s) if not any(col))
            omitted += any(not any(col) for col in cols)
            factors = [col for col, a in zip(cols, s) for _ in range(a)]
            coeff = multiply(reversed(factors), (4,) * r, add, mul)[(4,) * r]
            den = 1
            for a in s:
                den = (den * factorial(a)) % 5
            # [Z^s] product L_j^4 = (-4)^r [Z^(mon-1)] product tail.
            assert mul[den][value] == mul[pow(24, r, 5)][coeff]
            witnesses += 1
    print(
        f"q={q} n={n} candidates={total} eligible={eligible} "
        f"at_2n+1={full} dual_witnesses={witnesses} "
        f"eligible_with_zero_B_column={omitted}"
    )


def adversarial():
    add, mul = tables(5)
    x, y, z, v = (1, 0), (0, 1), (1, 1), (1, 2)
    others = [x] * 2 + [y] * 2 + [z] * 3
    coeffs = [multiply(others + [a], (4, 4), add, mul)[4, 4] for a in [v, x, y]]
    assert coeffs == [4, 3, 3]
    # The six forms miss the target by just one extra factor.
    six = [y] + [(1, i) for i in range(5)]
    assert not multiply(six, (4, 4), add, mul)
    assert multiply(six, (6, 6), add, mul) == {(5, 1): 1, (1, 5): 4}
    assert multiply(six[-2:], (4, 4), add, mul)
    # Their dual has six columns in rank 4. Check every allowed exponent.
    cols = [tuple((-a[i]) % 5 for a in six[2:]) for i in [1, 0]]
    cols += [tuple(int(i == j) for j in range(4)) for i in range(4)]
    count = 0
    for s in product(range(4), repeat=6):
        if sum(s) != 16:
            continue
        factors = [col for col, a in zip(cols, s) for _ in range(a)]
        assert not multiply(reversed(factors), (4,) * 4, add, mul)
        count += 1
    assert count == 21
    for i in range(6):
        assert (
            int(i in [2, 3])
            == (-sum((a * a + a) * pow(a, i, 5) for a in [1, 2, 3])) % 5
        )
    print(
        f"extra_copy_v_x_y={coeffs} six_forms=0 "
        f"failed_dual_exponents_d2={count} prime_quintic_monomials=6"
    )


if __name__ == "__main__":
    adversarial()
    for q, nmax in [(5, 3), (25, 2)]:
        for n in range(nmax + 1):
            enumerate_cases(q, n)
