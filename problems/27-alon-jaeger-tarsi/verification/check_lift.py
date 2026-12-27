"""A constructed local test of the degree-nine term in Lemma 8.
Run in this directory with python3 -B check_lift.py.
Uses actual sparse lists over F5. The input is not a counterexample.
"""

from functools import lru_cache
from itertools import product
from math import comb

from check_algebra import (
    deriv,
    ext,
    form,
    linear,
    monpowers,
    multiply_form,
    pivot_basis,
    plus,
    small_rank,
    times,
)
from check_support import central

# In H take C = (a,b,c,a+b+c) and T = (r,w,r+w,r+2w), L=C direct-sum T.
# Outside H take x, x+c, x+b+2a. All 6 polynomial variables are independent.
C = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
T = [(1, 0), (0, 1), (1, 1), (1, 2)]
a, b, c, r, w, x = (tuple(int(i == j) for i in range(6)) for j in range(6))
p, q = c, (2, 1, 0, 0, 0, 0)
y = (0, 0, 1, 0, 0, 1)
z = (2, 1, 0, 0, 0, 1)
L = [v + (0,) * 3 for v in C] + [(0,) * 3 + v + (0,) for v in T]
E = L + [x, y, z]
W, i = 10, 3


# Use direct enumeration of spanning complements to test exactness.
@lru_cache(None)
def central_basis(letters, degree):
    return central(letters, degree)


def in_basis(B, poly):
    return len(pivot_basis(B + [poly])) == len(B)


def top_test(letters, weight, target, expected):
    n = len(letters[0])
    degree, mask = weight - n, (1 << n) - 1
    Z = central_basis(tuple(letters), degree)
    A = central_basis(tuple(letters), degree + 1)
    B = pivot_basis(deriv(form(poly, mask ^ (1 << k))) for k in range(n) for poly in A)
    assert in_basis(Z, target)
    assert in_basis(B, form(target, mask)) == expected
    print(
        "rank",
        n,
        "labels",
        len(letters),
        "weight",
        weight,
        "top and boundary dimensions",
        len(Z),
        len(B),
        "target exact",
        expected,
    )


def data_test():
    tight = []
    max_def = 0
    min_missing = len(E)
    for take in product((0, 1), repeat=len(E)):
        J = [v for v, t in zip(E, take) if t]
        d = small_rank(J)
        assert len(J) <= 2 * d
        if len(J) == 2 * d:
            tight.append(J)
        if d < 6:
            min_missing = min(min_missing, len(E) - len(J))
        max_def = max(max_def, 2 * (6 - d) - (len(E) - len(J)))
    assert min_missing == 3 and max_def == 1
    assert tight == [[], L[4:]] and small_rank(L) == 5
    assert small_rank(L[4:] + [p]) == 3
    print(
        "E sparse, minimum hyperplane complement",
        min_missing,
        "deficiencies on E, L, L+p",
        max_def,
        2,
        1,
    )
    target = {(3, 2, 2): 1}
    top_test(C, 10, target, False)
    top_test(T, 10, {(4, 4): 1}, False)
    top_test(C + [C[2]], 10, target, True)
    print(
        "H3 on C supplies alpha. The C and T top classes give a nonboundary gamma on L."
    )


# Parameter ring k[u,s,t]/(u^4,s^4,t^4).
U, S, J = (linear(t) for t in C[:3])
ell = plus(plus(dict(U), S), J)
st = plus(dict(S), J)
unit = {(0, 0, 0): 1}


def scale(h, n):
    return plus({}, h, n)


def mul(*polys):
    h = unit
    for f in polys:
        h = {e: v for e, v in times(h, f).items() if max(e) < 4}
    return h


def combine(*A):
    ret = {}
    for F in A:
        for k, h in F.items():
            plus(ret.setdefault(k, {}), h)
    return {k: h for k, h in ret.items() if h}


def coeff(g, h):
    return {k: scale(h, v) for k, v in g.items() if v and h}


def oper(g, A, op):
    return combine(*(coeff(mul(g, {k: 1}), op(h)) for k, h in A.items()))


def nabla(A):
    return combine(
        oper(unit, A, deriv),
        oper(S, A, lambda h: ext(p, h)),
        oper(J, A, lambda h: ext(q, h)),
    )


def bc(h, eb, ec, n):
    return multiply_form({(0, eb, ec, 0, 0, 0): n % 5}, h)


def test_coeffs(A, deg, weight, extra=False):
    # Each term in the test has an inside coefficient that is a pure monomial.
    # Check membership directly on both summands using product generators.
    seen = set()
    for k, h in A.items():
        for ex, mask in h:
            assert ex[-1] == 0 and mask < 32 and mask.bit_count() == deg
            assert sum(ex) + deg == weight + sum(k)
            if ex in seen:
                continue
            seen.add(ex)
            for M, u in [(C + [C[2]] * extra, ex[:3]), (T, ex[3:5])]:
                assert in_basis(central_basis(tuple(M), sum(u)), {u: 1}), (k, ex)


def convert(A):
    powers = [monpowers(v) for v in [x, y, z]]
    out = {}
    for k, h in A.items():
        coeffpoly = {(0,) * 6: 1}
        for m, j in enumerate(k):
            coeffpoly = times(coeffpoly, scale(powers[m][3 - j], (1, 3, 6, 6)[j]))
        plus(out, multiply_form(coeffpoly, h))
    return out


def transverse_test(lift):
    # Degree in Z after e_j -> e_j + lambda_j Z equals transverse degree
    # at ker(lambda). Use the binomial expansion, not ordinary derivatives.
    visited = explicit = failures = 0
    for first in range(6):
        for tail in product(range(5), repeat=5 - first):
            lam = (0,) * first + (1,) + tail
            visited += 1
            Q = sum(bool(sum(i * j for i, j in zip(v, lam)) % 5) for v in E)
            limit = 3 * Q - 1
            if limit >= 16:
                continue
            highest = {}
            for (ex, mask), coef in lift.items():
                if sum(j for j, t in zip(ex, lam) if t) <= limit:
                    continue
                explicit += 1
                choices = [range(j + 1) if t else (0,) for j, t in zip(ex, lam)]
                for k in product(*choices):
                    if sum(k) <= limit:
                        continue
                    coeff = coef
                    for j, t, l in zip(ex, lam, k):
                        coeff = coeff * comb(j, l) * pow(t, l, 5) % 5
                    if coeff:
                        plus(
                            highest,
                            {(tuple(j - l for j, l in zip(ex, k)), mask): coeff},
                        )
            if highest:
                failures += 1
                assert lam == x and Q == 3
                assert {sum(e) for e, mask in highest} == {7}
    assert visited == 3906 and failures == 1
    print(
        "Transverse tests at",
        visited,
        "hyperplanes, old bound exceeded exactly at H by one,",
        explicit,
        "terms expanded explicitly",
    )


def lift_test():
    alpha = form({(3, 2, 2, 0, 0, 0): 1}, 7)
    beta = form({(3, 0, 0, 4, 4, 0): 1}, 25)
    assert not deriv(alpha) and not deriv(beta)
    assert not ext(p, alpha) and not ext(q, alpha)
    aa = combine(
        coeff(unit, alpha), coeff({(0, 2, 2): 1, (0, 3, 1): 4, (0, 1, 3): 4}, beta)
    )
    test_coeffs(aa, i, W)
    # K satisfies ell*K=(s+t)^4. b4 is a linear section on this input.
    K = plus(
        plus(plus(mul(st, st, st), mul(U, st, st), -1), mul(U, U, st)), mul(U, U, U), -1
    )
    assert mul(ell, K) == mul(st, st, st, st)
    F = plus(ext(c, beta), ext(b, beta), -1)
    G = ext(c, ext(b, beta))
    A5 = scale(mul(S, st, K), -1)
    assert A5[(3, 1, 1)] == 1
    assert not mul(ell, A5)
    corrections = [
        coeff(mul(S, K), F),
        coeff(A5, bc(ext(b, beta), 0, 1, -1)),
        coeff(mul(S, A5), bc(ext(b, beta), 0, 2, pow(2, -1, 5))),
        coeff(mul(S, S, A5), bc(ext(c, beta), 1, 2, pow(2, -1, 5))),
        coeff(mul(J, S, S, A5), bc(ext(c, beta), 2, 2, -pow(4, -1, 5))),
    ]
    assert nabla(aa)
    bsum = {}
    for k, term in enumerate(corrections, start=4):
        assert set(map(sum, term)) == {k}
        bsum = combine(bsum, term)
        test_coeffs(term, i + 1, W + 1)
        assert oper(ell, bsum, lambda v: v) == nabla(aa)
        R = nabla(bsum)
        assert set(map(sum, R)) == {k + 1}
        assert all(not deriv(v) for v in R.values())
        assert not oper(ell, R, lambda v: v)
        if k == 4:
            assert R == coeff(A5, G)
        print(
            "b through",
            k,
            "nonzero residual at parameter degree",
            k + 1,
            "on",
            len(R),
            "parameter monomials",
        )
    gamma = bc(G, 2, 2, pow(4, -1, 5))
    assert R == {(3, 3, 3): gamma}
    eta = bc(ext(b, beta), 2, 3, pow(12, -1, 5))
    assert deriv(eta) == gamma and not deriv(gamma)
    test_coeffs(coeff(unit, eta), i + 1, W + 10, extra=True)
    v = convert(combine(oper(unit, aa, lambda h: ext(x, h)), bsum))
    assert deriv(v) == gamma
    lift = plus(dict(v), eta, -1)
    assert not deriv(lift)
    assert {sum(e) + mask.bit_count() for e, mask in lift} == {20}
    assert {mask.bit_count() for e, mask in lift} == {4}
    assert max(e[-1] for e, mask in lift) == 9
    leading = {(e[:-1] + (0,), mask): v for (e, mask), v in lift.items() if e[-1] == 9}
    assert leading == ext(x, alpha)
    transverse_test(lift)
    print(
        "Converted differential equals gamma. Corrected lift closed,",
        len(lift),
        "terms, weight 20, exterior degree 4, leading dx wedge alpha.",
    )


if __name__ == "__main__":
    data_test()
    lift_test()
