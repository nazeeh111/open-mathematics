"""Compare central and unrestricted products with truncation at five over F25."""

from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod
from random import Random

# Encode a + b*t by a + 5*b, where t^2 = 2 over F5.
K = range(25)
ADD = [[(a + b) % 5 + 5 * ((a // 5 + b // 5) % 5) for b in K] for a in K]
MUL = [
    [
        (a * b + 2 * (a // 5) * (b // 5)) % 5 + 5 * ((a * (b // 5) + b * (a // 5)) % 5)
        for b in K
    ]
    for a in K
]
NEG = MUL[4]
INV = [0] + [row.index(1) for row in MUL[1:]]


def rank(vectors):
    pivots = {}
    for row in vectors:
        for j in range(len(row)):
            # row can change on elimination below.
            x = row[j]
            if not x:
                continue
            if j not in pivots:
                pivots[j] = tuple(MUL[INV[x]][y] for y in row)
                break
            row = tuple(ADD[y][MUL[NEG[x]][z]] for y, z in zip(row, pivots[j]))
    return len(pivots)


def basis(n):
    return tuple(tuple(int(i == j) for i in range(n)) for j in range(n))


def multiply(poly, form, cap=4):
    result = {}
    for e, c in poly.items():
        for i, a in enumerate(form):
            if a and e[i] < cap:
                f = e[:i] + (e[i] + 1,) + e[i + 1 :]
                result[f] = ADD[result.get(f, 0)][MUL[c][a]]
    return {f: b for f, b in result.items() if b}


def polynomial(forms, cap=4):
    result = {(0,) * len(forms[0]): 1}
    for form in forms:
        result = multiply(result, form, cap)
    return result


def tuples_of_sum(total):
    return [s for s in product(range(4), repeat=5) if sum(s) == total]


S = tuples_of_sum(12)
T = tuples_of_sum(11)
ratio = {s: (factorial(4) ** 3) * INV[prod(map(factorial, s)) % 5] % 5 for s in S}
I = basis(3)


def check_list(extra):
    # M = three arbitrary projective points followed by the coordinate basis.
    # B = [I3 | b c] annihilates the evaluation map. Its rank is 3.
    b, c = (tuple(NEG[x] for x in col) for col in zip(*extra))
    E = I + (b, c)
    rows = tuple(zip(*E))
    assert all(any(v) for v in E)
    assert all(rank(group) == 3 for group in combinations(E, 4))
    assert all(rank(group) >= 2 for group in combinations(E, 3))
    # Thus each hyperplane misses >= 2 and all lines miss >= 3.
    # The deficiency is exactly 1, reached at the origin.
    assert polynomial(extra + basis(2))
    row_poly = polynomial(rows * 4, cap=3)
    table = {(0, 0): {(0, 0, 0): 1}}
    for a, d in product(range(4), repeat=2):
        if d:
            table[a, d] = multiply(table[a, d - 1], c)
        elif a:
            table[a, d] = multiply(table[a - 1, d], b)

    def coeff(s, temp=None):
        poly = table[s[3], s[4]]
        if temp is not None:
            poly = multiply(poly, temp)
        return poly.get(tuple(4 - x for x in s[:3]), 0)

    def spans(s):
        return rank([v for i, v in enumerate(E) if s[i] < 3]) == 3

    for s in S:
        assert row_poly.get(s, 0) == MUL[ratio[s]][coeff(s)]
    assert row_poly
    if any(spans(s) for s in row_poly):
        return True

    # Q >= 2 rules out a maximal plane. Avoid all old lines, which
    # in particular avoids any line with two parallel labels.
    v = next(
        z
        for z in ((1, a, MUL[a][a]) for a in K if a >= 5)
        if all(rank([z, e]) == 2 for e in E)
    )
    t = next(t for t in T if spans(t) and coeff(t, v))
    assert any(
        tuple(x + int(j == i) for j, x in enumerate(t)) in row_poly
        for i in range(5)
        if t[i] < 3
    )
    return False


def check_injectivity():
    rng = Random(58251)
    count = 0
    while count < 500:
        B = tuple(tuple(rng.randrange(25) for _ in range(3)) for _ in range(3))
        if rank(B) != 3:
            continue
        poly = polynomial(I + B)
        images = [multiply(poly, e) for e in I]
        support = sorted(set().union(*(im.keys() for im in images)))
        assert rank([tuple(im.get(f, 0) for f in support) for im in images]) == 3
        count += 1
    print("rank-three two-bases injectivity examples", count)


if __name__ == "__main__":
    points = tuple((1, a) for a in K) + ((0, 1),)
    cases = no_central = 0
    for extra in combinations_with_replacement(points, 3):
        if extra[0] == extra[2] and extra[0] in basis(2):
            continue  # four M entries on a common line
        cases += 1
        no_central += not check_list(extra)
    print("rank-two lists", cases, "multinomial comparisons", cases * len(S))
    print(
        "without an original central witness, extra copy and replacement verified",
        no_central,
    )
    check_injectivity()
