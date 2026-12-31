"""Exact finite checks for simultaneous sign certificates. Python 3.10+."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, prod

D = 2


def triangle(x):
    a, b, c = x
    h = 4 - 3 * sum(x) + b*c
    return h - 3*a*b + 5*a*c, h + 5*a*b - 3*a*c


def layers(x):
    k = sum(x)
    return (1-2*k)*(11-2*k), (3-4*k)*(13-2*k), (5-3*k)*(11-3*k)


def cycle(x):
    k = sum(x)
    a, b, c = 2-3*k, 9-2*k, 17-2*k
    return a*b, b*c, c*a


def nested(x):
    a, b, c = x
    return 9-8*a-8*b-6*c+6*a*b+4*a*c+4*b*c, (1-2*a)*(1+4*a+2*b+c)


def light(x):
    k = sum(x)
    return 200-51*k-9*k*k, 120-5*k-k*k


def gate(x):
    a, b, c, d = (1 - 2*v for v in x)
    return (((a+c)*b + (c-a)*d) // 2,)


def degree(values):
    """Apply Boolean finite differences to recover the multilinear coefficients."""
    c = values.copy()
    for i in range(len(next(iter(c)))):
        for x in c:
            if x[i]:
                c[x] -= c[x[:i] + (0,) + x[i+1:]]
    return max(sum(x) for x in c if c[x])


def diff(x, z):
    return frozenset(i for i in range(len(x)) if x[i] != z[i])


def mass(w, block):
    return sum(w.get(i, 0) for i in block)


def edges(x, targets):
    return frozenset(diff(x, z) for z in targets)


@cache
def certificates(family):
    """Propose weights for these examples, then check *every* primal and dual constraint."""
    assert frozenset() not in family
    left = {b for b in family if not any(a < b for a in family)}
    w, packing = {}, {}
    while left:
        first = left.pop()
        part = {first}
        while True:
            vertices = set().union(*part)
            more = {b for b in left if vertices & b}
            if not more:
                break
            part |= more
            left -= more
        n, k = len(vertices), len(first)
        if len(part) == comb(n, k) and all(len(b) == k for b in part):
            w.update(dict.fromkeys(vertices, Q(1, k)))
            packing.update(dict.fromkeys(part, Q(1, comb(n-1, k-1))))
        else:
            w[min(frozenset.intersection(*part))] = 1
            packing[first] = 1
    assert all(a >= 0 for a in (*w.values(), *packing.values()))
    assert all(mass(w, b) >= 1 for b in family)
    assert packing.keys() <= family
    for i in set().union(*family):
        assert sum(a for b, a in packing.items() if i in b) <= 1
    assert sum(w.values()) == sum(packing.values())
    return w, packing


def optimal(family):
    return certificates(family)[0]


def switch(x, choices):
    z = list(x)
    for block, y in choices:
        for i in block:
            z[i] = y[i]
    return tuple(z)


def subsets(seq, limit):
    for r in range(min(len(seq), limit) + 1):
        yield from combinations(seq, r)


def slice_bound(p, face, y, w, M):
    heavy = {i for i in w if w[i] > Q(1, 3*D)}
    assert len(heavy) <= 4*D*M
    for z in face:
        block = diff(y, z)
        if mass(w, block) < 1:
            assert abs(p[z]) <= 2
        if block & heavy:
            continue
        piles = []
        for i in sorted(block):
            if not piles or mass(w, piles[-1][0]) + w.get(i, 0) > Q(5, 6*D):
                piles.append((set(), z))
            piles[-1][0].add(i)
        assert len(piles) <= 1 + 2*D*M
        if len(piles) > D:
            total = 0
            for s in subsets(piles, D):
                assert abs(p[switch(y, s)]) <= 2
                c = sum((-1)**(len(s)-len(u)) * p[switch(y, u)] for u in subsets(s, D))
                assert abs(c) <= 2 * 2**len(s)
                total += c
            assert total == p[z]
        assert abs(p[z]) <= 2 * (12*M)**D
    return heavy


def factor(table, x, j, M, threshold):
    p = {z: Q(v[j], table[x][j]) for z, v in table.items()}
    R = {z: prod(v[:j] + v[j+1:]) for z, v in table.items()}
    assert all(abs(p[z] * R[z]) <= abs(R[x]) for z in table)
    full = {z: p[z] * Q(R[z], R[x]) for z in table}
    face, saved, result = list(table), [], {}
    for _ in range(D + 1):
        y = max(face, key=lambda z: abs(R[z]))
        if abs(R[y]) <= threshold * abs(R[x]):
            # At this face protecting the product and the complement suffices.
            a = optimal(edges(x, (v for v in face if full[v] <= 0)))
            b = optimal(edges(x, (v for v in face if R[v]*R[x] <= 0)))
            assert sum(a.values()) + sum(b.values()) <= M*(1+threshold)/2
            for v in face:
                if p[v] < 0:
                    assert mass(a, diff(x, v)) + mass(b, diff(x, v)) >= 1
            for i in a.keys() | b.keys():
                result[i] = a.get(i, 0) + b.get(i, 0)
            return result
        w = optimal(edges(y, (z for z in face if Q(2*R[z], R[y]) <= 1)))
        assert sum(w.values()) <= M
        block = slice_bound({z: threshold*p[z] for z in face}, face, y, w, M)
        assert not block & result.keys()
        saved.append((block, y))
        result.update(dict.fromkeys(block, 1))
        face = [z for z in face if not block & diff(x, z)]
    for z in face:
        total = 0
        for s in subsets(saved, D+1):
            if s:
                value = p[switch(z, s)]
                assert threshold * abs(value) <= 2 * (12*M)**D
                total += (-1)**(len(s)+1) * value
        assert total == p[z]
        assert threshold * abs(p[z]) <= 4 * (24*M)**D
    remainder = optimal(edges(x, (z for z in face if p[z] < 0)))
    assert sum(remainder.values()) <= 96 * D**2 * max(abs(p[z]) for z in face)
    result.update(remainder)
    return result


@cache
def check_face(rows):
    """Reuse only identical ordered tables, with all fixed coordinates removed."""
    n, t = len(rows).bit_length() - 1, len(rows[0])
    table = dict(zip(product((0, 1), repeat=n), rows, strict=True))
    signs = {z: tuple(a > 0 for a in v) for z, v in table.items()}
    products = {z: prod(v) for z, v in table.items()}
    peak = max(map(abs, products.values()))
    M = 192 * (t*D)**2
    threshold = (t*D)**(D-1)
    answers = []
    for x in table:
        if abs(products[x]) != peak:
            continue
        joint = edges(x, (z for z in table if signs[z] != signs[x]))
        scalar = edges(x, (z for z in table if products[z] * products[x] < 0))
        optimum = sum(optimal(joint).values())
        # The theorem works for any positive threshold. The smaller one
        # exercises all three interpolation steps, even on small examples.
        for cutoff in (Q(1, 2), threshold):
            costs = [factor(table, x, j, M, cutoff) for j in range(t)]
            w = {i: sum(v.get(i, 0) for v in costs) for i in range(n)}
            assert all(mass(w, b) >= 1 for b in joint)
            per = 4*D*(D+1)*M + max(Q(M*(1+cutoff), 2),
                                      Q(384*D**2*(24*M)**D, cutoff))
            assert optimum <= sum(w.values()) <= t * per
            if cutoff == threshold:
                c = 768*D*(D+1) + max(192, 384*D**2*4608**D)
                assert t * per <= c * D**(D+1) * t**(D+2)
        answers.append((x, optimum, sum(optimal(scalar).values())))
    return tuple(answers)


def run(test, n, joint, scalar, *, flat=False):
    table = {x: test(x) for x in product((0, 1), repeat=n)}
    assert all(prod(v) for v in table.values())
    for j in range(len(table[(0,)*n])):
        assert degree({x: v[j] for x, v in table.items()}) == D
    peaks = table if flat else [(0,)*n]
    assert check_face(tuple(table.values())) == tuple((x, joint, scalar) for x in peaks)
    count = 0
    for face in product(((0,), (1,), (0, 1)), repeat=n):
        count += len(check_face(tuple(table[z] for z in product(*face))))
    print(f"{test.__name__}: {3**n} faces, {count} maximizers, full costs {joint} and {scalar}")


def check_gate_partition():
    words = list(product((0, 1), repeat=4))
    for x in words:
        changes = edges(x, (z for z in words if gate(x) != gate(z)))
        minimal = [b for b in changes if not any(a < b for a in changes)]
        assert sorted(map(len, minimal)) == [1, 1, 2]
        assert set().union(*minimal) == set(range(4))
        fixed = {0, 2, 1 if x[0] == x[2] else 3}
        assert all(fixed & b for b in changes)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    run(triangle, 3, Q(3, 2), 1)
    run(layers, 6, 6, 3)
    run(cycle, 9, 9, 0)
    run(nested, 3, 2, 2)
    run(light, 6, 2, 2)
    run(gate, 4, 3, 3, flat=True)
    check_gate_partition()
