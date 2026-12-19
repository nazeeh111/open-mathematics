"""Small, exhaustive or seeded tests of the data construction and disclosure bounds.

Run python3 -B groups.py and compare stdout to groups.json. The small
examples test the construction identities, not the asymptotic constants.
"""
from itertools import combinations, product
from math import isqrt, prod
from random import Random
import json
from check import transform


def mul(x, y, order):
    polynomial = {2: 3, 4: 7, 16: 19, 256: 283}[order]
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & order:
            x ^= polynomial
    return z


def geometry(a):
    l = isqrt(a)
    for o in {l, a}:
        for i in range(1, o):
            assert {mul(i, j, o) for j in range(o)} == set(range(o))
    lines = []
    for u in range(l):
        for b in range(l):
            line = [l*x + (mul(u, x, l) ^ b) for x in range(l)]
            lines.append(line)
    assert len({tuple(row) for row in lines}) == a
    return [line + sorted(set(range(a)) - set(line)) for line in lines]


def views(a, Q):
    return [tuple(Q*x + (mul(i, x, a) % Q) for x in range(a))
            for i in range(a)]


def affine_audit():
    a = 16
    orders = geometry(a)
    lines = [sum(1 << x for x in row[:4]) for row in orders]
    eligible = missed = worst_rank = 0
    for m in range(1 << a):
        if m.bit_count() < a//2:
            continue
        eligible += 1
        missed = max(missed, sum(not (m & r) for r in lines))
        ranks = [next(i+1 for i, x in enumerate(order) if (m >> x) & 1)
                 for order in orders]
        worst_rank = max(worst_rank, sum(ranks))
    assert eligible == 39203 and missed <= 4*4 and worst_rank <= 5*a*4
    checked = 0
    for q in (1, 2, 4, 8, 16):
        sets = list(map(set, views(a, q)))
        for A, B in combinations(sets, 2):
            assert len(A & B) == a//q
            checked += 1
    return {"eligible_rows": eligible, "max_lines_missed": missed,
            "max_sum_of_ranks": worst_rank, "view_pairs": checked}


def slot(groups, orders, j, s, read):
    """Physical words have integer position in the common row storage."""
    a = len(orders)
    positions = groups[j]
    high = [read(s, loc) for loc in positions]
    if sum(high) < a//2:
        return False
    for r in range(a):
        if r == s:
            continue
        t = next(i+1 for i, x in enumerate(orders[r]) if high[x])
        if any(read(r, positions[x]) for x in orders[s][:t]):
            return False
    return True


def layers(address, R, size):
    group = list(range(size))
    result = [group]
    for j in address:
        assert len(group) % R == 0
        width = len(group) // R
        group = group[j*width:(j+1)*width]
        result.append(group)
    assert len(group) == 1
    return result


def check_depth():
    # Work with high-word indicators. For a=4 enumerate every 4 by 4
    # assignment in one group. For a=16 and q=4
    # use a fixed seed and include rows forced across overlapping views.
    small = 4
    g = views(4, 1)
    orders = geometry(4)
    for raw in range(1 << 16):
        read = lambda s, x: (raw >> (s*small+x)) & 1
        assert sum(slot(g, orders, 0, s, read) for s in range(small)) <= 1

    rng = Random(20261219)
    a, q = 16, 4
    g = views(a, q)
    orders = geometry(a)
    checks = positives = 0
    width = a*q
    for address in product(range(2), repeat=q):
        family = layers(address, 2, a)
        for mode in range(10):
            if mode < 5:
                raw = [0]*a
                r = rng.randrange(a)
                for j in family[mode]:
                    raw[r] |= sum(1 << pos for pos in g[j])
            else:
                raw = [rng.getrandbits(width) for _ in range(a)]
            marks = [rng.getrandbits(a) for _ in range(q)]
            touched = set()

            def read(s, pos):
                touched.add((s, pos))
                return (raw[s] >> pos) & 1

            passed = [[slot(g, orders, j, s, read) for s in range(a)]
                      for j in range(a)]
            assert all(sum(row) <= 1 for row in passed)
            truth = [any((marks[i] >> s) & 1 and
                         all(passed[j][s] for j in family[i]) for s in range(a))
                     for i in range(q)]
            touched.clear()
            last = family[-1][0]
            candidates = [s for s in range(a) if slot(g, orders, last, s, read)]
            assert len(touched) <= a*a and len(candidates) <= 1
            answer = [False]*q
            if candidates:
                s = candidates[0]
                by_group = [slot(g, orders, j, s, read) for j in range(a)]
                answer = [bool((marks[i] >> s) & 1) and
                          all(by_group[j] for j in family[i]) for i in range(q)]
            assert answer == truth
            checks += 1
            positives += sum(answer)
    assert positives
    return {"single_view_tables": 1 << 16, "nested_layouts": checks,
            "positive_stages": positives}


def blocks():
    def nae(a, b, c):
        return int(not (a == b == c))

    for xyz in product((0, 1), repeat=3):
        x, y, z = xyz
        assert nae(x, y, z) == x+y+z-x*y-x*z-y*z

    # Every deletion pattern in a ternary tree of height two. Remaining
    # inputs have value zero at the anchor. Integer transform detects
    # all characteristics simultaneously via a coefficient of magnitude 1.
    tests = 0
    for keep in range(512):
        def evaluate(mask):
            b = [(mask & keep) >> j & 1 for j in range(9)]
            return nae(*(nae(*b[i:i+3]) for i in (0, 3, 6)))
        p = transform(evaluate(x) for x in range(512))
        d = max((s.bit_count() for s, z in p.items() if abs(z) == 1),
                default=0)
        assert 9*d >= 4*keep.bit_count()
        tests += 1

    triples = ["134", "125", "145", "234", "235",
               "126", "136", "246", "356", "456"]

    def k6(z):
        one = sum(z)
        return (one - one*(one-1)//2 +
                sum(prod(z[int(j)-1] for j in s) for s in triples))

    values = []
    for mask in range(64):
        pos = tuple(mask >> j & 1 for j in range(6))
        v = k6(pos)
        assert v in (0, 1)
        if sum(pos) <= 1:
            assert v == sum(pos)
        values.append(v)
    assert max(s.bit_count() for s in transform(values)) == 3
    return {"deletion_patterns": tests, "six_bit_weight": sum(values)}


def modular():
    # Keep integer counts with denominator 6**t. This also tests that
    # the variance criterion works for nonidentical Bernoulli inputs.
    cases = 0
    for R in (3, 4, 5):
        p = [1] + [0]*(R-1)
        var36 = 0
        t = 0
        while var36 <= 36*R**4:
            x = 1+t % 5
            new = [(6-x)*p[i]+x*p[i-1] for i in range(R)]
            assert 36*sum(z*z for z in p)-sum(z*z for z in new) == (
                x*(6-x)*sum((p[i]-p[i-1])**2 for i in range(R)))
            t += 1
            var36 += x*(6-x)
            p = new
            cases += 1
        assert R*max(p) <= 2*6**t and sum(p) == 6**t
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print(json.dumps({**affine_audit(), **blocks(), **check_depth(),
                      "energy_identities": modular()}, sort_keys=True, indent=2))
