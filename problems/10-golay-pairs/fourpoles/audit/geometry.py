"""Cross-check the 97 factor layouts from factor_check.py against intervals.py.

Run python3 -B audit/geometry.py from fourpoles.
The initial rays here come from active sets of gap inequalities. The sign
and coefficient comparisons use the original code only as the test target.
Terminal witnesses are also replayed by enumerating scalar paths.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import lcm, prod
import sys

from factor_check import ROOT, column, factors, primitive, signed_words, source

sys.path.insert(0, str(ROOT))
from intervals import cases
from mirrors import basis, residue
import delays


def null_line(rows, d):
    """Return a nonzero integer null vector for d-1 independent rows."""
    pivots = []
    for v in rows:
        for j, w in pivots:
            if v[j]:
                v = primitive(tuple(a * w[j] - b * v[j] for a, b in zip(v, w)))
        if not any(v):
            return None
        j = next(k for k, x in enumerate(v) if x)
        pivots.append((j, v))
    assert len(pivots) == d - 1
    u = [0] * d
    u[next(iter(set(range(d)) - {k for k, w in pivots}))] = 1
    for j, v in reversed(pivots):
        val = -sum(x * y for x, y in zip(u, v))
        u = [z * v[j] for z in u]
        u[j] = val
    return u


@cache
def extreme(forms):
    d = len(forms[0])
    rays = set()
    for rows in combinations(set(forms), d - 1):
        u = null_line(rows, d)
        if u is None:
            continue
        v = tuple(sum(x * y for x, y in zip(row, u)) for row in forms)
        if max(v) <= 0:
            v = tuple(-x for x in v)
        if min(v) >= 0:
            assert any(v)
            rays.add(primitive(v))
    return frozenset(rays)


def packing_test(rays):
    bits, high, steps = delays.packing(rays)
    assert max(map(sum, rays)) < 1 << (bits - 1)
    assert tuple(delays.unpack(s, rays) for s in steps) == tuple(zip(*rays))
    powers = {0}
    for s in steps:
        powers |= {x + s for x in powers}
    assert all(not (x & high) for x in powers)
    tuples = {x: delays.unpack(x, rays) for x in powers}
    assert len(set(tuples.values())) == len(powers)
    for y, q in tuples.items():
        for x, p in tuples.items():
            direct = all(a <= b for a, b in zip(p, q)) or all(
                a >= b for a, b in zip(p, q)
            )
            assert delays.comparable(x, y, high) == direct
    return len(powers), len(powers) ** 2


def check_words(w, links, forms, rays):
    """Translate quotient exponents to the packed values on the target rays."""
    steps = delays.packing(rays)[2]
    d = len(forms[0])
    axes = []
    for j in range(d):
        i = next(
            i for i, row in enumerate(forms) if row[j] > 0 and sum(map(bool, row)) == 1
        )
        axes.append((steps[i], forms[i][j]))
    scale = lcm(*(t for s, t in axes))
    values = tuple(s * (scale // t) for s, t in axes)

    @cache
    def encode(exponent):
        val, rem = divmod(sum(x * y for x, y in zip(exponent, values)), scale)
        assert rem == 0
        return val

    assert tuple(map(encode, forms)) == steps
    words = list(signed_words(w, links))
    assert Counter(words) == Counter(delays.signed(w, links))
    classes = {}
    pivots = basis(rays)
    for word in words:
        expected = tuple(
            {encode(x): t for x, t in row.items()} for row in column(word, forms)
        )
        actual = delays.column(word, steps)
        assert actual == expected
        key = residue(word, pivots)
        hist = Counter(abs(x) for row in expected for x in row.values())
        assert classes.setdefault(key, hist) == hist
    return len(words), len(classes)


def compare(specs):
    expected, observed, kernels = Counter(), Counter(), {}
    for label, w, links, eq, forms, wt, arcs in factors(specs):
        key = (label, w, links, wt, arcs, extreme(forms))
        expected[key] += 1
        assert kernels.setdefault(key, forms) == forms
    powers = comparisons = words = classes = 0
    for i, d, l, r, w, links, rays, tests, wt, blocks in cases(specs):
        label = (i, "".join(map(str, d)), l, r)
        key = (label, w, links, wt, tuple(sorted(blocks)), frozenset(rays))
        observed[key] += 1
        assert Counter(tests) == Counter((i, j, 1 << k) for i, j, k in blocks if k > 1)
        p, c = packing_test(rays)
        powers += p
        comparisons += c
        s, t = check_words(w, links, kernels[key], rays)
        words += s
        classes += t
    assert expected == observed, (expected - observed, observed - expected)
    print(
        sum(observed.values()),
        "layouts",
        powers,
        "powers",
        comparisons,
        "ordered comparisons",
        words,
        "signed columns",
        classes,
        "sign classes",
        flush=True,
    )


def witnesses(specs):
    """Check all signed weight-5 and weight-10 cases on their unique positive rays."""
    winners = Counter()
    for label, w, links, eq, forms, wt, arcs in factors(specs):
        if wt not in (5, 10):
            continue
        assert len(forms[0]) == 1
        gaps = tuple(x for (x,) in forms)
        assert min(gaps) > 0
        n = len(w)
        for word in signed_words(w, links):
            D = prod(d for u, d in word)
            L = sum(gaps)
            col = [[0] * (L + 1), [0] * (L + 1)]
            for path in product((0, 1), repeat=n):
                p = path + (0,)
                exponent = sum(x * y for x, y in zip(path[1:], gaps))
                value = 1
                for k, (u, d) in enumerate(word):
                    value *= ((d, -u), (u, d))[p[k]][p[k + 1]]
                col[p[0]][exponent] += value
            assert all(abs(x) in (0, D) for row in col for x in row)
            assert sum(x != 0 for row in col for x in row) == wt
            assert all(
                sum(sum(x * y for x, y in zip(row, row[h:])) for row in col) == 0
                for h in range(1, L + 1)
            )
            winners[wt, label[0], gaps] += 1
    print(
        "path witnesses by weight, index and primitive gaps",
        sorted(winners.items()),
        flush=True,
    )


if __name__ == "__main__":
    for group in source():
        compare(group)
        witnesses(group)
