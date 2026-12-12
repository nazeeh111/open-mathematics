"""Exact separation on nine wires at the 4/5 boundary."""
from itertools import combinations, product

from projections import apply, require
from selection import Selection
from sparse import FIRST, choices
from suffix import chain, outputs, relabel, window
from transfer import network

CASES = tuple(f"Split9-{i+1}" for i in range(12))


def constrain(f, x, rank):
    """Only sort words having a specified number of zeroes."""
    l, r = window(x, f.n)
    if l == r:
        return
    before = {i: 1 if x >> i & 1 else -1 for i in range(l, r)}
    for t in range(f.d):
        after = {i: (-1 if i < rank else 1) if t == f.d-1 else f.var()
                 for i in range(l, r)}
        for i in range(l, r):
            f.add(-before[i], after[i], *f.route(t, i, range(i+1, r)))
            f.add(before[i], -after[i], *f.route(t, i, range(l, i)))
        for i, j in combinations(range(l, r), 2):
            g = f.edge(t, i, j)
            a, b, lo, hi = before[i], before[j], after[i], after[j]
            f.add(-g, -lo, a)
            f.add(-g, -lo, b)
            f.add(-g, lo, -a, -b)
            f.add(-g, hi, -a)
            f.add(-g, hi, -b)
            f.add(-g, -hi, a, b)
            f.add(-g, -lo, hi)
        before = after


def instance(name):
    possible = choices(reflect=False)
    require(len(possible) == len(CASES), "uncovered second layering")
    stem = FIRST, possible[CASES.index(name)]
    domain = outputs(9, stem)
    order = chain(domain, 9)
    words = {x for x in relabel(domain, order) if x.bit_count() == 5}
    f = Selection(9, 3, paired=False)
    for (t, i, j), gate in f.gates.items():
        if t == f.d-1 and not (i < 4 <= j):
            f.add(-gate)

    def key(x):
        a, b = window(x, 9)
        return b-a, x

    for x in sorted(words, key=key):
        constrain(f, x, 4)
    return f, order, len(words)


def audit():
    q = network("split9", 9, 5)
    require(len(q[0]) == 3, "first layer of separator")
    for x in range(512):
        row = apply(q, [(x >> i) & 1 for i in range(9)])
        require(sum(row[:4]) == max(0, x.bit_count()-5), "incorrect split")
    # Exact upper bounds for the numerators of expected edge counts.
    values = []
    for z in range(2, 7):
        a = 8-z
        values.append(max(u*a*(a-1) + v*z*(z-1) + w*a*z + 7*(b*a+c*z)
                          for b, c in ((0, 0), (1, 0), (0, 1))
                          for u, v, w in product(range(5), range(5), range(9))
                          if 2*u+w+b <= 8 and 2*v+w+c <= 8))
    require(values == [150, 140, 140, 140, 150] and max(values) < 3*8*7, "expectations")
    print("Five-layer 4/5 separator: all 512 inputs. Expected edge count "
          "numerators with denominator 56:", values)
