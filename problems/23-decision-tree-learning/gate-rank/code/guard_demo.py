"""Six tests. Score every first choice and write its optimal completions.

The default emits the full cross-language reference. --summary produces
short reproducible rows. All optimum ties use the order a, b, c, d, y, z.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
import json

from trees import bits, demand


def light(x):
    a, b, c, d, y, z = (bool(x & (1 << i)) for i in range(6))
    return int((a and b) or (b and c) or (c and d) or (a and y) or
               (c and y) or (y and z))


def scores(m):
    prices = [1, 1, m, 2, m+5, 2]

    @cache
    def solve(zero, one):
        if light(one) == light(63 ^ zero):
            return 0, light(one)
        return min(split(zero, one, i) for i in bits(63 ^ zero ^ one))

    def split(zero, one, i):
        a, left = solve(zero | i, one)
        b, right = solve(zero, one | i)
        j = i.bit_length()-1
        return prices[j]+max(a, b), [j, left, right]

    rows = []
    total = 0
    for i in bits(63):
        cost, tree = split(0, 0, i)
        sides = [solve(i, 0)[0], solve(0, i)[0]]
        actual = Counter()
        for word in range(64):
            paid = known = 0
            t = tree
            while isinstance(t, list):
                j = t[0]
                demand(not known & 1 << j, 'repeated test')
                known |= 1 << j
                paid += prices[j]
                t = t[1+((word >> j) & 1)]
            demand(t == light(word), 'wrong answer')
            actual[paid] += 1
            total += 1
        demand(max(actual) == cost, 'minimax verification')
        rows.append(dict(price=prices[i.bit_length()-1], zero=sides[0],
                         one=sides[1], total=cost, tree=tree))
    demand(total == 384 and min(r['total'] for r in rows) == 2*m+8, 'score')
    solve.cache_clear()
    return rows


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--summary', action='store_true')
    args = parser.parse_args()
    rows = {str(i): scores(i) for i in range(2, 201)}
    if args.summary:
        for m in (2, 50, 100, 200):
            print(json.dumps(dict(m=m, costs=[r['total'] for r in rows[str(m)]]),
                             sort_keys=True))
        print(json.dumps(dict(settings=len(rows), trees=6*len(rows),
                              checked=384*len(rows)), sort_keys=True))
    else:
        print(json.dumps(rows, sort_keys=True, separators=(',', ':')))
