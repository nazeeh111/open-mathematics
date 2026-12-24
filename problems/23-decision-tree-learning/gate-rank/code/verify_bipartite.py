"""Check the dense bipartite example of the substitution paper, Proposition 10.2."""
from fractions import Fraction
from json import dumps

from rank_lifts import search_sign
from trees import bits, ceil_log, demand, leaves, predict, summary
from verify_gates import direct_primes
from verify_ranks import split
from verify_local import witness


def check(m):
    full = (1 << (2*m))-1
    left = tuple(1 << i for i in range(m))
    right = tuple(j << m for j in left)
    edges = tuple(x | y for i, x in enumerate(left) for j, y in enumerate(right)
                  if (j-i) % m not in (0, 1))
    def ask(z):
        return int(any(z & p == p for p in edges))
    seen = 0
    for i, x in enumerate(left):
        y = right[(i+2) % m]
        extra = left[(i+3) % m] | right[(i+3) % m]
        demand(not seen & (x | y), 'matching')
        seen |= x | y
        demand([ask(v) for v in (0, x, y, x | y)] == [0, 0, 0, 1], 'AND')
        demand([ask(extra | v) for v in (0, x, y, x | y)] == [0, 1, 1, 1], 'OR')
    seen = 0
    for i in range(0, m, 2):
        p = left[i] | left[i+1] | right[(i+3) % m] | right[(i+4) % m]
        demand(not seen & p and witness(ask, 0, p), 'packing')
        seen |= p
    demand(seen == full, 'not covered')
    t = tuple(ask(z) for z in range(full+1))
    base = len(direct_primes(t, 1))
    demand(base == m*(m-2), 'positive prime count')
    for i in range(2*m):
        a, b = split(t, i)
        delta = len(direct_primes(a, 1))+len(direct_primes(b, 1))-base
        demand(delta == 2*(m-2), 'increment')
    result = dict(m=m, pairs=m, blocks=m//2, terms=base, increment=delta)
    if m == 6:
        # Learn at rank five without being given the graph, using an empty
        # signature family. One first-one scan, its neighbors, two extra
        # bits and a final disjunction need at most five mistakes.
        s = 1 + m*((m-2)+4*(m+1))
        eps = Fraction(1, 4)
        h, D = 3*(5+ceil_log(8/eps)), ceil_log(64*s/eps)
        report = {}
        z = search_sign(full, full, 0, 1, ask, lambda *_: False,
                        lambda _: range(full+1), D, h, s, 5, report)
        demand(z[0] == 'terms', 'rank search failure')
        demand(all(predict(z[1], x) == v for x, v in enumerate(t)), 'rank output')
        result.update(tree=summary(z[1]), search=report)
    print(dumps(result, sort_keys=True), flush=True)


if __name__ == '__main__':
    for m in (6, 8):
        check(m)
