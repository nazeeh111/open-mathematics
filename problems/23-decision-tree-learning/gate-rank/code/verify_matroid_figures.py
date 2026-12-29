"""Reconstruct the figures and the depth profile without the learner."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from json import dumps

from trees import demand


def gate(x):
    """The four triangles and three four-cycles of K4.

    Positions, low to high, are 12, 13, 14, 23, 24, 34.
    """
    triangles = (11, 21, 38, 56)
    squares = (45, 51, 30)
    return int(any(x & c == c for c in triangles + squares))


def tabulate():
    # Recompute the cycle masks by permuting a vertex list.
    from itertools import permutations
    edges = list(combinations(range(4), 2))
    circuits = set()
    for r in (3, 4):
        for p in permutations(range(4), r):
            circuits.add(sum(1 << edges.index(tuple(sorted((p[i-1], p[i]))))
                             for i in range(r)))
    demand(all(gate(x) == any(x & c == c for c in circuits) for x in range(64)), 'K4 list')
    # A-B-C-D is a forest, A-B-C-A is a cycle.
    demand(not gate(1+8+32) and gate(1+2+8), 'Figure 1')
    bits = tuple(range(6))
    def visit(ones, free):
        if gate(ones) == gate(ones+sum(1 << i for i in free)):
            return Counter({(gate(ones), 6-len(free)): 1})
        trial = ones
        for i in free:
            trial |= 1 << i
            if gate(trial):
                tail = tuple(j for j in free if j != i)
                return visit(ones, tail) + visit(ones | (1 << i), tail)
        raise AssertionError('no pivot')
    return visit(0, bits)


def profile():
    raw = Counter()
    for (b, d), count in tabulate().items():
        for costs in product((2, 3, 3), repeat=d):
            raw[b, sum(costs)] += count
    demand(sum(raw.values()) == 11556, 'nested copies')
    demand(sum(Fraction(v, 1 << d) for (_, d), v in raw.items()) == 1, 'total volume')
    out = []
    for j in range(19):
        lost = sum(v << (18-d) for (b, d), v in raw.items() if b and d > j)
        both = sum(v << (18-d) for (b, d), v in raw.items() if d > j)
        live = both >> (18-j)
        demand(live << (18-j) == both, 'unfinished count')
        normal = sum(v for (_, d), v in raw.items() if d <= j)
        out.append(dict(depth=j, total_leaves=normal+live, unfinished=live,
                        positive=raw[1, j], negative=raw[0, j], wrong=lost))
    demand(out[13]['wrong'] == 28032 and out[13]['total_leaves'] == 3692, 'budget 1/8')
    demand(out[16]['wrong'] == 2688, 'budget 1/32')
    return out


def geometry():
    # Three available positions in the obstruction. The truth sets are
    # listed without reference to any matroid implementation.
    independent = [x for x in range(8) if not (x & 1 and x & 6)]
    maximal = [x for x in independent if all(x == y or x & y != x for y in independent)]
    demand(maximal == [1, 6], 'Figure 2')
    # In the parallel-edge example a cycle is either a pair or a triangle.
    cycle = lambda x: bool(x & 3 == 3 or x & 12 == 12 or (x & 3 and x & 12 and x & 16))
    extensions = [x for x in range(16) if not cycle(x) and cycle(x | 16)]
    demand(extensions == [5, 6, 9, 10], 'Figure 3')
    print(dumps(dict(corners=maximal, extensions=extensions,
                     logical=sorted((b,d,v) for (b,d),v in tabulate().items())), sort_keys=True))


if __name__ == '__main__':
    geometry()
    for row in profile():
        print(dumps(row, sort_keys=True))
