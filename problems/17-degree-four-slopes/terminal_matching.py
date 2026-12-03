"""Check the path-plus-matching Cartesian product embedding with integer labels."""
import argparse
from itertools import combinations

from port_chain import BLOCK_SIZE, READOUT, chain


def embed(order, matching):
    """Return the product coordinates (block, slot) of each vertex."""
    mate = {}
    for i, j in matching:
        if not (0 <= i < j < order and j - i >= 4 and i not in mate and j not in mate):
            raise ValueError("expected disjoint pairs of block indices at distance at least four")
        mate[i], mate[j] = j, i
    if order < 1:
        raise ValueError("a chain must have at least one block")
    def group(t):
        return min(t, mate.get(t, t))

    groups = {group(t) for t in range(-3, order)}
    neighbors = {g: set() for g in groups}
    for i in range(order):
        local = [group(i-j) for j in range(4)]
        assert len(set(local)) == 4
        for g, h in combinations(local, 2):
            neighbors[g].add(h)
            neighbors[h].add(g)
    colors = {}
    for g in sorted(groups, reverse=True):
        forbidden = {colors[h] for h in neighbors[g] if h in colors}
        assert len(forbidden) <= 9
        colors[g] = next(c for c in range(10) if c not in forbidden)
    result = []
    for i in range(order):
        terminals = [colors[group(i-j)] for j in range(4)]
        internal = sorted(set(range(12)) - set(terminals))
        result.extend((i, c) for c in internal + terminals)
    return result


def check(order, matching):
    points = embed(order, matching)
    assert len(points) == len(set(points)) == order * BLOCK_SIZE
    quotient = {(i, i+1) for i in range(order-1)} | set(matching)
    edges = list(chain(order)[1])
    edges.extend((BLOCK_SIZE*i + READOUT, BLOCK_SIZE*j + READOUT) for i, j in matching)
    for u, v in edges:
        (i, a), (j, b) = points[u], points[v]
        assert (i == j and a != b) or (a == b and tuple(sorted((i, j))) in quotient)


def matchings(remaining):
    if not remaining:
        yield ()
        return
    i, *rest = remaining
    yield from matchings(rest)
    for j in rest:
        if j-i >= 4:
            for other in matchings([x for x in rest if x != j]):
                yield ((i,j),) + other


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=12)
    limit = parser.parse_args().through
    total = 0
    for order in range(1, limit+1):
        for matching in matchings(list(range(order))):
            check(order, matching)
            total += 1
    print(f"All {total} eligible matchings on chains through {limit} blocks embed.")
