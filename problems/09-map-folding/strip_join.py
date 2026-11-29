"""Exhaust the common-middle-order relaxation of three-row map folding."""
from collections import defaultdict
from itertools import product
import argparse


def hinges(rows, n):
    """Row-major cell IDs. Edges point east or toward increasing row."""
    for row in range(rows):
        for col in range(n):
            cell = row * n + col
            if col + 1 < n:
                yield cell, cell + 1, col % 2
            if row + 1 < rows:
                yield cell, cell + n, 2 + row % 2


def orders(rows, n):
    """Emit every permutation whose intervals are noncrossing on each side."""
    size = rows * n
    incident = [[] for _ in range(size)]
    for a, b, side in hinges(rows, n):
        incident[a].append((side, b))
        incident[b].append((side, a))
    stacks = [[] for _ in range(4)]
    prefix = []

    def visit(used):
        if len(prefix) == size:
            yield tuple(prefix)
            return
        for cell, neighbors in enumerate(incident):
            if used >> cell & 1:
                continue
            if any(used >> other & 1 and stacks[side][-1] != cell
                   for side, other in neighbors):
                continue
            for side, other in neighbors:
                if used >> other & 1:
                    stacks[side].pop()
                else:
                    stacks[side].append(other)
            prefix.append(cell)
            yield from visit(used | 1 << cell)
            prefix.pop()
            for side, other in neighbors:
                if used >> other & 1:
                    stacks[side].append(cell)
                else:
                    stacks[side].pop()

    yield from visit(0)


def signature(order, edges):
    rank = {cell: i for i, cell in enumerate(order)}
    return tuple(rank[a] < rank[b] for a, b, _ in edges)


def census(n):
    edges = list(hinges(3, n))
    # Partition the labels into upper strip, then the remaining lower edges.
    top = [e for e in edges if e[1] < 2*n]
    extra = [e for e in edges if e[1] >= 2*n]
    realized = {signature(order, top + extra) for order in orders(3, n)}
    upper = defaultdict(dict)
    lower = defaultdict(dict)
    for order in orders(2, n):
        middle = tuple(v-n for v in order if v >= n)
        upper[middle][signature(order, top)] = order
        shifted = tuple(v+n for v in order)
        middle = tuple(v for v in order if v < n)
        lower[middle][signature(shifted, extra)] = shifted
    joined = {}
    for middle in sorted(upper):
        for (a, u), (b, v) in product(upper[middle].items(), lower[middle].items()):
            joined[a+b] = (u, v)
    assert realized <= joined.keys()
    misses = sorted(joined.keys() - realized)
    print(f'3 x {n}: {len(realized)} realizable, {len(joined)} pass join, {len(misses)} false positives')
    if misses:
        labels = misses[0]
        u, v = joined[labels]
        print('directed edges (bottom layer to top layer):',
              [(a, b) if bit else (b, a) for (a, b, _), bit in zip(top + extra, labels)])
        print('strip witnesses (bottom to top):', u, v)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('widths', nargs='*', type=int, default=[1, 2, 3, 4])
    for width in parser.parse_args().widths:
        if width < 1:
            parser.error('width must be positive')
        census(width)
