"""Parity test for the fold hull of a half-integral point without all-half triangles."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from closure import problem
from longitudinal_code import valid_order
from signed_lp import dimensions, verify_witness


HALF = Fraction(1, 2)


class Parity:
    """Disjoint sets with a prescribed XOR from each node to its parent."""

    def __init__(self, variables):
        self.parent = {pair: pair for pair in variables}
        self.bit = dict.fromkeys(self.parent, 0)
        self.size = dict.fromkeys(self.parent, 1)

    def find(self, pair):
        parent = self.parent[pair]
        if parent != pair:
            root, above = self.find(parent)
            self.parent[pair] = root
            self.bit[pair] ^= above
        return self.parent[pair], self.bit[pair]

    def link(self, first, second, xor):
        a, p = self.find(first)
        b, q = self.find(second)
        if a == b:
            return p ^ q == xor
        if self.size[a] < self.size[b]:
            a, b = b, a
        self.parent[b] = a
        self.bit[b] = p ^ q ^ xor
        self.size[a] += self.size[b]
        return True


def midpoint(labels, comparisons):
    """Return two bottom-to-top folds, or None if the point is outside their hull.

    Input comparisons follow lexicographic increasing-cell-pair order.
    Raise ValueError for an invalid LP point or for an all-half triangle.
    """
    width = dimensions(labels)
    cells = range(3 * width)
    values = dict(zip(combinations(cells, 2), map(Fraction, comparisons), strict=True))
    if any(value not in (0, HALF, 1) for value in values.values()):
        raise ValueError("expected half-integral comparisons")
    verify_witness(labels, values.values())

    def x(a, b):
        return values[a, b] if a < b else 1 - values[b, a]

    fractional = {pair for pair, value in values.items() if value == HALF}
    parity = Parity(fractional)
    arcs, pairs = problem(width, labels)
    consistent = True

    for a, b, c in combinations(cells, 3):
        cycle = ((a, b), (b, c), (c, a))
        free = [(min(u, v), max(u, v), int(u > v)) for u, v in cycle if x(u, v) == HALF]
        if len(free) == 3:
            raise ValueError(f"all-half triangle on cells {a}, {b}, {c}")
        if len(free) == 2:
            (u, v, flip), (w, z, other_flip) = free
            if not parity.link((u, v), (w, z), 1 ^ flip ^ other_flip):
                consistent = False

    if not consistent:
        return None

    for a, b, c, d in pairs:
        # The four nonalternating local orders have a unique barycentric
        # decomposition of the four cross comparisons in the signed LP.
        weights = (x(b, c), 1 - x(a, d), x(a, c) - x(b, c), x(b, d) - x(b, c))
        assert all(weight in (0, HALF, 1) for weight in weights) and sum(weights) == 1
        options = ((a, b, c, d), (c, d, a, b), (a, c, d, b), (c, a, b, d))
        support = [order for order, weight in zip(options, weights) if weight]
        if len(support) == 1:
            continue
        rank = {cell: i for i, cell in enumerate(support[0])}
        free = sorted(pair for pair in combinations(sorted(rank), 2) if pair in fractional)
        first, *rest = free
        u, v = first
        for w, z in rest:
            xor = int((rank[u] < rank[v]) != (rank[w] < rank[z]))
            if not parity.link(first, (w, z), xor):
                return None

    # Every component can assign its root 0. Complement every free entry
    # for the second order, keeping fixed entries unchanged.
    choice = {pair: parity.find(pair)[1] for pair in fractional}
    orders = []
    for reflect in (0, 1):
        predecessors = [0] * len(cells)
        for (a, b), value in values.items():
            forward = choice[a, b] ^ reflect if (a, b) in choice else int(value)
            predecessors[b if forward else a] += 1
        order = tuple(sorted(cells, key=predecessors.__getitem__))
        assert [predecessors[v] for v in order] == list(cells)
        assert valid_order(order, arcs)
        orders.append(order)
    ranks = [{v: i for i, v in enumerate(order)} for order in orders]
    assert all(sum(rank[a] < rank[b] for rank in ranks) == 2 * value
               for (a, b), value in values.items())
    return tuple(orders)


def check():
    def average(first, second):
        ranks = [{v: i for i, v in enumerate(order)} for order in (first, second)]
        return [Fraction(sum(rank[a] < rank[b] for rank in ranks), 2)
                for a, b in combinations(range(len(first)), 2)]

    # Explicit midpoint of two physical width-two orders.
    first = (0, 1, 4, 5, 3, 2)
    second = (0, 4, 5, 1, 3, 2)
    result = midpoint("0010010", average(first, second))
    assert result is not None and set(result) == {first, second}

    # A nonintegral vertex of the fixed-strip LP for the arc-consistency fixture.
    width = 6
    labels = "100100111011101001110100011"
    upper = (5, 2, 1, 0, 3, 4, 10, 9, 6, 7, 8, 11)
    lower = (17, 14, 15, 16, 10, 9, 6, 12, 13, 7, 8, 11)
    merge_order = (17, 14, 15, 16, 5, 2, 1, 0, 3, 4, 10, 9, 6, 12, 13, 7, 8, 11)
    rank = {cell: i for i, cell in enumerate(merge_order)}
    table = ("1122", "1122", "1111", "1111", "0011", "0011")
    free = {(a, c): Fraction(int(value), 2)
            for a, row in zip(upper[:6], table)
            for c, value in zip(lower[:4], row)}
    values = [free.get((a, b), int(rank[a] < rank[b]))
              for a, b in combinations(range(3 * width), 2)]
    assert midpoint(labels, values) is None

    try:
        first = (0, 1, 4, 3, 5, 2, 8, 6, 7)
        second = (0, 1, 4, 3, 6, 5, 8, 7, 2)
        midpoint("001110100100", average(first, second))
    except ValueError as error:
        assert "all-half triangle" in str(error)
    else:
        raise AssertionError("all-half triangles must be reported")
    print("Verified a positive midpoint, the width-six hull exclusion, and the triangle guard.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?",
                        help="JSON with labels and upper_triangle entries")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        parser.error("verification requires Python assertions")
    if args.check and not args.file:
        check()
    elif args.file and not args.check:
        data = json.loads(args.file.read_text())
        print(json.dumps(midpoint(data["labels"], data["upper_triangle"])))
    else:
        parser.error("supply a JSON file or use --check")


if __name__ == "__main__":
    main()
