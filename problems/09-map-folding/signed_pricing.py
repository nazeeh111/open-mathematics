"""Reduction from Feedback Arc Set to optimizing weighted signed crossings."""

from itertools import permutations

from closure import problem
from orientation_profiles import encode, stamp
from longitudinal_code import valid_order


def instance(vertex_count, digraph):
    """Return fixed MV labels and ordered pairs of directed top-row hinges."""
    k = vertex_count
    if k < 1 or any(a == b or not (0 <= a < k and 0 <= b < k) for a, b in digraph):
        raise ValueError("expected loop-free arcs on 0 through k-1")
    width = 2 * (k + 1)
    labels = encode((1,) * width, tuple(c % 2 for c in range(width-1)))
    weights = [(i, k, 2 * len(digraph) + 1) for i in range(k)]
    weights += [(a, b, 1) for a, b in digraph]
    return width, labels, weights


def score(order, weights):
    rank = {cell: i for i, cell in enumerate(order)}
    value = 0
    for i, j, w in weights:
        a, b = rank[2*i], rank[2*i+1]
        c, d = rank[2*j], rank[2*j+1]
        value += w * (int(a < c < b < d) - int(c < a < d < b))
    return value


def check():
    for k, arcs in [(2, [(1, 0)]), (3, [(0, 1), (1, 2), (2, 0)]),
                    (3, [(2, 1), (2, 0), (1, 0)])]:
        width, labels, weights = instance(k, arcs)
        directed, _ = problem(width, labels)
        top = [(a, b) for a, b, _ in directed if max(a, b) < width]
        best = max(sum(p.index(a) < p.index(b) for a, b in arcs)
                   for p in permutations(range(k)))
        expected = k * (2*len(arcs)+1) + 2*best - len(arcs)
        optimum = max(score(p, weights) for p in permutations(range(width))
                      if all(p.index(a) < p.index(b) for a, b in top))
        assert optimum == expected
        for p in permutations(range(k)):
            sources = [2*i for i in p] + [2*k]
            targets = [2*i+1 for i in p] + [2*k+1]
            order = sources + targets
            # The middle row has reversed arrows. The last row repeats the first.
            order += [width+c for c in targets+sources]
            order += [2*width+c for c in sources+targets]
            rank = {v: i for i, v in enumerate(order)}
            assert all(rank[a] < rank[b] for a, b, _ in directed)
        arrows = tuple(col % 2 == 0 for col in range(width - 1))
        for first in range(width - 2):
            for last in range(first + 2, width):
                for forward in (False, True):
                    cut = next(i for i in range(first, last) if arrows[i] == forward)
                    left = stamp(range(cut, -1, -1), arrows)
                    right = stamp(range(cut+1, width), arrows)
                    row = left+right if forward else right+left
                    order = row + [width+c for c in reversed(row)] + [2*width+c for c in row]
                    assert (order.index(first) < order.index(last)) == forward
                    assert valid_order(order, directed)
        print(f"{k} source vertices, {len(arcs)} arcs: verified optimum {optimum}.")


if __name__ == "__main__":
    check()
