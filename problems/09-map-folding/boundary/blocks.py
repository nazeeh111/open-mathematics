"""Check the signs on the pieces of a divided list, using the original ranks.

Step i is the crease from column i to column i+1. A block includes both
endpoint steps. We recalculate the descendant forest after deleting steps
and test activity on the actual two-row submap in both orientations.
"""
from itertools import pairwise

from chain_example import wind
from closure import ORDER_32, ORDER_46, ORDER_136, THREE_BLOCKS
from divisions import divisions
from interiors import active
from returns import ORDER_54, ORDER_56, read
from shortcuts import Path
from starts import EIGHTEEN, TEN
from wide_example import insert_copy
from windows import ORDER, check_charge


def classify(path, indices):
    """Return all retained leaves, the internal omissions and the blocks."""
    v = tuple(indices)
    assert v and v == tuple(sorted(set(v))) and set(v) <= path.charge.keys()
    steps = tuple(path.charge)
    kept = set(v)
    leaves = [i for i in v if not kept.intersection(path.desc[i])]
    assert leaves and all(path.direction[i] < 0 for i in leaves)

    # This cut table uses the original subtrees, even for a new leaf.
    cuts = set(v) | {i+1 for i in v}
    w = {x: {p: wind(path, p, x) for p in v} for x in cuts}
    for p in leaves:
        assert len({w[x][p] for x in cuts}) == 1

    def available(x):
        return len({w[x][p] - (p < x) for p in v}) == 1

    assert available(v[0]) and available(v[-1]+1)
    holes = []
    for i, j in pairwise(v):
        assert w[i+1] == w[j] and available(i+1) == available(j)
        if any(i < p < j for p in steps):
            assert available(j)
            holes.append((i, j))

    boundaries = [k for k, i in enumerate(v) if available(i)] + [len(v)]
    blocks = []
    for a, b in pairwise(boundaries):
        i, j = v[a], v[b-1]
        assert v[a:b] == tuple(p for p in steps if i <= p <= j)
        inside = {i <= p <= j for p in leaves}
        assert len(inside) == 1
        same = inside.pop()
        left = w[i][i]
        right = w[j+1][i] - 1
        assert right == left - int(same)
        assert all(w[i][p] == left and w[j+1][p] == right+1 for p in v[a:b])

        rows = [row[i:j+2] for row in path.rows]
        original = Path(rows, path.direction[i])
        opposite = Path(rows, -path.direction[i])
        assert original.bits == opposite.bits
        assert active(original) == same and active(opposite) != same
        assert all(original.height[k]+opposite.height[k] == 1 for k in range(j+2-i))
        assert original.charge == {p-i: path.charge[p] for p in v[a:b]}
        assert opposite.charge == {p-i: -path.charge[p] for p in v[a:b]}
        blocks.append((i, j, "same" if same else "opposite"))
    assert sum(sign == "same" for _, _, sign in blocks) == 1
    return leaves, holes, blocks


def replay():
    total = lists = carried = changed = 0
    for path in (read(TEN, -1), read(EIGHTEEN), read(ORDER), read(ORDER_32),
                 check_charge(), read(ORDER_46), read(THREE_BLOCKS), read(ORDER_54),
                 read(ORDER_56), read(ORDER_136), read(insert_copy())):
        _, seen = divisions(path)
        lists += len(seen)
        count = 0
        for indices in seen:
            leaves, holes, blocks = classify(path, indices)
            count += len(blocks)
            carried += bool(holes)
            changed += any(path.desc[p] for p in leaves)
            if path.n == 24 and indices == (10, 12):
                assert leaves == [10] and wind(path, 10, 10) == 1
                assert blocks == [(10, 10, "same"), (12, 12, "opposite")]
            if path.n == 24 and indices == (7, 8, 14, 15):
                assert holes == [(8, 14)] and leaves == [14, 15]
                assert blocks == [(7, 7, "opposite"), (8, 8, "opposite"), (14, 15, "same")]
        print(f"Width {path.n}. {len(seen)} lists with positive steps. {count} blocks.")
        total += count
        if path.n == 24:
            assert (10, 12) in seen and (7, 8, 14, 15) in seen
    assert (lists, total, carried, changed) == (573, 1807, 444, 116)
    print(f"{lists} lists, {total} blocks. {carried} lists with omissions. {changed} with a new leaf.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
