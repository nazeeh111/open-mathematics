"""Enumerate local Eulerian supports of a flipped triangular bipyramid."""
from collections import Counter
from itertools import combinations


def partitions(items):
    """Each partition into positive even blocks once, by its first block."""
    if not items:
        yield ()
        return
    first, *other = items
    for n in range(1, len(other) + 1, 2):
        for rest in combinations(other, n):
            block = (first,) + rest
            remaining = tuple(x for x in other if x not in rest)
            for tail in partitions(remaining):
                yield (block,) + tail


def fills(blocks, owners, local_edges):
    """Return the internal edge sets and local repeat counts that work."""
    boundary = [(owners[p], 3+i) for i, block in enumerate(blocks) for p in block]
    result = {}
    for size in range(4):
        for choice in combinations(local_edges, size):
            edges = boundary + list(choice)
            degree = Counter(x for pair in edges for x in pair)
            if any(degree[x] not in (2, 4) for x in range(3)):
                continue
            seen = {0}
            while True:
                new = {v for e in edges if any(w in seen for w in e) for v in e}
                if new == seen:
                    break
                seen = new
            if len(seen) == len(blocks) + 3:
                result[choice] = sum(degree[x] == 4 for x in range(3))
    return result


def geometric_example():
    import json
    from pathlib import Path
    from trail_sink import ORACLE, SEARCH

    points = json.loads(Path(__file__).with_name("trail-sink.json").read_text())["points"]
    cells = [(0,1,3,4), (0,1,3,5), (0,1,4,6), (0,2,3,4),
             (0,2,4,6), (0,2,6,7), (1,3,4,5), (2,4,6,7)]
    tets, compatible, interior, incidence = ORACLE["complex_data"](points)
    target = tuple(tets.index(c) for c in cells)
    assert target in ORACLE["triangulations"](compatible, interior, incidence)
    neighbors = SEARCH["dual"](cells)
    assert neighbors == [{1,2,3,6}, {0,6}, {0,4}, {0,4},
                         {2,3,5,7}, {4,7}, {0,1}, {4,5}]
    assert ORACLE["path_in_dual"](cells) is None
    replacements = SEARCH["Geometry"](points).flip(cells[4], cells[2])
    assert set(replacements) == {(0,1,2,4), (1,2,4,6), (0,1,2,6)}
    new = [t for i,t in enumerate(cells) if i not in (4,2)] + replacements
    path = ORACLE["path_in_dual"](new)
    assert path and len(set(path)) == len(new)
    print("Eight-vertex witness: strict flip turns eight cells into nine with a Hamiltonian path.")


def main():
    # The first three ports belong to A. Additional ports belong to B.
    # A port at label i is now attached to the i-th new cell.
    triangle = ((0, 1), (0, 2), (1, 2))
    for owners, pairing, cheap, full in (
        ((0, 1, 2, 0), ((0, 3), (1, 2)), ((1, 2),), triangle[:2]),
        ((0, 1, 2, 0, 1, 2), ((0, 3), (1, 4), (2, 5)), (), triangle),
    ):
        counts = Counter()
        for blocks in partitions(tuple(range(len(owners)))):
            options = fills(blocks, owners, triangle)
            obstructed = any(pair in blocks for pair in pairing)
            expected = {full: len(full) if len(owners) == 6 else 1}
            if not obstructed:
                expected[cheap] = 0
            assert options == expected, (blocks, options, expected)
            counts[min(options.values())] += 1
        print(f"{len(owners)} ports, partitions by minimum local repeats: {dict(sorted(counts.items()))}")


if __name__ == '__main__':
    main()
    geometric_example()
