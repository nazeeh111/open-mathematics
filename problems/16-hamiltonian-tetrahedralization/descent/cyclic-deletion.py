"""Close the seven-vertex blocked deletion to a Hamiltonian cycle by stacking on an edge."""

from itertools import combinations, pairwise, product
from pathlib import Path
from runpy import run_path

source = run_path(str(Path(__file__).with_name("schoenhardt-deletion.py")))
raw, path = source["points"], [frozenset(t) for t in source["witness"]]
facets, orient = source["facets"], source["enum"]["orient"]


def hull(vertices):
    return {frozenset(t) for t in facets(vertices)}


def main():
    original = [tuple(1000 * x for x in p) for p in raw]
    first, last = frozenset((0, 3, 4)), frozenset((0, 2, 3))
    # A small outward displacement from the middle of edge 03.
    midpoint = tuple((a + b) // 2 for a, b in zip(original[0], original[3]))
    direction = tuple(
        7 * midpoint[i] // 1000 - sum(p[i] for p in raw) for i in range(3)
    )
    for jitter in product(range(-2, 3), repeat=3):
        w = tuple(a + b + c for a, b, c in zip(midpoint, direction, jitter))
        pts = original + [w]
        if not all(
            orient(*(pts[i] for i in quad)) for quad in combinations(range(8), 4)
        ):
            continue
        expected = hull(original) - {first, last}
        new = {
            frozenset((7, *e))
            for t in [first, last]
            for e in combinations(t, 2)
            if set(e) != {0, 3}
        }
        if hull(pts) == expected | new:
            break
    else:
        raise AssertionError("no strict realization")
    cycle = path + [last | {7}, first | {7}]
    assert len(set(cycle)) == 12 and all(
        len(a & b) == 3 for a, b in pairwise(cycle + [cycle[0]])
    )
    assert {v for c in cycle if 6 in c for v in c} - {0, 1, 2, 6} == {3, 4, 5}
    retained = {c for c in cycle if 6 not in c}
    # The restriction removes label 6; translate the new local label 6 back to 7.
    smaller = source["all_meshes"](pts[:6] + [w])
    completions = [
        {frozenset(7 if i == 6 else i for i in t) for t in mesh} for mesh in smaller
    ]
    assert not any(retained <= mesh for mesh in completions)
    print(
        "New integer point:",
        w,
        "; 12-cell cycle; all",
        len(smaller),
        "smaller meshes exclude the retained set.",
    )


if __name__ == "__main__":
    main()
