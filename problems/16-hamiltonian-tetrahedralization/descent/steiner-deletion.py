"""Check a degree-six interior Steiner point in a Hamiltonian cycle mesh."""

from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

model = run_path(str(Path(__file__).with_name("schoenhardt-deletion.py")))
orient = model["enum"]["orient"]


def main():
    original = [tuple(100 * t for t in p) for p in model["points"][:6]]
    points = original + [(1, 1, 1)]

    def det(labels):
        return orient(*(points[i] for i in labels))

    assert all(det(f) for f in combinations(range(7), 4))
    hull = model["facets"](points)
    assert set(hull) == set(model["facets"](original))
    cells = model["witness"] + [(0, 1, 2, 6)]
    order = [0, 1, 2, 9, 8, 10, 5, 6, 7, 3, 4]
    assert sorted(order) == list(range(len(cells)))
    sets = [frozenset(cells[i]) for i in order]
    assert all(len(a & b) == 3 for a, b in pairwise(sets + [sets[0]]))
    # Radon partitions in general position: singleton sides are possible
    # because label 6 is strictly inside the hull of the other labels.
    for labels in combinations(range(7), 5):
        cof = [(-1) ** i * det(labels[:i] + labels[i + 1 :]) for i in range(5)]
        plus = frozenset(v for v, h in zip(labels, cof) if h > 0)
        minus = frozenset(labels) - plus
        assert not any(plus <= a and minus <= b for a in sets for b in sets if a != b)
    volume = sum(abs(det(c)) for c in cells)
    hull_volume = sum(abs(det((*f, 6))) for f in hull)
    assert volume == hull_volume > 0
    nbrs = set().union(*(c - {6} for c in sets if 6 in c))
    assert nbrs == set(range(6))
    frozen = {tuple(sorted(c)) for c in sets if 6 not in c}
    options = model["all_meshes"](original)
    assert (
        frozen == model["horns"]
        and len(options) == 6
        and not any(frozen <= t for t in options)
    )
    print(
        f"Interior degree 6, {len(cells)} cells in a cycle, exact six-times-volume {volume}."
    )
    print("None of the six vertex-only meshes retains all three exterior cells.")


if __name__ == "__main__":
    main()
