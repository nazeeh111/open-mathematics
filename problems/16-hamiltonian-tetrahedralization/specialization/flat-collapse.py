"""A nearby Hamiltonian cycle whose specialization at one flat hexagon has three leaves."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
oracle = run_path(str(HERE.parent / "obstruction" / "enumerate.py"))
verify = run_path(str(HERE.parent / "hard-search" / "verify.py"))["check"]
orient = oracle["orient"]

POINTS = [(0, 0, 0), (50, -1, 0), (100, 0, 0), (51, 51, 0),
          (0, 100, 0), (-1, 50, 0), (67, 66, 100), (-34, 67, 101),
          (66, -35, 103)]
HEIGHTS = (54, -63, -61, -37, 88, 31, 0, 0, 0)


def cells(words):
    return [tuple(map(int, w)) for w in words.split()]


CYCLE = cells("0246 2346 2345 1235 0125 0128 0268 0678 0467 0457 0245")
ALTERNATIVE = cells("0126 0236 0346 0456 4567 0567 0167 0178 1678 1268")


def facets(points):
    result = set()
    for f in combinations(range(len(points)), 3):
        values = [orient(*(points[i] for i in f), p) for p in points]
        if min(values) == 0 < max(values) or min(values) < 0 == max(values):
            result.add(tuple(i for i, d in enumerate(values) if not d))
    return result


def determinant(points, cell):
    return orient(*(points[i] for i in cell))


def check_target(mesh, hull, all_cells, compatible):
    idx = [all_cells.index(t) for t in mesh]
    assert all(j in compatible[i] for i, j in combinations(idx, 2))
    # A fixed boundary fan permits an independent hull-volume calculation.
    triangles = [f for f in hull if len(f) == 3]
    triangles.extend((0, i, i + 1) for i in range(1, 5))
    volume = sum(abs(determinant(POINTS, (*f, 0))) for f in triangles)
    assert sum(abs(determinant(POINTS, c)) for c in mesh) == volume


def main():
    hull = facets(POINTS)
    hexagon = tuple(range(6))
    assert [f for f in hull if len(f) != 3] == [hexagon]
    # This is 1000 times the perturbed configuration at parameter 1.
    lifted = [(1000*x, 1000*y, 1000*z + h)
              for (x, y, z), h in zip(POINTS, HEIGHTS)]
    for four in combinations(range(9), 4):
        a, b = determinant(POINTS, four), determinant(lifted, four)
        assert (a == 0) == (max(four) < 6)
        assert b != 0 and a*b >= 0
    verify(lifted, facets(lifted), CYCLE, cycle=True)

    live = [t for t in CYCLE if determinant(POINTS, t)]
    slivers = [t for t in CYCLE if t not in live]
    tets, compatible, _, _ = oracle["complex_data"](POINTS)
    check_target(live, hull, tets, compatible)
    contacts = [set(a) & set(b) for a in live for b in slivers
                if len(set(a) & set(b)) == 3]
    assert len(contacts) == 4
    degrees = {v: sum(len(set(v) & set(w)) == 3 for w in live) for v in live}
    assert {v for v, d in degrees.items() if d == 1} == set(cells("2346 0457 0128"))
    assert oracle["path_in_dual"](live) is None
    check_target(ALTERNATIVE, hull, tets, compatible)
    assert all(len(set(a) & set(b)) == 3 for a, b in zip(ALTERNATIVE, ALTERNATIVE[1:]))
    print("126 determinant signs; nearby 11-cell cycle; 4 slivers and 4 contacts;")
    print("7 surviving cells with 3 leaves; alternative 10-cell Hamiltonian mesh.")


if __name__ == "__main__":
    main()
