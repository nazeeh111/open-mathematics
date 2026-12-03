"""Exact fixture for a boundary-edge expansion that cannot preserve its host mesh."""

from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
ORACLE = run_path(str(ROOT / "obstruction" / "enumerate.py"))
verify_path = run_path(str(ROOT / "hard-search" / "verify.py"))["check"]
orient = ORACLE["orient"]

# All coordinates scaled by 300, so every determinant is integral.
POINTS = {
    "p": (0, 0, 300), "q": (0, 0, -300),
    "x": (300, -300, 0), "u": (600, -300, 0), "v": (600, 300, 0),
    "y": (300, 300, 0), "z": (-300, 0, 0),
    "L": (300, -201, 101), "R": (300, 201, -101),
}
HOST = ("Lpxu", "pqxu", "pquv", "pqvy", "Rqvy")
EXTRA = ("pqxz", "pqyz")
PENDANT = ("Lpxu", "pxuv", "qxuv", "pxvy", "qxvy",
           "Rqvy", "pqxy", "pqxz", "pqyz")


def simplex(names, word):
    return tuple(sorted(names.index(c) for c in word))


def hull_faces(points):
    faces = set()
    for tri in combinations(range(len(points)), 3):
        values = [orient(*(points[i] for i in tri), point) for point in points]
        if min(values) == 0 < max(values) or min(values) < 0 == max(values):
            assert values.count(0) == 3, "expected a strictly triangular facet"
            faces.add(tri)
    return faces


def main():
    small = "pqxuvyLR"
    host_path = [simplex(small, c) for c in HOST]
    points = [POINTS[c] for c in small]
    verify_path(points, hull_faces(points), host_path)

    full = "pqxuvyzLR"
    points = [POINTS[c] for c in full]
    boundary = hull_faces(points)
    tets, compatible, internal, incident = ORACLE["complex_data"](points)

    def check_mesh(words):
        cells = [simplex(full, word) for word in words]
        indices = [tets.index(c) for c in cells]
        assert all(j in compatible[i] for i, j in combinations(indices, 2))
        faces = Counter(f for c in cells for f in combinations(c, 3))
        assert {f for f, n in faces.items() if n == 1} == boundary
        assert set(faces.values()) == {1, 2}
        volumes = [abs(orient(*(points[i] for i in c))) for c in cells]
        assert sum(volumes) == sum(abs(orient(*(points[i] for i in f), points[0]))
                                   for f in boundary)
        return indices

    check_mesh(PENDANT)
    combined = check_mesh(HOST + EXTRA)
    host = combined[:len(HOST)]
    permissible = set.intersection(*(compatible[i] for i in host))
    assert permissible == set(combined[len(HOST):])
    assert ORACLE["path_in_dual"]([tets[i] for i in combined]) is None

    # Check that a free change of the host does allow a spanning path.
    for indices in ORACLE["triangulations"](compatible, internal, incident):
        path = ORACLE["path_in_dual"]([tets[i] for i in indices])
        if path:
            verify_path(points, boundary, path)
            print("Unique host-preserving extension: 7 cells, no spanning path.")
            print("Verified path on a different full mesh:",
                  " ".join("".join(full[i] for i in c) for c in path))
            return
    raise AssertionError("missing unrestricted positive witness")


if __name__ == "__main__":
    main()
