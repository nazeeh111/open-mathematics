"""Enumerate three-arm triangulations using at most two interior edges."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from runpy import run_path


def enumerate_bounded(points, orient, max_edges=2):
    vertices = range(len(points))
    cells = list(combinations(vertices, 4))
    volumes = {cell: orient(cell) for cell in cells}
    if not all(volumes.values()):
        raise ValueError("this checker requires general position")

    def signed_volume(face, opposite):
        cell = tuple(sorted((*face, opposite)))
        sign = (-1) ** sum(v > opposite for v in face)
        return sign * volumes[cell]

    def owners_side(face, vertex):
        return 1 if signed_volume(face, vertex) > 0 else -1

    faces = list(combinations(vertices, 3))
    boundary = {
        face for face in faces
        if len({owners_side(face, v) for v in vertices if v not in face}) == 1
    }
    hull_edges = {edge for face in boundary for edge in combinations(face, 2)}
    diagonals = sorted(set(combinations(vertices, 2)) - hull_edges)
    hull_volume = sum(abs(signed_volume(face, 0)) for face in boundary if 0 not in face)

    edges_needed = {}
    incident = {}
    buckets = defaultdict(list)
    for cell in cells:
        missing = frozenset(set(combinations(cell, 2)) - hull_edges)
        if len(missing) > max_edges:
            continue
        edges_needed[cell] = missing
        buckets[missing].append(cell)
        incident[cell] = {
            face: owners_side(face, opposite)
            for opposite in cell
            for face in [tuple(v for v in cell if v != opposite)]
        }

    circuits = {}
    # General position makes every affine circuit a five-vertex support.
    for support in combinations(vertices, 5):
        positive = frozenset(
            v for i, v in enumerate(support)
            if (-1) ** i * volumes[support[:i] + support[i + 1:]] > 0
        )
        circuits[support] = positive, frozenset(support) - positive

    @lru_cache(None)
    def incompatible(first, second):
        a, b = set(first), set(second)
        for support in combinations(sorted(a | b), 5):
            positive, negative = circuits[support]
            if (positive <= a and negative <= b) or (negative <= a and positive <= b):
                return True
        return False

    def with_diagonals(diagonals_used):
        edge_count = len(diagonals_used)
        available = [
            cell
            for count in range(edge_count + 1)
            for subset in combinations(diagonals_used, count)
            for cell in buckets[frozenset(subset)]
        ]
        by_face_side = defaultdict(set)
        for cell in available:
            for face, side in incident[cell].items():
                by_face_side[face, side].add(cell)

        candidates = {}
        for face in boundary:
            candidates[face, 0] = by_face_side[face, -1] | by_face_side[face, 1]
        candidates.update(by_face_side)

        def extend(chosen, available, frontier, closed, volume, used):
            if not frontier:
                if volume == hull_volume and len(used) == edge_count:
                    yield frozenset(chosen)
                return
            options = min(
                (available & candidates.get(f, set()) for f in sorted(frontier)),
                key=len,
            )
            for cell in sorted(options):
                new_open = frontier.copy()
                new_closed = closed.copy()
                for face, side in incident[cell].items():
                    if face in closed:
                        break
                    # Boundary faces need one owner. Interior faces open a
                    # requirement for an owner on the opposite side.
                    wanted = (face, 0 if face in boundary else side)
                    if wanted in new_open:
                        new_open.remove(wanted)
                        new_closed.add(face)
                    elif face not in boundary and (face, -side) not in new_open:
                        new_open.add((face, -side))
                    else:
                        break
                else:
                    new_volume = volume + abs(volumes[cell])
                    if new_volume <= hull_volume:
                        admissible = {
                            other for other in available - {cell}
                            if not incompatible(*sorted((cell, other)))
                        }
                        yield from extend(chosen + [cell], admissible, new_open,
                                          new_closed, new_volume, used | edges_needed[cell])

        yield from extend([], set(available), {(f, 0) for f in boundary}, set(), 0,
                          frozenset())

    for edge_count in range(max_edges + 1):
        for diagonals_used in combinations(diagonals, edge_count):
            yield from with_diagonals(diagonals_used)


def main():
    root = Path(__file__).resolve().parents[1]
    fixture = run_path(str(root / "descent/search/check.py"))
    meshes = set(enumerate_bounded(fixture["POINTS"], fixture["volume"]))
    counts = Counter((len(mesh), fixture["hamiltonian"](mesh)) for mesh in meshes)
    for size in sorted({size for size, _ in counts}):
        nonhamiltonian, hamiltonian = (counts[size, path] for path in (False, True))
        print(f"{size} cells: {nonhamiltonian} non-Hamiltonian, {hamiltonian} Hamiltonian")


if __name__ == "__main__":
    main()
