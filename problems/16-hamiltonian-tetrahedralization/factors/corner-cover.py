"""Check the unused-edge formula on actual supporting facets and their path covers."""

from itertools import combinations, groupby, pairwise, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from two_facets import facets


def primal_edges(faces):
    return {f & g for f, g in combinations(faces, 2) if len(f & g) == 2}


def runs(cover, apex):
    return [list(group) for row in cover
            for keep, group in groupby(row, key=lambda f: apex not in f) if keep]


def verify(faces, vertices, cover):
    flat = [f for row in cover for f in row]
    assert all(cover) and len(flat) == len(set(flat)) and set(flat) == set(faces)
    crossed = [f & g for row in cover for f, g in pairwise(row)]
    assert all(len(e) == 2 for e in crossed)
    unused = primal_edges(faces) - set(crossed)
    seen = {0}
    for _ in vertices:
        seen.update(v for edge in unused if not edge.isdisjoint(seen) for v in edge)
    assert seen == set(vertices) and len(unused) - len(vertices) + 1 == len(cover) - 1
    counts = []
    for v in vertices:
        ends = sum((v in row[0]) + (v in row[-1]) for row in cover)
        predicted = len(cover) + sum(v in e for e in unused) - ends
        actual = len(runs(cover, v))
        assert predicted == actual
        counts.append(actual)
    assert min(counts) <= len(cover) + 1
    return counts


def paths(faces):
    neighbors = [[j for j, g in enumerate(faces) if len(f & g) == 2] for f in faces]

    def grow(row, left):
        if not left:
            if row[0] < row[-1]:
                yield [faces[i] for i in row]
            return
        for j in neighbors[row[-1]]:
            if j in left:
                yield from grow(row + [j], left - {j})

    for i in range(len(faces)):
        yield from grow([i], set(range(len(faces))) - {i})


def split(row, mask):
    out = [[row[0]]]
    for i, f in enumerate(row[1:]):
        if mask & (1 << i):
            out.append([])
        out[-1].append(f)
    return out


def lift_cube_runs(faces, cover, apex):
    """Choose diagonals of actual square facets and test every successive contact."""
    edges = primal_edges(faces)
    for row in runs(cover, apex):
        choices = []
        for f in row:
            alternatives = []
            for a, b in combinations(sorted(f), 2):
                if frozenset((a, b)) in edges:
                    continue
                c, d = sorted(f - {a, b})
                pair = (frozenset((a, b, c, apex)), frozenset((a, b, d, apex)))
                alternatives.extend([pair, pair[::-1]])
            choices.append(alternatives)
        assert any(all(len(a & b) == 3 for a, b in pairwise([t for pair in selection for t in pair]))
                   for selection in product(*choices))


def main():
    points = [(4, 0, 0), (2, 3, 0), (-2, 3, 0), (-4, 0, 0), (-2, -3, 0), (2, -3, 0),
              (0, 0, 5), (0, 0, -5)]
    faces = [frozenset((p, i, (i + 1) % 6)) for p in [6, 7] for i in range(6)]
    assert set(facets(points)) == set(faces)
    vertices = range(8)
    row = [faces[i] for i in (0, 1, 2, 3, 9, 10, 4, 5, 11, 6, 7, 8)]
    assert verify(faces, vertices, [row]) == [2] * 8
    for mask in range(1 << 11):
        verify(faces, vertices, split(row, mask))
    best = [len(row)] * 8
    num_paths = 0
    for other in paths(faces):
        counts = verify(faces, vertices, [other])
        best = [min(a, b) for a, b in zip(best, counts)]
        num_paths += 1
    assert best == [1] * 8
    print(f"Hexagonal bipyramid: 2 runs at each apex for the given order; "
          f"minimum over {num_paths} undirected Hamiltonian orders is 1 at each apex. "
          "All 2048 cuts of the given path satisfy the cover formula.")

    cube = list(product((0, 1), repeat=3))
    square_faces = facets(cube)
    assert len(square_faces) == 6 and all(len(f) == 4 for f in square_faces)
    first = next(paths(square_faces))
    for mask in range(1 << 5):
        cover = split(first, mask)
        verify(square_faces, vertices, cover)
        for v in vertices:
            lift_cube_runs(square_faces, cover, v)
    print("Cube: all 32 cuts pass on the six true square facets; "
          "every retained interval lifts to a tetrahedron path at every apex.")

    for invalid in ([row[:-1]], [row, [row[0]]], [[row[0], row[6], *row[2:6], row[1], *row[7:]]]):
        try:
            verify(faces, vertices, invalid)
        except AssertionError:
            continue
        raise AssertionError("invalid path cover passed")


if __name__ == "__main__":
    main()
