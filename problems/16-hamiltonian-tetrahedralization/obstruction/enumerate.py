"""Enumerate vertex tetrahedralizations of a small convex rational configuration."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path


def minimal_dependence(points):
    """Return signs of the unique dependence, only for an affine circuit."""
    rows = [list(row) for row in zip(*[(1, *p) for p in points])]
    cols = len(points)
    pivots = []
    for col in range(cols):
        i = len(pivots)
        pivot = next((j for j in range(i, len(rows)) if rows[j][col]), None)
        if pivot is None:
            continue
        rows[pivot], rows[i] = rows[i], rows[pivot]
        scale = rows[i][col]
        rows[i] = [Fraction(x) / scale for x in rows[i]]
        for j in range(len(rows)):
            if j != i and rows[j][col]:
                factor = rows[j][col]
                rows[j] = [x - factor * y for x, y in zip(rows[j], rows[i])]
        pivots.append(col)
    if len(pivots) != cols - 1:
        return None
    free = next(iter(set(range(cols)) - set(pivots)))
    vec = [1] * cols
    for i, col in enumerate(pivots):
        vec[col] = -rows[i][free]
    return vec if all(vec) else None


def orient(p, q, r, s):
    a, b, c = ([y - x for y, x in zip(t, p)] for t in (q, r, s))
    return sum(a[i] * (b[(i+1)%3] * c[(i+2)%3] - b[(i+2)%3] * c[(i+1)%3])
               for i in range(3))


def complex_data(points):
    vertices = range(len(points))
    tets = [t for t in combinations(vertices, 4) if orient(*(points[i] for i in t))]
    if not tets:
        raise ValueError("expected full affine dimension three")
    circuits = []
    for size in range(2, min(len(points), 5) + 1):
        for support in combinations(vertices, size):
            vec = minimal_dependence([points[i] for i in support])
            if vec is None:
                continue
            left = {i for i, a in zip(support, vec) if a > 0}
            right = set(support) - left
            if min(len(left), len(right)) == 1:
                raise ValueError("points must be distinct extreme vertices")
            circuits.extend(((left, right), (right, left)))
    sets = [set(t) for t in tets]
    compatible = [
        {j for j, b in enumerate(sets) if j != i and
         not any(positive <= a and negative <= b for positive, negative in circuits)}
        for i, a in enumerate(sets)
    ]
    interior = []
    incidence = {}
    for i, t in enumerate(tets):
        faces = set()
        for f in combinations(t, 3):
            a, b, c = (points[k] for k in f)
            signs = [orient(a, b, c, p) for p in points]
            if min(signs) < 0 < max(signs):
                faces.add(f)
                incidence.setdefault(f, set()).add(i)
        interior.append(faces)
    return tets, compatible, interior, incidence


def triangulations(compatible, interior, incidence):
    def extend(chosen, available, exposed):
        if not exposed:
            yield tuple(sorted(chosen))
            return
        options = min((available & incidence[f] for f in sorted(exposed)), key=len)
        for j in sorted(options):
            yield from extend(chosen + (j,), available & compatible[j], exposed ^ interior[j])
    for i, options in enumerate(compatible):
        yield from extend((i,), {j for j in options if j > i}, interior[i])


def path_in_dual(tets):
    vertices = range(len(tets))
    neighbors = [{j for j in vertices if len(set(t) & set(tets[j])) == 3} for t in tets]
    def extend(path, remaining):
        if not remaining:
            return path
        for j in sorted(neighbors[path[-1]] & remaining):
            witness = extend(path + [j], remaining - {j})
            if witness is not None:
                return witness
        return None
    for i in vertices:
        witness = extend([i], set(vertices) - {i})
        if witness is not None:
            return [tets[j] for j in witness]
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("points", nargs="?", type=Path,
                        help="JSON array of triples, integers or quoted rational numbers (default unit cube)")
    args = parser.parse_args()
    data = json.loads(args.points.read_text()) if args.points else list(product((0, 1), repeat=3))
    if any(len(p) != 3 or any(type(x) not in (int, str) for x in p) for p in data):
        raise ValueError("coordinates must be integers or rational strings in triples")
    points = [tuple(map(Fraction, p)) for p in data]
    tets, compatible, interior, incidence = complex_data(points)
    counts = Counter()
    examples = {}
    for labeled in triangulations(compatible, interior, incidence):
        cells = [tets[i] for i in labeled]
        path = path_in_dual(cells)
        label = "hamiltonian" if path else "nonhamiltonian"
        counts[len(cells), label] += 1
        examples.setdefault(label, path or cells)
    summary = {k: {label: counts[k, label] for label in ("hamiltonian", "nonhamiltonian")}
               for k in sorted({k for k, _ in counts})}
    print(json.dumps({"counts_by_tetrahedra": summary, "examples": examples}, indent=2))


if __name__ == "__main__":
    main()
