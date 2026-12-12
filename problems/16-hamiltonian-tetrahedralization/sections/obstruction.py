"""Enumerate oriented fillings and test prescribed exterior connections exactly."""

from collections import Counter, defaultdict
from itertools import combinations

from geometry import det, facets, initial, oriented, outer, pattern, sign

# There are four collinearities in projections, with the original positions retained.
WITNESS = [
    (0, 0, 0), (13893, 0, 0), (0, 13893, 0), (0, 0, 13893),
    (4125, 6468, 4125), (-825, 4125, 6468), (4210, -842, 4210), (6315, 4210, -842),
]
BRANCH = (1, 0, 0, 1)


def fillings(chi, boundary):
    """Cover oriented faces. A boundary face starts with its outside side filled."""
    candidates = defaultdict(list)
    faces = {}
    for c, d in chi.items():
        if d:
            faces[c] = set(oriented(c, d))
            for f in faces[c]:
                candidates[f].append(c)
    occupied = {(f, -d) for f, d in boundary.items()}

    def visit(todo, stack):
        if not todo:
            yield tuple(stack)
            return
        best = None
        for slot in sorted(todo):
            options = [c for c in candidates[slot] if not (faces[c] & occupied)]
            if not options:
                return
            if best is None or len(options) < len(best):
                best = options
        for c in best:
            remaining = todo - faces[c]
            for f, d in faces[c] - todo:
                remaining.add((f, -d))
            occupied.update(faces[c])
            yield from visit(remaining, stack + [c])
            occupied.difference_update(faces[c])

    yield from visit(set(boundary.items()), [])


def augmented(cells, marks):
    g = [set() for _ in range(len(cells) + len(marks))]
    for i, j in combinations(range(len(cells)), 2):
        if len(set(cells[i]) & set(cells[j])) == 3:
            g[i].add(j)
            g[j].add(i)
    for i, pair in enumerate(marks, len(cells)):
        for f in pair:
            j, = [r for r, t in enumerate(cells) if set(f).issubset(t)]
            g[i].add(j)
            g[j].add(i)
    return g


def reason(graph):
    """Every cycle uses both edges at every vertex of available degree two."""
    g = [s.copy() for s in graph]
    while True:
        if any(len(r) < 2 for r in g):
            return "degree"
        changed = False
        for i, adj in enumerate(g):
            required = [j for j in adj if len(g[j]) == 2]
            if len(required) > 2:
                return "conflict"
            if len(required) == 2 and len(adj) > 2:
                for j in adj - set(required):
                    g[i].remove(j)
                    g[j].remove(i)
                changed = True
        if not changed:
            break
    seen, todo = set(), {0}
    while todo:
        seen |= todo
        todo = set().union(*(g[i] for i in todo)) - seen
    if len(seen) < len(g):
        return "disconnected"
    return None


def cycle(graph):
    """Independent exhaustive cycle search on the original available edges."""
    start = min(range(len(graph)), key=lambda i: len(graph[i]))

    def go(u, remaining):
        if not remaining:
            return start in graph[u]
        return any(go(v, remaining - {v}) for v in graph[u] & remaining)

    return go(start, set(range(len(graph))) - {start})


def census(verify_pairs=True):
    P = WITNESS
    chi = {t: sign(det(P, *t)) for t in combinations(range(8), 4)}
    boundary = outer(initial(4), chi)
    assert set(boundary) == facets(P)
    assert {t for t in chi if not chi[t]} == {
        (0, 2, 4, 6), (1, 3, 5, 7), (2, 5, 6, 7), (3, 4, 6, 7)
    }
    vol = sum(abs(det(P, 0, *f)) for f in boundary)
    assert vol == 3325077139923
    masks = set()
    hist, failures = Counter(), Counter()
    if verify_pairs:
        import sys
        from pathlib import Path
        sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "covers"))
        from verify import compatible
    for t in fillings(chi, boundary):
        masks.add(frozenset(t))
        assert outer(t, chi) == boundary
        assert sum(abs(det(P, *c)) for c in t) == vol
        if verify_pairs:
            assert all(compatible(a, b, P) for a, b in combinations(t, 2))
        h = augmented(t, pattern(BRANCH))
        why = reason(h)
        assert why and not cycle(h)
        hist[len(t)] += 1
        failures[why] += 1
    assert len(masks) == sum(hist.values()) == 85
    assert [hist[i] for i in range(5, 14)] == [1, 4, 12, 16, 20, 16, 9, 6, 1]
    kept = [sum(not (m & set(subset)) for m in masks)
            for j in range(3)
            for subset in combinations([(0, 4, 5, 7), (1, 4, 5, 6)], j)]
    assert kept == [85, 77, 77, 70]
    print("Eight-vertex local exclusion", len(masks), "fillings, zero cycles")
    print("Sizes", sorted(hist.items()), "after sign specializations", kept)
    print("Degree and connectivity filter", dict(failures))
    return masks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    census()
