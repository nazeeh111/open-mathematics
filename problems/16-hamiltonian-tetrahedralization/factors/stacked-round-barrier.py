"""Check the protected groups and positive paths in the stacking-round separation."""

from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parents[1]
shared = run_path(str(root / "gluing/shared-seams.py"))
from deletion84 import find_path


def stack(group, face, v):
    assert face in group
    group.remove(face)
    group.update(frozenset((*e, v)) for e in combinations(face, 2))


def can_cross_punctured_patch(patch, removed, outside):
    """A single visit covering this punctured disk must join two distinct ports."""
    faces = sorted(patch - {removed}, key=sorted)
    adj = [{j for j, g in enumerate(faces) if len(f & g) == 2} for f in faces]
    ports = [i for i, f in enumerate(faces) if any(len(f & g) == 2 for g in outside)]
    nodes = set(range(len(faces)))

    def visit(v, end, remaining):
        if v == end:
            return not remaining
        available = remaining | {v}
        # All remaining internal path vertices need two neighbors on the suffix.
        if any(len(adj[i] & available) < 2 for i in remaining - {end}):
            return False
        return any(visit(w, end, remaining - {w}) for w in adj[v] & remaining)

    return any(visit(a, b, nodes - {a}) for a, b in combinations(ports, 2))


def main():
    _, patches, _ = shared["build"]()
    core = frozenset((0, 1, 2))
    boxes = [sorted(p, key=sorted) for p in patches[:3]] + [[core]]
    faces = set().union(*boxes)
    guards = patches[:3] + [{frozenset((-1,))}]

    def verified(groups, q):
        p = find_path(groups, guards, q)
        if p:
            fs = {f for box in groups for f in box if q not in f}
            assert (
                set(p) == fs
                and len(p) == len(fs)
                and all(len(a & b) == 2 for a, b in pairwise(p))
            )
        return p

    assert len(faces) == 112 and len(verified(boxes, 8)) == 108
    eligible = {
        f for f in faces if verified([[t for t in b if t != f] for b in boxes], -1)
    }
    # Independent negative check: the other two intact patches demand the
    # global endpoints. Only three crossings are possible here, so the
    # punctured patch would have to be covered by one internal visit.
    for patch in patches[:3]:
        crossable = {
            f for f in patch if can_cross_punctured_patch(patch, f, faces - patch)
        }
        assert len(crossable) == 23 and crossable == eligible & patch
    assert core not in eligible and len(eligible) == 69
    f = min(eligible, key=sorted)
    path = verified([[t for t in b if t != f] for b in boxes], -1)

    # Build a positive two-round certificate: expand each actual visited node
    # into its three corners in a path between its old pair of neighbors.
    def expand(fs, order, top, start):
        next_faces = {}
        new_order = []
        for j, g in enumerate(sorted(fs, key=sorted), start):
            next_faces[g] = [frozenset((*e, j)) for e in combinations(sorted(g), 2)]
        for j, g in enumerate(order):
            cells = next_faces[g]
            near = [order[i] & g for i in (j - 1, j + 1) if 0 <= i < len(order)]
            ends = [next(t for t in cells if edge <= t) for edge in near]
            if len(ends) == 1:
                free = next(t for t in cells if t != ends[0])
                ends = [free] + ends if j == 0 else ends + [free]
            (middle,) = set(cells) - set(ends)
            new_order.extend([ends[0], middle, ends[1]])
        return set().union(*next_faces.values()), new_order, next_faces[top]

    base_labels = sorted(set().union(*faces))
    first, stage, sub = expand(faces, path, f, max(base_labels) + 1)
    (tip,) = set().union(*sub) - f
    second, positive, _ = expand(
        first, stage, sub[0], max(base_labels) + 1 + len(faces)
    )
    disk = {t for t in second if tip not in t}
    missing = disk - set(positive)
    assert len(missing) == 3 and len(set(positive)) == len(positive)
    assert all(len(x & y) == 2 for x, y in pairwise(positive))
    neighbors = [set(p for p in positive if len(p & t) == 2) for t in missing]
    assert all(len(n) == 1 for n in neighbors) and len(set().union(*neighbors)) == 3
    print(
        f"58-point base, 69 eligible facets; double stacking: {len(positive)} cells on path and 3 leaves."
    )

    groups = {}
    v = max(base_labels) + 1
    for F in sorted(faces, key=sorted):
        a, b, _ = sorted(F, key=lambda vertex: (vertex != 8, vertex))
        part = {F}
        t, s = v, v + 1
        v += 2
        stack(part, F, t)
        stack(part, frozenset((a, b, t)), s)
        if F in eligible:
            corner = b if a == 8 else a
            stack(part, frozenset((t, corner, s)), v)
            v += 1
        groups[F] = part
    vertices = set().union(*(set().union(*g) for g in groups.values()))
    assert len(vertices) == 351
    unprotected_counts = [0, 0]
    for q in vertices:
        vulnerable = [
            F
            for F, g in groups.items()
            if not any(q not in t and len(t & F) < 2 for t in g)
        ]
        assert len(vulnerable) <= 1 and not set(vulnerable) & eligible
        unprotected_counts[len(vulnerable)] += 1
    assert unprotected_counts == [265, 86]
    print(
        "351 vertices; for every apex at most one group has no protected triangle, and it is ineligible."
    )


if __name__ == "__main__":
    main()
