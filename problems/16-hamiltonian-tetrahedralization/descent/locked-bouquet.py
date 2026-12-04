"""Exact two-petal flip obstruction and bounded flip search; Python 3."""
from functools import lru_cache
from itertools import combinations

points = [
    (0, 0, 0), (2, -1, 4), (2, 1, 4), (-2, 1, 4), (-2, -1, 4),
    (3, -4, 11), (5, -3, 16), (3, 3, 9),
    (-3, 4, 11), (-5, 3, 16), (-3, -3, 9), (0, 0, 10000),
]
u = 11
petals = [(0, 1, 2), (0, 3, 4)]
rim = list(range(5, 11))
walk = [0, 1, 2, 0, 3, 4]


def volume(a, b, c, d):
    x, y, z = [[q - p for p, q in zip(points[a], points[i])] for i in (b, c, d)]
    return sum(x[i] * (y[(i+1) % 3]*z[(i+2) % 3] - y[(i+2) % 3]*z[(i+1) % 3])
               for i in range(3))


def facet_check():
    facets = set()
    for f in combinations(range(len(points)), 3):
        signs = [volume(*f, i) for i in range(len(points))]
        if min(signs) == 0 or max(signs) == 0:
            assert signs.count(0) == 3
            facets.add(f)
    expected = set(petals)
    for i in range(6):
        j = (i + 1) % 6
        expected.update(tuple(sorted(t)) for t in [
            (walk[i], walk[j], rim[i]), (walk[j], rim[i], rim[j]), (u, rim[i], rim[j])])
    assert facets == expected
    return facets


def intersection_signs(p, q, a, b, c):
    return [volume(p, q, a, b), volume(p, q, b, c), volume(p, q, c, a)]


def flips(mesh):
    for first, second in combinations(sorted(mesh, key=sorted), 2):
        shared = first & second
        if len(shared) != 3:
            continue
        p, = first - shared
        q, = second - shared
        a, b, c = sorted(shared)
        signs = intersection_signs(p, q, a, b, c)
        if min(signs) <= 0 <= max(signs):
            continue
        new = {frozenset((p, q, *edge)) for edge in combinations(shared, 2)}
        yield (a, b, c), mesh.difference((first, second)).union(new)


def hamiltonian(mesh, entry=None, exit_side=None):
    cells = sorted(tuple(sorted(t)) for t in mesh)
    neighbors = [[j for j, s in enumerate(cells) if len(set(t) & set(s)) == 3] for t in cells]
    full = (1 << len(cells)) - 1

    @lru_cache(None)
    def extend(i, seen):
        if seen == full:
            return (i,) if exit_side is None or exit_side.issubset(cells[i]) else ()
        for j in neighbors[i]:
            if not seen >> j & 1:
                tail = extend(j, seen | (1 << j))
                if tail:
                    return (i, *tail)
        return ()

    for i in range(len(cells)):
        if entry is not None and not entry.issubset(cells[i]):
            continue
        order = extend(i, 1 << i)
        if order:
            return [cells[j] for j in order]
    return []


def verify_block_templates(patch, entry, exit_side, petal, sector):
    center, b, c = petal
    r, s, t = sector
    # Check paths for each replacement separately, conditional on its geometry.
    for v, w in ((b, r), (b, s), (c, s), (c, t), (b, c)):
        seam = frozenset((u, v, w))
        owners = [cell for cell in patch if seam <= cell]
        assert len(owners) == 2
        tips = [next(iter(cell - seam)) for cell in owners]
        cells = {frozenset((*tips, *side)) for side in combinations(seam, 2)}
        changed = patch.difference(owners) | cells
        assert hamiltonian(changed, entry, exit_side)
    for v, link in [(b, (center, c, s, r)), (c, (b, center, t, s))]:
        for i in (0, 1):
            q1, q2 = link[i], link[i + 2]
            other_tips = [link[(i + 1) % 4], link[(i + 3) % 4]]
            changed = {cell for cell in patch if v not in cell}
            changed.update(frozenset((q1, q2, tip, corner))
                           for tip in other_tips for corner in (u, v))
            assert hamiltonian(changed, entry, exit_side)


def main():
    facets = facet_check()
    mesh = frozenset(frozenset((*f, u)) for f in facets if u not in f)
    for block, petal in enumerate(petals):
        for i in range(3):
            a, b, p = petal[i:] + petal[:i]
            q = rim[3 * block + i]
            signs = intersection_signs(p, q, u, a, b)
            assert min(signs) < 0 < max(signs)
            print("blocked", (u, a, b), signs)
    for block, petal in enumerate(petals):
        patch = {frozenset((*petal, u))}
        for i in range(3 * block, 3 * block + 3):
            j = (i + 1) % 6
            patch.update([frozenset((u, walk[i], walk[j], rim[i])),
                          frozenset((u, walk[j], rim[i], rim[j]))])
        entry = {u, 0, rim[3 * block]}
        exit_side = {u, 0, rim[(3 * block + 3) % 6]}
        assert not hamiltonian(patch, entry, exit_side)
        verify_block_templates(patch, entry, exit_side, petal, rim[3*block:3*block+3])
        for side, new in sorted(flips(frozenset(patch)), key=lambda item:item[0]):
            path = hamiltonian(new, entry, exit_side)
            print("block", block, "strict flip", side, "terminal spanning path", bool(path))
    assert not hamiltonian(mesh)
    seen = {mesh}
    frontier = [((), mesh)]
    for depth in (1, 2):
        following = []
        successes = []
        for history, current in frontier:
            for side, new in flips(current):
                if new in seen:
                    continue
                seen.add(new)
                next_history = (*history, side)
                following.append((next_history, new))
                path = hamiltonian(new)
                if path:
                    successes.append((next_history, path))
        print("strict 2-to-3 flip depth", depth, "distinct meshes", len(following),
              "with spanning path", len(successes))
        if successes:
            print("witness", successes[0])
        frontier = following


if __name__ == "__main__":
    main()
