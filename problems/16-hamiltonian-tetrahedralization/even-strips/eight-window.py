"""A sharp length-eight obstruction to simulation by an internal even group.

Standalone Python 3.10+. Labels -4 through 4 are the chain, 5,6 its tips,
7 the apex, and 8,9,10 the opening. A row (h, X, Y, z) gives the
point (X/h, Y/h, z/h). Only the row for 5 depends on the parameter.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, pairwise

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

A, B, P = 5, 6, 7
F = frozenset((8, 9, 10))
points = {
    A: (500000, -355, 1065, 100),  # The first entry is the common denominator.
    B: (10**7, 3, -1000, 1),
    P: (1, 0, 0, 0),
    8: (10**9, -10000, -9999, 1),
    9: (10**9, 10000, -8000, 1),
    10: (10**9, 100, 10**8, 1),
}
for j in range(-4, 5):
    points[j] = (10000-j**3, 10*j, 10*j*j, 1)


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * x * determinant([r[:i]+r[i+1:] for r in rows[1:]])
               for i, x in enumerate(rows[0]) if x != 0)


@cache
def sign(*sites):
    value = determinant([points[x] for x in sites])
    assert value != 0
    return 1 if value > 0 else -1


def cones(l, r):
    return {frozenset((P, tip, i, i+1)) for tip in (A, B) for i in range(l, r)}


def check_input():
    for t in combinations(points, 4):
        sign(*t)
    extra = [(A, -4, 10), (A, 4, 10), (B, -4, 8), (B, 4, 9),
             (B, 8, 9), (-4, 8, 10), (4, 9, 10), (8, 9, 10)]
    q = {frozenset(t) for t in extra} | {c-{P} for c in cones(-4, 4)}
    w = (q-{F}) | {frozenset((P, i, j)) for i, j in combinations(F, 2)}
    for surface, sites in ((q, set(points)-{P}), (w, set(points))):
        assert set().union(*surface) == sites
        assert len(surface) == 2*len(sites)-4
        for t in surface:
            s, = {sign(*sorted(t), x) for x in sites-t}
            if P not in sites:
                assert (sign(*sorted(t), P) != s) == (t == F)
    # Collapse the eight columns to two triangles. The remaining surface
    # plus their common side is a triangulated sphere with opening F.
    old = {frozenset(t) for t in extra} | {frozenset((x, -4, 4)) for x in (A, B)}
    assert len(old) == 10 and F in old
    count = Counter(frozenset(e) for t in old for e in combinations(t, 2))
    assert len(count) == 15 and set(count.values()) == {2}
    for x in set().union(*old):
        link = {t-{x} for t in old if x in t}
        seen = {next(iter(next(iter(link))))}
        while True:
            more = seen.union(*(e for e in link if e & seen))
            if more == seen:
                break
            seen = more
        assert len(seen) == len(link)


@cache
def faces(t):
    return tuple((tuple(sorted(t-{x})), sign(*sorted(t-{x}), x)) for x in t)


def boundary(mesh):
    by_face = defaultdict(list)
    for t in mesh:
        for f, s in faces(t):
            by_face[f].append(s)
    assert all(len(v) == 1 or sorted(v) == [-1, 1] for v in by_face.values())
    return {f: v[0] for f, v in by_face.items() if len(v) == 1}


def candidates(l, r):
    """Every conforming filling follows one branch.

    An exposed face must be supplied from the indicated side. A fresh
    internal face requires its opposite on a later tetrahedron. Close
    every matched face permanently. At exhaustion any unlisted cells
    would have zero oriented boundary, impossible for positive volume.
    """
    region = cones(l, r)
    options = defaultdict(list)
    for four in combinations(sorted(set().union(*region)), 4):
        t = frozenset(four)
        for f, s in faces(t):
            options[f, s].append(t)

    def extend(used, need, done):
        if not need:
            yield frozenset(used)
            return
        f, s = min(need.items(), key=lambda fs: len(options[fs]))
        for t in options[f, s]:
            if t in used:
                continue
            todo = need.copy()
            closed = done.copy()
            for g, z in faces(t):
                if g in done:
                    break
                if g in need:
                    if z != need[g]:
                        break
                    del todo[g]
                    closed.add(g)
                else:
                    todo[g] = -z
            else:
                yield from extend(used | {t}, todo, closed)
    yield from extend(set(), boundary(region), set())


def options(mesh, l, r):
    """Count the four single passages and test the separate row pairing."""
    cells = sorted(map(sorted, mesh))
    adj = [[j for j, t in enumerate(cells) if len(set(c) & set(t)) == 3] for c in cells]

    def end(tip, x):
        i, = (i for i, c in enumerate(cells) if {P, tip, x} <= set(c))
        return i

    def paths(a, b):
        todo = [(a, 1 << a)]
        used = set(todo)
        found = set()
        for i, mask in todo:
            if i == b:
                found.add(mask)
                continue
            for j in adj[i]:
                step = (j, mask | (1 << j))
                if step[1] != mask and step not in used:
                    used.add(step)
                    todo.append(step)
        return found

    full = (1 << len(cells))-1
    a, b, c, d = (end(tip, x) for tip in (A, B) for x in (l, r))
    count = sum(full in paths(i, j) for i in (a, b) for j in (c, d))
    lower = paths(c, d)
    rows = any((full ^ mask) in lower for mask in paths(a, b))
    return count, rows


def window(l, r):
    initial = cones(l, r)
    rows = set()
    four = set()
    winners = set()
    for mesh in candidates(l, r):
        assert mesh not in rows
        rows.add(mesh)
        assert boundary(mesh) == boundary(initial)
        count, separate = options(mesh, l, r)
        if count == 4:
            four.add(mesh)
            if separate:
                winners.add(mesh)
    assert initial in rows
    return len(rows), len(four), winners


def flip(mesh, shared, tips):
    # The input tetrahedra omit one of 'tips', the output tetrahedra
    # one of 'shared'. Check the sign partition by affine cofactors.
    z = sorted(shared | tips)
    assert len(z) == 5 and {len(shared), len(tips)} == {2, 3}
    signs = {(-1)**i * sign(*z[:i], *z[i+1:]) *
             (1 if x in shared else -1) for i, x in enumerate(z)}
    assert len(signs) == 1
    before = {frozenset((shared | tips)-{x}) for x in tips}
    after = {frozenset((shared | tips)-{x}) for x in shared}
    assert before <= mesh and not mesh & after
    return (mesh - before) | after


def realize(winners):
    """Each of the nine candidate sets has an explicit strict flip sequence."""
    original = cones(-3, 3)
    made = set()
    for left in range(3):
        for right in range(3):
            mesh = original.copy()
            for mode, direction in ((left, 1), (right, -1)):
                if mode == 1:
                    orders = [(-2, -1, 0), (-3, -2, 0)]
                else:
                    orders = [(-3, -2, -1), (-3, -1, 0)]
                for j, i, k in orders:
                    mesh = flip(mesh, {P, A, i*direction}, {j*direction, k*direction})
                if mode == 2:
                    mesh = flip(mesh, {P, -2*direction}, {B, -3*direction, -direction})
            d = (left == 2) + (right == 2)
            assert len(mesh) == 16-d and len(original - mesh) == 6+2*d
            assert boundary(mesh) == boundary(original)
            made.add(frozenset(mesh))
    assert len(made) == 9 and winners == made


def set_parameter(t):
    points[A] = (500000, -355, 1065+t, 100)
    faces.cache_clear()
    sign.cache_clear()


def main():
    changes = []
    for tri in combinations(sorted(set(points)-{A}), 3):
        det = []
        for t in (-1, 1):
            set_parameter(t)
            det.append(determinant([points[A]]+[points[i] for i in tri]))
        if det[0]*det[1] < 0:
            changes.append((tri, det))
    assert changes == [((-3, 0, P), [30, -30])]
    print("Only sign change", changes)
    for t in (-1, 1):
        set_parameter(t)
        check_input()
        print("Parameter", t, "general position, facets and stacking verified.")
        totals = []
        for width in (2, 4, 6):
            sizes = []
            for l in range(-3, 4-width):
                n, singles, winners = window(l, l+width)
                sizes.append(n)
                if width == 6 and t == 1:
                    assert singles == 9
                    realize(winners)
                else:
                    assert singles == (2 if width == 2 else 0)
                    assert not winners
            totals.extend(sizes)
            print(width, "columns, candidate counts", sizes, flush=True)
        assert totals == ([3, 6, 6, 3, 3, 33, 33, 51, 324] if t == -1 else
                          [3, 6, 6, 3, 3, 45, 33, 51, 492])
    print("All nine successful meshes reconstructed by strict flips.")


if __name__ == "__main__":
    main()
