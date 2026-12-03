"""Check the rank-lowering or two-cycle alternative at each true triangular cap."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, pairwise


def bits(mask):
    while mask:
        q = mask & -mask
        yield q.bit_length() - 1
        mask ^= q


def mask(vertices):
    return sum(1 << v for v in vertices)


def mesh(kind, k, l):
    if kind == "S":
        cells = [(0, 1, 2, 3), (0, 1, 2, 4)]
        runs = [(0, 1, 3, 4, k), (0, 2, 3, 4, l)]
    else:
        cells = [(0, 1, 2, 3)]
        runs = [(0, 1, 2, 3, k), (2, 3, 0, 1, l)]
    strips = {}
    private = deep = 0
    for strip, (p, q, x, y, m) in enumerate(runs):
        fresh = 1 + max(v for t in cells for v in t)
        rim = [x, *range(fresh, fresh + m - 1), y]
        private |= mask(rim[1:-1])
        deep |= mask(rim[2:-2])
        for j, (a, b) in enumerate(pairwise(rim)):
            strips[len(cells)] = (strip, j)
            cells.append(tuple(sorted((p, q, a, b))))
    return cells, strips, private, deep, runs


def polygon_triangulations(triangles):
    ec = Counter(e for f in triangles for e in combinations(f, 2))
    ring = defaultdict(list)
    for (x, y), c in ec.items():
        if c == 1:
            ring[x].append(y)
            ring[y].append(x)
    if not ring or any(len(x) != 2 for x in ring.values()):
        return ()
    rim = [min(ring)]
    while True:
        options = [x for x in ring[rim[-1]] if len(rim) == 1 or x != rim[-2]]
        nxt = min(options)
        if nxt == rim[0]:
            break
        if nxt in rim:
            return ()
        rim.append(nxt)
    if len(rim) != len(ring):
        return ()

    def piece(i, j):
        if j - i < 2:
            return [()]
        return [
            (*a, *b, tuple(sorted((rim[i], rim[q], rim[j]))))
            for q in range(i + 1, j)
            for a in piece(i, q)
            for b in piece(q, j)
        ]

    original = set(triangles)
    return tuple(t for t in piece(0, len(rim) - 1) if set(t) != original)


def alternative_on_faces(survivors, v, F, missing):
    n = len(survivors)
    adj = [0] * n
    inc = defaultdict(list)
    for j, t in enumerate(survivors):
        for e in combinations(t, 2):
            inc[e].append(j)
    for row in inc.values():
        if len(row) > 2:
            return False
        if len(row) == 2:
            x, y = row
            adj[x] |= 1 << y
            adj[y] |= 1 << x
    if v in F:
        opp = tuple(w for w in F if w != v)
        if opp == missing or len(inc[opp]) != 1:
            return False
        h = inc[opp][0]
        req = None
    else:
        h = survivors.index(F)
        if len(inc[missing]) != 2:
            return False
        req = next(w for w in inc[missing] if w != h)
    ca = list(bits(adj[h]))

    @lru_cache(None)
    def hp(a, b, left):
        if not left:
            return bool(adj[a] & 1 << b)
        if not adj[b] & left:
            return False
        avail = left | 1 << a | 1 << b
        if any((adj[j] & avail).bit_count() < 2 for j in bits(left)):
            return False
        return any(hp(w, b, left ^ (1 << w)) for w in bits(adj[a] & left))

    return any(
        (req is None or req in (a, b))
        and hp(a, b, ((1 << n) - 1) ^ ((1 << h) | (1 << a) | (1 << b)))
        for a, b in combinations(ca, 2)
    )


def examine(kind, k, l, verbose=False):
    cells, strips, private, deep, runs = mesh(kind, k, l)
    byface = defaultdict(list)
    for j, c in enumerate(cells):
        for f in combinations(c, 3):
            byface[f].append(j)
    faces = [f for f, row in byface.items() if len(row) == 1]
    n = len(faces)
    full = (1 << n) - 1
    byedge = defaultdict(list)
    at = [0] * (1 + max(v for t in cells for v in t))
    for j, f in enumerate(faces):
        for e in combinations(f, 2):
            byedge[e].append(j)
        for v in f:
            at[v] |= 1 << j
    assert all(len(v) == 2 for v in byedge.values())
    adj = [0] * n
    for a, b in byedge.values():
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    fv = [mask(f) for f in faces]
    axes = [(1 << r[0]) | (1 << r[1]) for r in runs]

    def polygons():
        eligible = [j for j, x in enumerate(fv) if not x & deep]
        queue = [(1 << j, fv[j]) for j in eligible]
        seen = {a for a, b in queue}
        out = []
        for area, verts in queue:
            if area.bit_count() > 1 and all(
                (verts & f != f) or area >> j & 1 for j, f in enumerate(fv)
            ):
                out.append((area, verts))
            near = 0
            for j in bits(area):
                near |= adj[j]
            for j in bits(near & ~area):
                z = area | 1 << j
                if z in seen:
                    continue
                f = fv[j]
                more = verts | f
                if (
                    f & deep
                    or (f & ~verts).bit_count() != 1
                    or any(more & a == a for a in axes)
                ):
                    continue
                if any(at[v] & area for v in bits(f & private)):
                    continue
                seen.add(z)
                queue.append((z, more))
        return out

    patches = polygons()
    patch_tris = [
        polygon_triangulations([faces[j] for j in bits(area)]) for area, vs in patches
    ]

    def compatible(p, q):
        a, x = patches[p]
        b, y = patches[q]
        s = x & y
        if a & b or s.bit_count() > 2:
            return False
        if s.bit_count() < 2:
            return True
        v, w = bits(s)
        both = at[v] & at[w]
        return (both & a).bit_count() == (both & b).bit_count() == 1

    allowed = [
        frozenset(q for q in range(len(patches)) if q != p and compatible(p, q))
        for p in range(len(patches))
    ]

    branches = 0

    def check_cap(cap, F):
        (owner,) = byface[F]
        if owner in strips:
            r, j = strips[owner]
            if runs[1 - r][-1] > 6 or j > 5 or runs[r][-1] - 1 - j > 5:
                return 0, True
        elif k > 6 or l > 6:
            return 0, True
        used = {
            tuple(x for x in f if x in F)
            for f in combinations(cells[owner], 3)
            if len(byface[f]) == 2 and not (kind == "S" and f == (0, 1, 2))
        }
        assert len(used) == 2
        (missing,) = set(combinations(F, 2)) - used

        @lru_cache(None)
        def alternate(v, live):
            return alternative_on_faces([faces[j] for j in bits(live)], v, F, missing)

        admissible_rank_apices = set(range(len(at)))
        for strip, (p, q, x, y, length) in enumerate(runs):
            protect = {0, length - 1}
            if owner in strips and strips[owner][0] == strip:
                protect.add(strips[owner][1])
            points = sorted(protect)
            if any(b - a - 1 >= 3 for a, b in pairwise(points)):
                admissible_rank_apices.intersection_update((p, q))
        coface0 = [0] * len(at)
        for f in fv:
            for v in bits(f):
                coface0[v] |= f
        seen = set()

        def safe(chosen, options):
            nonlocal branches
            key = tuple(sorted(chosen))
            if key in seen:
                return True
            seen.add(key)
            branches += 1
            if kind == "S" and k == l == 3 and F in ((1, 2, 3), (1, 2, 4)):
                expected = {mask((0, 3, 5, 7)), mask((0, 4, 6, 8))}
                selected = {patches[p][1] for p in chosen}
                if expected <= selected:
                    extras = (
                        [(1, 2, 4, 6), (1, 2, 4, 8)]
                        if F == (1, 2, 3)
                        else [(1, 2, 3, 5), (1, 2, 3, 7)]
                    )
                    possible = (selected | {patches[p][1] for p in options}) - expected
                    assert possible <= {mask(t) for t in extras}
                    # The two extras share a triangle and cannot coexist.
                    return True
            for v in admissible_rank_apices:
                coface = coface0[v]
                for p in chosen:
                    verts = patches[p][1]
                    if verts >> v & 1:
                        coface |= verts
                if len(at) - coface.bit_count() <= 1:
                    return True
            best = None
            for v in range(len(at)):
                live = full & ~at[v]
                for p in chosen:
                    area, vertices = patches[p]
                    if vertices >> v & 1:
                        live &= ~area
                ok = alternate(v, live)
                if not ok:
                    for t in chosen:
                        area, verts = patches[t]
                        if verts >> v & 1:
                            continue
                        rest = [faces[j] for j in bits(live & ~area)]
                        if any(
                            alternative_on_faces(rest + list(new), v, F, missing)
                            for new in patch_tris[t]
                        ):
                            ok = True
                            break
                if not ok:
                    continue
                opts = [
                    p
                    for p in options
                    if patches[p][1] >> v & 1 and live & patches[p][0]
                ]
                if not opts:
                    return True
                if best is None or len(opts) < len(best):
                    best = opts
            if best is None:
                if verbose:
                    print(
                        "NO",
                        kind,
                        k,
                        l,
                        "cap",
                        F,
                        "missing",
                        missing,
                        "polygons",
                        [[v for v in bits(patches[p][1])] for p in chosen],
                        flush=True,
                    )
                return False
            return all(safe((*chosen, p), options & allowed[p]) for p in best)

        options = frozenset(p for p, (a, s) in enumerate(patches) if not a >> cap & 1)
        return 1, safe((), options)

    results = [check_cap(cap, F) for cap, F in enumerate(faces)]
    return sum(count for count, _ in results), branches, all(ok for _, ok in results)


if __name__ == "__main__":
    for kind in ("S", "O"):
        caps = queries = profiles = 0
        success = True
        start = 2 if kind == "S" else 3
        for k in range(start, 12):
            for l in range(k, 12):
                if k > 6:
                    continue
                c, q, ok = examine(kind, k, l, True)
                caps += c
                queries += q
                profiles += 1
                success &= ok
        print(kind, profiles, caps, queries, success, flush=True)
        assert success and (profiles, caps) == ({"S": (40, 420), "O": (30, 300)}[kind])
