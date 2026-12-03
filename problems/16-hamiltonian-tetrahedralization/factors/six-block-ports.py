"""Check two possible joins at each marked sector of the rank-three residual blocks."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

shared = run_path(str(Path(__file__).with_name("six-assembly.py")))
bits, mask, pieces = shared["bits"], shared["mask"], shared["polygon_triangulations"]


def template(kind, L):
    if kind == "T":
        tris = []
        fans = [(0, 1, 3, 4), (0, 2, 3, 4), (1, 2, 3, 4)]
        fresh = 5
    else:
        tris = [(1, 2, 3), (1, 2, 4), (1, 3, 5), (2, 3, 6)]
        fans = [(0, 1, 4, 5), (0, 2, 4, 6), (0, 3, 5, 6)]
        fresh = 7
    marks = []
    private = deep = 0
    for h, ((p, q, x, y), l) in enumerate(zip(fans, L)):
        rim = [x, *range(fresh, fresh + l - 1), y]
        fresh += l - 1
        private |= mask(rim[1:-1])
        deep |= mask(rim[2:-2])
        for j, (a, b) in enumerate(pairwise(rim)):
            if h == 0 and j <= 5 and l - 1 - j <= 5:
                marks.append((j, len(tris)))
            tris.extend([tuple(sorted((p, a, b))), tuple(sorted((q, a, b)))])
    return tris, fans, marks, private, deep


def port_path(survivors, v, F, G, poles):
    edges = defaultdict(list)
    adj = [0] * len(survivors)
    for j, t in enumerate(survivors):
        for e in combinations(t, 2):
            edges[e].append(j)
    for row in edges.values():
        if len(row) > 2:
            return False
        if len(row) == 2:
            a, b = row
            adj[a] |= 1 << b
            adj[b] |= 1 << a
    owners = []
    for f in (F, G):
        if v not in f:
            owners.append(survivors.index(f))
        else:
            side = tuple(x for x in f if x != v)
            if len(edges[side]) != 1:
                return False
            owners.append(edges[side][0])
    a, b = owners
    full = (1 << len(survivors)) - 1

    @lru_cache(None)
    def go(a, b, left):
        if not left:
            return bool(adj[a] & 1 << b)
        if not adj[b] & left:
            return False
        use = left | 1 << a | 1 << b
        for j in bits(left):
            if (adj[j] & use).bit_count() < 2:
                return False
        return any(go(y, b, left ^ (1 << y)) for y in bits(adj[a] & left))

    if a != b:
        return go(a, b, full ^ ((1 << a) | (1 << b)))
    # A pole cone retains the shared cell. A path ending there leaves an
    # outside-only path with a port contact for the anchored partner.
    assert v in poles
    return any(go(a, t, full ^ ((1 << a) | (1 << t))) for t in bits(full ^ (1 << a)))


def examine(kind, L):
    f, fans, marks, priv, deep = template(kind, L)
    if len(set(f)) != len(f):
        return True, 0, 0
    inc = defaultdict(list)
    at = defaultdict(int)
    fv = list(map(mask, f))
    adj = [0] * len(f)
    full = (1 << len(f)) - 1
    for j, t in enumerate(f):
        for x in t:
            at[x] |= 1 << j
        for e in combinations(t, 2):
            inc[e].append(j)
    if any(len(s) != 2 for s in inc.values()):
        return True, 0, 0
    for a, b in inc.values():
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    axes = [mask(row[:2]) for row in fans]
    scan = [(1 << i, x) for i, x in enumerate(fv) if not x & deep]
    seen = {a for a, b in scan}
    patch = []
    for a, vs in scan:
        if a.bit_count() > 1 and all(
            vs & v != v or a >> i & 1 for i, v in enumerate(fv)
        ):
            patch.append((a, vs))
        near = 0
        for j in bits(a):
            near |= adj[j]
        for j in bits(near & ~a):
            key = a | 1 << j
            b = fv[j]
            w = vs | b
            if (
                key in seen
                or b & deep
                or (b & ~vs).bit_count() != 1
                or any(w & x == x for x in axes)
            ):
                continue
            if any(at[x] & a for x in bits(b & priv)):
                continue
            seen.add(key)
            scan.append((key, w))

    @lru_cache(None)
    def swaps(i):
        return pieces([f[j] for j in bits(patch[i][0])])

    def compat(i, j):
        a, x = patch[i]
        b, y = patch[j]
        s = x & y
        if a & b or s.bit_count() > 2:
            return False
        if s.bit_count() < 2:
            return True
        x, y = bits(s)
        u = at[x] & at[y]
        return (a & u).bit_count() == (b & u).bit_count() == 1

    partners = [
        frozenset(j for j in range(len(patch)) if j != i and compat(i, j))
        for i in range(len(patch))
    ]
    coface = {v: 0 for v in at}
    for v in at:
        for i in bits(at[v]):
            coface[v] |= fv[i]
    checks = visits = 0

    def marktest(pos, mark):
        nonlocal visits
        F, G = f[mark : mark + 2]
        poles = fans[0][:2]
        allowed = set(at)
        for h, (l, (p, q, _, _)) in enumerate(zip(L, fans)):
            protected = {0, l - 1}
            if h == 0:
                protected.add(pos)
            if any(b - a - 1 >= 3 for a, b in pairwise(sorted(protected))):
                allowed &= {p, q}

        @lru_cache(None)
        def basecycle(v, live):
            return port_path([f[j] for j in bits(live)], v, F, G, poles)

        tried = set()

        def safe(chosen, available):
            nonlocal visits
            key = tuple(sorted(chosen))
            if key in tried:
                return True
            tried.add(key)
            visits += 1
            for v in allowed:
                cc = coface[v]
                for p in chosen:
                    if patch[p][1] >> v & 1:
                        cc |= patch[p][1]
                if len(at) - cc.bit_count() <= 2:
                    return True
            best = None
            for v in at:
                live = full & ~at[v]
                for p in chosen:
                    if patch[p][1] >> v & 1:
                        live &= ~patch[p][0]
                ok = basecycle(v, live)
                if not ok:
                    for p in chosen:
                        area, verts = patch[p]
                        if verts >> v & 1:
                            continue
                        rest = [f[j] for j in bits(live & ~area)]
                        if any(
                            port_path(rest + list(t), v, F, G, poles) for t in swaps(p)
                        ):
                            ok = True
                            break
                if not ok:
                    continue
                opts = [
                    p for p in available if patch[p][1] >> v & 1 and patch[p][0] & live
                ]
                if not opts:
                    return True
                if best is None or len(opts) < len(best):
                    best = opts
            if best is None:
                print(
                    "uncovered",
                    kind,
                    L,
                    "pos",
                    pos,
                    "flat",
                    [list(bits(patch[p][1])) for p in chosen],
                    flush=True,
                )
                return False
            return all(safe((*chosen, p), available & partners[p]) for p in best)

        return safe(
            (),
            frozenset(
                p
                for p, (area, _) in enumerate(patch)
                if not area & ((1 << mark) | (1 << (mark + 1)))
            ),
        )

    for pos, mark in marks:
        checks += 1
        if not marktest(pos, mark):
            return False, checks, visits
    return True, checks, visits


if __name__ == "__main__":
    for k in ("T", "Y"):
        lo = 2 if k == "T" else 1
        cnt = marks = visits = 0
        passed = True
        for i in range(lo, 12):
            for j in range(lo, 7):
                for l in range(j, 7):
                    cnt += 1
                    ok, c, v = examine(k, (i, j, l))
                    marks += c
                    visits += v
                    if not ok:
                        passed = False
                        break
                if not passed:
                    break
            if not passed:
                break
        print(k, cnt, marks, visits, passed, flush=True)
        if not passed:
            raise ValueError("uncovered marked block")
