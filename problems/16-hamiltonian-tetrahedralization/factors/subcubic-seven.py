"""Enumerate unresolved plane-map patterns and permissible interior-edge endpoints."""

from itertools import permutations, product, combinations
from collections import defaultdict


def canonical_surface(fs):
    n = max(max(f) for f in fs) + 1
    groups = defaultdict(list)
    for v in range(n):
        groups[sum(v in f for f in fs)].append(v)
    return min(
        tuple(sorted(tuple(sorted(lab[v] for v in f)) for f in fs))
        for p in product(*(permutations(g) for d, g in sorted(groups.items())))
        for lab in [{v: i for i, v in enumerate(v for block in p for v in block)}]
    )


def triangulations():
    surfaces = {tuple(combinations(range(4), 3))}
    for n in range(4, 7):
        grown = set()
        for record in surfaces:
            fs = set(record)
            for f in fs:
                add = {tuple(sorted((*e, n))) for e in combinations(f, 2)}
                grown.add(canonical_surface(fs - {f} | add))
            for a, b in combinations(fs, 2):
                common = set(a) & set(b)
                if len(common) != 2:
                    continue
                end = set(a) ^ set(b)
                add = {tuple(sorted((x, y, n))) for x in common for y in end}
                grown.add(canonical_surface(fs - {a, b} | add))
        surfaces = grown
    return surfaces


def maps():
    for fs in sorted(triangulations()):
        oriented = [list(fs[0])]
        done = {fs[0]}
        i = 0
        while i < len(oriented):
            a = oriented[i]
            i += 1
            for u, v in zip(a, a[1:] + a[:1]):
                f = next(f for f in fs if u in f and v in f and f != tuple(sorted(a)))
                if f not in done:
                    done.add(f)
                    oriented.append([v, u, next(x for x in f if x not in (u, v))])
        rot = []
        for v in range(7):
            nxt = {}
            row = []
            for f in oriented:
                if v in f:
                    i = f.index(v)
                    nxt[f[(i + 1) % 3]] = f[(i + 2) % 3]
            x = min(nxt)
            while x not in row:
                row.append(x)
                x = nxt[x]
            rot.append(tuple(row))
        yield rot


def canonical(out, ts):
    n = 7
    best = None
    for r in (out, out[::-1]):
        for i in range(len(r)):
            seq = r[i:] + r[:i]
            label = list(dict.fromkeys(seq))
            inner = set(range(n)) - set(seq)
            for missing in permutations(inner):
                ids = {v: j for j, v in enumerate((*label, *missing))}
                code = tuple(ids[v] for v in seq)
                if best and code > best[0]:
                    continue
                fs = tuple(sorted(tuple(sorted(ids[v] for v in t)) for t in ts))
                if best is None or (code, fs) < best:
                    best = (code, fs)
    return best


def get():
    seen = set()
    for rot in maps():
        es = [(i, j) for i, row in enumerate(rot) for j in row if i < j]
        for m in range(8, 16):  # at least two interior triangles or direct H exists
            for subset in combinations(es, m):
                sel = frozenset(subset)
                # keep rotation systems distinct when different triangulations extend same subset
                g = {
                    i: tuple(j for j in row if (min(i, j), max(i, j)) in sel)
                    for i, row in enumerate(rot)
                }
                if not all(g.values()):
                    continue
                dart = {
                    (i, j): (j, g[j][(g[j].index(i) + 1) % len(g[j])])
                    for i in g
                    for j in g[i]
                }
                unseen = set(dart)
                regions = []
                while unseen:
                    d = next(iter(unseen))
                    walk = []
                    while d in unseen:
                        unseen.remove(d)
                        walk.append(d[0])
                        d = dart[d]
                    regions.append(tuple(walk))
                if len(regions) != m - 5:
                    continue
                nontri = [i for i, f in enumerate(regions) if len(f) != 3]
                if len(nontri) > 1:
                    continue
                for i in nontri or range(len(regions)):
                    out = regions[i]
                    ts = regions[:i] + regions[i + 1 :]
                    adj = [
                        {
                            j
                            for j, g in enumerate(ts)
                            if i != j and len(set(t) & set(g)) == 2
                        }
                        for i, t in enumerate(ts)
                    ]

                    def hp(a, left):
                        return not left or any(hp(b, left - {b}) for b in adj[a] & left)

                    if any(
                        len(adj[a]) < 3 and hp(a, set(range(len(ts))) - {a})
                        for a in range(len(ts))
                    ):
                        continue
                    seen.add(canonical(out, ts))
    return seen


class UnionFind:
    def __init__(self, n):
        self.p = list(range(n))

    def get(self, x):
        if self.p[x] != x:
            self.p[x] = self.get(self.p[x])
        return self.p[x]

    def eq(self, x, y):
        self.p[self.get(x)] = self.get(y)


def variants(o, t):
    es = sorted(
        {tuple(sorted((a, b))) for a, b in zip(o, o[1:] + o[:1])}
        | {e for f in t for e in combinations(sorted(f), 2)}
    )
    u = UnionFind(len(es))
    for f in t:
        x, y, z = [es.index(e) for e in combinations(sorted(f), 2)]
        u.eq(x, y)
        u.eq(y, z)
    groups = [sorted({u.get(i) for i, e in enumerate(es) if v in e}) for v in range(7)]
    for choices in product(*(list(product([0, 1], repeat=len(g) - 1)) for g in groups)):
        bits = [dict(zip(g, (0, *c))) for g, c in zip(groups, choices)]
        p = UnionFind(14)
        for i, (a, b) in enumerate(es):
            j = u.get(i)
            p.eq(2 * a + bits[a][j], 2 * b + bits[b][j])
        v = [p.get(j) for j in range(14)]
        uniq = sorted(set(v))
        v = [uniq.index(x) for x in v]
        if len(uniq) != 8 or any(v[2 * i] == v[2 * i + 1] for i in range(7)):
            continue
        yield v


if __name__ == "__main__":
    for out, faces in sorted(get()):
        for poles in variants(out, faces):
            print(len(out), len(faces), *out, *(v for f in faces for v in f), *poles)
