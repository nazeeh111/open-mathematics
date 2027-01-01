"""Generate the six covers and classify their transitive quotients.

Only the two permutations matter when comparing actions. Each canonical form
is the lexicographically least complete transition table in breadth-first
order, minimized over every possible starting dart. No graph library, real
arithmetic or digest comparisons are used.
"""
from collections import Counter
from heapq import heappop, heappush
import json


# Cyclic neighbour orders of the base icosahedron, indexed from zero.
LINKS = (
    (1, 2, 3, 5, 4), (0, 4, 6, 7, 2), (0, 1, 7, 8, 3), (0, 2, 8, 9, 5),
    (1, 0, 5, 10, 6), (0, 3, 9, 10, 4), (1, 4, 10, 11, 7), (2, 1, 6, 11, 8),
    (3, 2, 7, 11, 9), (5, 3, 8, 11, 10), (6, 4, 5, 9, 11), (7, 6, 10, 9, 8),
)

# Edges on which to apply an involution when crossing between two face charts.
# Each path is written in base vertex numbers.
CUTS = {
    "I": (1, ()),
    "D2": (2, (("10", (8, 11, 10)),)),
    "D3": (2, (("10", (5, 0, 1, 7)),)),
    "Q3": (4, (("2301", (8, 3, 5)), ("1032", (5, 10, 6)))),
    "Q4": (4, (("2301", (4, 0, 3)), ("1032", (7, 2, 3)), ("0213", (3, 9)))),
}


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def base():
    r, s = [], []
    for i, around in enumerate(LINKS):
        for h, j in enumerate(around):
            r.append(5*i+(h+1)%5)
            s.append(5*j+LINKS[j].index(i))
    return r, s


def models():
    r, s = base()
    for name, (k, paths) in CUTS.items():
        change = {}
        for word, path in paths:
            p = tuple(map(int, word))
            check(len(p) == k and all(p[p[i]] == i for i in range(k)), "cut involution")
            for a, b in zip(path, path[1:]):
                d = 5*a+LINKS[a].index(b)
                check(d not in change, "overlapping cuts")
                change[d] = change[s[d]] = p
        second = [j for d in range(60) for j in change.get(d, range(k))]
        yield (name, k, [k*r[d//k]+j for d, j in enumerate(second)],
               [k*s[d//k]+j for d, j in enumerate(second)])
    # Five ordinary words and the two reversed centre types.
    turn = (4, 0, 1, 2, 3, 6, 5)
    rev = (5, 2, 1, 6, 4, 0, 3)
    yield "P", 7, [7*d+j for d in r for j in turn], [7*d+j for d in s for j in rev]


def rooted(r, s, start):
    """Number by the earliest word in r,s, shorter words first."""
    seen = {start: 0}
    order = [start]
    word = []
    for d in order:
        for e in (r[d], s[d]):
            if e not in seen:
                seen[e] = len(order)
                order.append(e)
            word.append(seen[e])
    check(len(order) == len(r), "disconnected action")
    return tuple(word), order


def canonical(r, s):
    return min(rooted(r, s, i)[0] for i in range(len(r)))


def cycles(r, s):
    n = len(r)
    check(sorted(r) == sorted(s) == list(range(n)), "not permutations")
    loops, owner = [], [-1]*n
    for i in range(n):
        if owner[i] != -1:
            continue
        orbit = []
        j = i
        while owner[j] == -1:
            owner[j] = len(loops)
            orbit.append(j)
            j = r[j]
        check(j == i and 10 % len(orbit) == 0, "turn period")
        loops.append(orbit)
    for i in range(n):
        check(s[s[i]] == i and r[s[r[s[r[s[i]]]]]] == i, "edge or face period")
        check(any(5 % len(loops[owner[j]]) == 0 for j in (i, s[i])), "adjacent centres")
    rooted(r, s, 0)
    return loops, owner


def diameters(r, s, k=None):
    loops, owner = cycles(r, s)
    if k is not None:
        check(all(len(c) in (5, 10) for c in loops), "short base period")
    adj = [[owner[s[d]] for d in c] for c in loops]
    rad = [3 if 5 % len(c) == 0 else 8 for c in loops]
    out = {"vertices": len(loops)}
    if k is not None:
        branch = sorted(c[0]//(5*k) for c in loops if len(c) == 10)
        check(len(branch) == 2*k-2, "total number of centres")
        out["centres"] = branch
    for label, weighted in (("distance", False), ("weight", True)):
        best = -1
        for x in range(len(loops)):
            d = [10**6]*len(loops)
            d[x] = 0
            queue = [(0, x)]
            while queue:
                t, v = heappop(queue)
                if t != d[v]:
                    continue
                for u in adj[v]:
                    cost = rad[v]+rad[u] if weighted else 1
                    if t+cost < d[u]:
                        d[u] = t+cost
                        heappush(queue, (d[u], u))
            check(max(d) < 10**6, "unreachable vertex")
            if max(d) > best:
                best = max(d)
                out[label] = [best, loops[x][0], loops[d.index(best)][0]]
    return out


def automorphisms(r, s):
    table, order = rooted(r, s, 0)
    # An automorphism is determined by its value at zero.
    group = {}
    for i in range(len(r)):
        t, o = rooted(r, s, i)
        if table == t:
            p = dict(zip(order, o))
            check(all(p[f[j]] == f[p[j]] for j in order for f in (r, s)), "equivariance")
            group[i] = tuple(p[j] for j in range(len(r)))
    return group


def subgroups(group):
    # Elements are indexed by their image of 0, so the product is g[h[0]].
    trivial = frozenset({0})
    found = {trivial}
    queue = [trivial]
    for H in queue:
        yield H
        for b in sorted(group.keys()-H):
            gens = sorted(H | {b})
            reached = set(gens)
            scan = list(gens)
            for j in scan:
                for i in gens:
                    v = group[i][j]
                    check(v in group, "group closure")
                    if v not in reached:
                        scan.append(v)
                        reached.add(v)
            G = frozenset(reached)
            if G not in found:
                queue.append(G)
                found.add(G)


def quotient(r, s, group, H):
    lo = [min(group[t][i] for t in H) for i in range(len(r))]
    pivots = sorted(set(lo))
    check(len(pivots)*len(H) == len(r), "free action")
    index = {j: i for i, j in enumerate(pivots)}
    a, b = ([index[lo[f[j]]] for j in pivots] for f in (r, s))
    cycles(a, b)
    return a, b


def census():
    R, S = base()
    catalog = {}
    rows = []
    for name, k, r, s in models():
        n = len(r)
        check(n == 60*k, "degree")
        for f, g in ((r, R), (s, S)):
            check(all(f[d]//k == g[d//k] for d in range(n)), "projection")
        row = {"model": name, "degree": k, **diameters(r, s, k)}
        group = automorphisms(r, s)
        kernel = {j for j, p in group.items() if all(p[i]//k == i//k for i in range(n))}
        check(kernel == {j for j in group if j < k}, "kernel test")
        forms = {}
        total = distinct = 0
        for H in subgroups(group):
            total += 1
            if H & kernel != {0}:
                continue
            distinct += 1
            a, b = quotient(r, s, group, H)
            key = canonical(a, b)
            if key not in forms:
                check(key not in catalog, "overlap between minimal covers")
                catalog[key] = len(a)
                forms[key] = {"order": len(a), "subgroup": sorted(H), **diameters(a, b)}
        row.update(automorphisms=len(group), kernel=len(kernel), subgroups=total,
                   admissible=distinct, quotients=[forms[key] for key in sorted(forms, key=lambda t: (len(t), t))])
        rows.append(row)
    count = Counter(catalog.values())
    return {"models": rows, "by_size": sorted(count.items()), "types": len(catalog)}


if __name__ == "__main__":
    print(json.dumps(census(), indent=2))
