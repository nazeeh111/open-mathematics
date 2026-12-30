"""Construct and verify the two-contact insertion for a given target site."""
from collections import Counter
from itertools import combinations
import argparse

from family import verify
from local import cell, cone, hull, incidence, neighbors, orient, path, ring, strict, switch


def witness(P, adj, cells, x, full=False, details=False, use_edge=None):
    """Vertex 0 is the pulling apex. The input must be a valid pull."""
    triangles = {t[1:] for t in cells}
    assert all(t[0] == 0 for t in cells)
    if all(x in t for t in triangles):
        return "all"
    link = neighbors(triangles)[x]
    if min(len(adj[u]) for u in link) < 4:
        return "excluded"
    edges = incidence(triangles)
    hood = neighbors(triangles)
    old = neighbors(cells)
    candidates = []
    for e, tips in sorted(edges.items()):
        if len(tips) != 2 or x not in tips:
            continue
        a, b = e
        y, = set(tips)-{x}
        sa, sb = (orient(P, 0, x, y, i) for i in e)
        assert sa or sb
        if sa*sb < 0:
            candidates.append(("strict" if b in adj[a] else "flat", a, b, y))
        elif not sa:
            candidates.append(("align" if len(hood[a]) == 4 else "prepare", b, a, y))
        elif not sb:
            candidates.append(("align" if len(hood[b]) == 4 else "prepare", a, b, y))
    assert candidates
    if use_edge is not None:
        candidates = [w for w in candidates if cell(w[1], w[2]) == use_edge and w[0] == "prepare"]
    mode, a, b, y = min(candidates, key=lambda v: ("strict", "flat", "align", "prepare").index(v[0]))
    first_wall = cell(a, b)
    pivot = b if mode == "align" else None
    prep = None
    target = set(cells)
    missed = [cone((x, a, b))]
    host = [cone((a, b, y))]
    if mode in ("strict", "flat"):
        contacts = [(0, a, y), (0, b, y)]
        order = [cell(0, a, x, y), cell(0, b, x, y)]
        if mode == "strict":
            strict(P, target, (0, a, b), (x, y))
            order.insert(1, cell(a, b, x, y))
        else:
            switch(P, target, (a, b), (x, y), (0,))
        other = y
    elif mode == "align":
        c, = hood[b]-{a, x, y}
        assert len(hood[b]) == 4
        missed.append(cone((x, b, c)))
        host.append(cone((b, c, y)))
        contacts = [(0, a, y), (0, c, y)]
        switch(P, target, (0, b), (x, y), (a, c))
        order = [cell(0, a, x, y), cell(a, b, x, y),
                 cell(b, c, x, y), cell(0, c, x, y)]
        other = y
    else:
        # b is the aligned endpoint in the test. Name it a as in the proof.
        a, b = b, a
        z, = set(edges[cell(b, y)])-{a}
        assert len(hood[b]) >= 5 and y not in adj[b]
        host.append(cone((b, y, z)))
        switch(P, target, (b, y), (a, z), (0,))
        prep = (frozenset(cells-target), frozenset(target-cells), a, z)
        order = [cone((a, y, z)), cell(0, a, x, z), cell(a, b, x, z)]
        sa, sb = (orient(P, 0, x, z, i) for i in (a, b))
        if sa*sb < 0:
            contacts = [(0, a, y), (0, b, z)]
            strict(P, target, (0, a, b), (x, z))
            order.append(cell(0, b, x, z))
            mode = "switch-strict"
        else:
            assert not sb and len(hood[b]) == 5
            c, = hood[b]-{a, x, y, z}
            missed.append(cone((x, b, c)))
            host.append(cone((b, c, z)))
            contacts = [(0, a, y), (0, c, z)]
            switch(P, target, (0, b), (x, z), (a, c))
            order.extend([cell(b, c, x, z), cell(0, c, x, z)])
            mode = "switch-align"
        other = z
    assert other not in old[x] and other in neighbors(target)[x]
    assert all(x in t for t in missed) and all(x not in t for t in host)
    changed = set(missed+host)
    assert changed <= cells and cells-target == changed
    assert all(set(t)&link for t in changed)
    path(host, set(host), *contacts)
    path(order, target-cells, *contacts)
    if full:
        print("new edge", x, other, "case", mode)
        print("contacts", contacts, "insert", missed, "in place of", host)
        print("passage", order)
    if details:
        return dict(mode=mode, x=x, other=other, pivot=pivot, edge=first_wall,
                    changed=frozenset(changed), final=frozenset(target-cells), prep=prep,
                    alternatives=[cell(j, k) for m, j, k, _ in candidates if m == "prepare"])
    return mode


def run(m):
    P, faces, slots, orders = verify(m)
    volume, adj = hull(P, faces)
    horizontal = Counter()
    for x, u, w in slots.values():
        horizontal[witness(P, adj, set(orders[0]), x)] += 1
    assert horizontal == {"switch-align": m}
    print("Specified requests", dict(horizontal))
    tests = Counter()
    # All choices of apex in one fixed triangulation of the far facets
    # and a second triangulation that uses the other diagonal.
    for k in range(len(P)):
        ix = list(range(len(P)))
        ix[k], ix[0] = ix[0], ix[k]
        Q = [P[i] for i in ix]
        H = {ix[i]: {ix[j] for j in N} for i, N in adj.items()}
        for flip in (False, True):
            cells = set()
            for f in faces:
                if k in f:
                    continue
                r = f[1:]+f[:1] if flip else f
                row = [ix[i] for i in r]
                cells.update(cone((row[0], a, b)) for a, b in zip(row[1:], row[2:]))
            assert all(orient(Q, *t) for t in cells)
            for x in range(1, len(P)):
                tests[witness(Q, H, cells, x)] += 1
    assert not tests["excluded"]
    assert sum(tests.values()) == 2*len(P)*(len(P)-1)
    print("All ordered pairs with two diagonal choices", dict(sorted(tests.items())))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", nargs="?", default=2, type=int)
    args = parser.parse_args()
    run(args.m)
