"""Simultaneous choice of the coloring and a convex completion.

The graph G contains the nonfree sides, all sides at nonsaturated
interior sites, and any other prescribed sides. The input order is
bipolar on the full triangulation. Costs count omissions, then additions.
"""
from itertools import product
from orders import edge, sides, accepts


def capacity(disk, rank, G):
    lower = [set() for _ in disk.sites]
    upper = [set() for _ in disk.sites]
    for a, b in G:
        if rank[b] < rank[a]:
            a, b = b, a
        upper[a].add(b)
        lower[b].add(a)
    x, y, z = disk.F
    fixed = {x: True, z: True, y: False}
    for v in disk.sites:
        if len(lower[v]) > 1:
            if fixed.get(v) is True:
                return None
            fixed[v] = False
        if len(upper[v]) > 1:
            if fixed.get(v) is False:
                return None
            fixed[v] = True
    bends = {v for v in disk.sites if v not in disk.F and
             len(lower[v]) + len(upper[v]) == 2}
    for v in disk.sites:
        if v in fixed:
            continue
        assert v in bends
        a, = lower[v]
        b, = upper[v]
        assert a in fixed and b in fixed
        if not fixed[a]:
            fixed[v] = False
        elif fixed[b]:
            fixed[v] = True
    for a, b in G:
        if rank[b] < rank[a]:
            a, b = b, a
        if fixed.get(a) is False and fixed.get(b) is True:
            return None
    return fixed, bends


def complete(disk, rank, G=None):
    """Return (cost, red set, retained edges) or None."""
    if G is None:
        G = disk.protected()
    assert disk.protected() <= G <= disk.E
    data = capacity(disk, rank, G)
    if data is None:
        return None
    fixed, bends = data
    adj, groups, _ = disk.regions(G)
    active = [set() for _ in disk.T]
    for t in range(len(disk.T)):
        for e, _ in adj[t]:
            active[t].update(bends.intersection(e))
    parent = {}
    tables = {}
    for group in groups:
        root = group[0]
        parent[root] = ()
        for t in group:
            for e, u in adj[t]:
                if u not in parent:
                    parent[u] = e
                else:
                    assert e in (parent[t], parent[u])
        for t in reversed(group):
            vertices = disk.T[t]
            base = parent[t]
            children = [u for e, u in adj[t] if e != base]
            free = [v for v in vertices if v not in fixed and v in active[t]]
            table = tables[t] = {}
            for vals in product((False, True), repeat=len(free)):
                color = {v: fixed.get(v, False) for v in vertices}
                color.update(zip(free, vals))
                # Each inactive flexible occurrence is flanked by fixed
                # opposite parents and can use either color here.
                for v in vertices:
                    if v not in fixed and v not in active[t]:
                        assert len({fixed[w] for w in vertices if w != v}) == 2
                ok = True
                for a, b in sides(vertices):
                    if edge(a, b) in G:
                        continue
                    if rank[b] < rank[a]:
                        a, b = b, a
                    if color[b] and not color[a]:
                        ok = False
                if not ok:
                    continue
                choices = []
                for u in children:
                    ports = tuple(color[w] for w in parent[u])
                    choices.append([key for key in tables[u] if key[0] == ports])
                for selected in product(*choices):
                    mixed = len(set(color.values())) == 2
                    visits = mixed
                    cover = set()
                    cost = [int(not mixed), 0]
                    for u, key in zip(children, selected):
                        _, retained, covered, hit = key
                        if not retained:
                            visits |= hit
                        cover.update(covered)
                        old, _ = tables[u][key]
                        cost[0] += old[0]
                        cost[1] += old[1]
                    if active[t] - set(base) - cover:
                        continue
                    for keep in ((True, False) if base else (False,)):
                        if (keep or not base) and not visits:
                            continue
                        cov = set(base) if keep else cover.intersection(base)
                        key = (tuple(color[w] for w in base), keep,
                               tuple(sorted(cov & bends)), visits)
                        value = (cost[0], cost[1] + int(keep))
                        if key not in table or table[key][0] > value:
                            recipe = (tuple(zip(free, vals)),
                                      tuple(zip(children, selected)))
                            table[key] = value, recipe
        if not tables[root]:
            return None

    color = dict(fixed)
    H = set(G)
    total = [0, 0]
    for group in groups:
        root = group[0]
        state, = tables[root]
        cost = tables[root][state][0]
        total[0] += cost[0]
        total[1] += cost[1]
        todo = [(root, state)]
        for t, key in todo:
            if key[1]:
                H.add(parent[t])
            labels, desc = tables[t][key][1]
            todo.extend(desc)
            for v, value in labels:
                if v in color:
                    assert color[v] == value
                color[v] = value
    assert len(color) == disk.n
    red = {v for v in color if color[v]}
    assert accepts(disk.ideal(rank), red)
    return tuple(total), red, H
