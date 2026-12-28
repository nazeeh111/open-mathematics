"""Minimum completion on a projected triangulation with two connected colors.

The inputs are combinatorial. Supply the far triangles, all retained sides
(including the rim), and a dictionary mapping each site to 0 or 1. The caller
checks the geometry and the required retained fans. The tables below store
costs and back pointers. Witnesses are assembled only after the root tests.
"""

from collections import defaultdict
from itertools import combinations, product


def completion(triangles, retained, colors, *, allow_switches=True):
    """Return ((omissions, added side count), switched sites, added sides).

    Costs are minimized in lexicographic order. Each output side is a
    frozenset of its two endpoints. Return None if either color is
    disconnected, the rim is monochromatic, or the completion test fails.
    The two mixed rim edges determine the marks.
    """
    faces = [frozenset(t) for t in triangles]
    locked = {frozenset(e) for e in retained}
    assert all(len(t) == 3 for t in faces) and len(faces) == len(set(faces))
    if set(colors) != {v for t in faces for v in t} or not set(colors.values()) <= {0, 1}:
        raise ValueError("Specify one binary color for each site.")
    owners = defaultdict(list)
    for i, t in enumerate(faces):
        for pair in combinations(t, 2):
            owners[frozenset(pair)].append(i)
    rim = {e for e, owners_e in owners.items() if len(owners_e) == 1}
    if len(rim) != 3 or not rim <= locked <= owners.keys():
        raise ValueError("Retain the entire rim and only sides of the triangulation.")
    rim_sites = set().union(*rim)
    if len({colors[v] for v in rim_sites}) != 2:
        return None
    fixed = {v: set() for v in colors}
    free = {v: set() for v in colors}
    roots = []
    dual = [[] for _ in faces]
    for e, owners_e in owners.items():
        a, b = e
        neighbors = fixed if e in locked else free
        neighbors[a].add(b)
        neighbors[b].add(a)
        if e in locked:
            roots.extend((i, e) for i in owners_e)
        else:
            i, j = owners_e
            dual[i].append((j, e))
            dual[j].append((i, e))
    # The two mixed rim sides determine the turn. A separate circuit away
    # from the turn would leave at least one color disconnected.
    reached = set(rim_sites)
    stack = list(rim_sites)
    while stack:
        v = stack.pop()
        for u in fixed[v] | free[v]:
            if u not in reached and colors[u] == colors[v]:
                stack.append(u)
                reached.add(u)
    if len(reached) != len(colors):
        return None

    sources = {v for v in colors if len(fixed[v]) == 2} - rim_sites
    assert all(fixed[v].isdisjoint(sources) and free[v] for v in sources)
    eligible = {v for v in sources if allow_switches
                and len({colors[u] for u in fixed[v]}) == 2
                and all(colors[u] == colors[v] for u in free[v])}

    # Each dual tree triangulates one bounded face of the retained graph.
    # The parent edge is on its boundary at the root.
    parent = {}
    children = [[] for _ in faces]
    tables = [{} for _ in faces]
    best_roots = []
    for root, boundary in roots:
        if root in parent:
            continue
        parent[root] = boundary
        order = [root]
        for i in order:
            for j, e in dual[i]:
                if e == parent[i]:
                    continue
                assert j not in parent
                parent[j] = e
                children[i].append(j)
                order.append(j)

        for i in reversed(order):
            t, edge = faces[i], parent[i]
            # A source belongs to this face on its reflex side precisely
            # when its corner of t touches a free edge.
            active = {v for v in t & sources if not free[v].isdisjoint(t)}
            keep = edge if i != root else frozenset()
            forgotten = active - keep
            kids = children[i]
            assert len(kids) <= 2
            options = [frozenset(), *(frozenset([v]) for v in active & eligible)]
            for flips in options:
                mixed = len({colors[v] ^ (v in flips) for v in t}) == 2
                for keys in product(*(tables[j] for j in kids)):
                    if any(s != flips & parent[j]
                           for j, (s, _, _) in zip(kids, keys)):
                        continue
                    costs = [tables[j][key][0] for j, key in zip(kids, keys)]
                    missed = int(not mixed) + sum(m for m, _ in costs)
                    added = sum(a for _, a in costs)
                    for cuts in product((False, True), repeat=len(kids)):
                        if any(cut and not visit
                               for cut, (_, _, visit) in zip(cuts, keys)):
                            continue
                        chosen = tuple(parent[j] for cut, j in zip(cuts, kids) if cut)
                        hit = frozenset().union(*chosen, *(h for _, h, _ in keys))
                        if not forgotten <= hit:
                            continue
                        seen = mixed or any(visit and not cut
                                            for cut, (_, _, visit) in zip(cuts, keys))
                        if i == root and not seen:
                            continue
                        key = (flips & keep, hit & keep, seen)
                        cost = (missed, added + len(chosen))
                        if key not in tables[i] or cost < tables[i][key][0]:
                            tables[i][key] = cost, keys, flips - keep, chosen
        if not tables[root]:
            return None
        best_roots.append((root, next(iter(tables[root]))))
    assert len(parent) == len(faces)
    costs = [tables[i][key][0] for i, key in best_roots]
    switches, added_edges = set(), set()
    stack = list(best_roots)
    while stack:
        i, key = stack.pop()
        _, keys, flips, chosen = tables[i][key]
        switches.update(flips)
        added_edges.update(chosen)
        stack.extend(zip(children[i], keys))
    cost = (sum(m for m, _ in costs), sum(a for _, a in costs))
    return cost, switches, added_edges
