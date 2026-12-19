"""Minimum-weight horizontal choices, followed by direct paths in the core."""
from graph import system, components, pairs, edge, order


def compact(G, S, weight=lambda a, b: 1):
    V, fixed, boxes, _ = system(G, S)
    n = len(G)
    E = fixed.copy()
    for h, v in boxes.values():
        E.update(v)
    root, join = components(V, E)
    count = len(set(map(root, V)))
    # Recover the cycles on the original labels by suppressing detours.
    W = set(range(n))-{s for s in S if G[s][0] not in S}
    reduced = set()
    for a, (x, y, z) in enumerate(G):
        if a in S:
            if x in S:
                reduced.add(edge(a, x))
        else:
            reduced.add(edge(a, y))
            reduced.add(edge(a, z))
    assert len(reduced) == len(W)
    reduced_root, _ = components(W, reduced)
    assert set(map(root, W)) == set(map(root, V))
    assert len(set(map(reduced_root, W))) == count
    assert all(root(a) == root(b) for a, b in reduced)
    assert all(root(a) == root(a+n) for a in range(n) if a not in S)
    cost = 0
    tree = []
    for price, key in sorted((weight(*h[0]), k) for k, (h, v) in boxes.items()):
        h, v = boxes[key]
        assert price >= 0
        if join(*h[0]):
            E.difference_update(v)
            E.update(h)
            cost += price
            tree.append(h[0])
    assert len(tree)+1 == count
    walk = order(V, E)
    local = pairs(G, S, walk)
    support = {e for e in E if max(e) < n}
    assert len(support) == n//2+sum(G[s][2] in S for s in S)//2+count-1
    # A two-node path with both ends outside S uses one B-edge. Its two
    # inner labels are neighbors. Shorten the entire detour to that step.
    suppress = set()
    for a, b in support:
        if a not in S and b not in S and 2 in local[a] and 2 in local[b]:
            assert G[a][1] == b
            suppress.update((a, b))
    short = [a for a in walk if a not in suppress]
    assert len(short) >= 3
    assert all((v >= n and u >= n and v-n in G[u-n]) or edge(u, v) in E
               for u, v in zip(short, short[1:]+short[:1]))
    keep = {e for e in support if suppress.isdisjoint(e)}
    sp = [sum(G[s][j] not in S for s in S) for j in range(3)]
    assert len(keep) <= 3*len(tree)+(len(S)-sp[0])//2+2*sp[0]+sp[1]
    return cost, tree, support, keep, short
