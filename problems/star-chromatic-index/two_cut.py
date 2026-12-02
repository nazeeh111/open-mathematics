"""Build and verify two fixed colored exteriors of a two-edge cut."""
from collections import defaultdict
from itertools import permutations, product
from pilot import accepts_constraints, named_constraints


def tree(shared, change_second=False):
    rows = [(0, 1, 0)]
    n = 2
    for root in (0, 1):
        def append(u, c):
            nonlocal n
            if shared and root and change_second:
                c = (0, 3, 4, 1, 2, 5)[c]
            rows.append((u, n, c))
            n += 1
            return n - 1
        for i in (1, 2):
            t = i if shared else i+2*root
            v = append(root, t)
            if shared:
                for r in ((3, 4) if i == 1 else (5,)):
                    append(append(v, r), t)
            else:
                for r in (0, 5):
                    append(v, r)
    return rows, n


def cubic_shore(shared, change_second=False):
    rows, n = tree(shared, change_second)
    base = defaultdict(list)
    for u, v, c in rows:
        base[u].append((v, c))
        base[v].append((u, c))
    completion = {3: 0, 5: 0, 7: 3, 8: 0, 11: 0, 13: 0,
                  15: 1 if change_second else 3, 16: 0} if shared else {}
    assert set(completion) == {v for v in base if len(base[v]) == 2}
    result = [(u+n*i, v+n*i, c) for i in range(4) for u, v, c in rows]
    for v, c in completion.items():
        for i in (0, 2):
            result.append((v+i*n, v+(i+1)*n, c))
    for v, neighbors in base.items():
        if len(neighbors) != 1:
            continue
        parent, _ = neighbors[0]
        forbidden = {c for _, c in base[parent]}
        if parent in completion:
            forbidden.add(completion[parent])
        a, b, c = sorted(set(range(6))-forbidden)[:3]
        for i, shade in enumerate((a,b,a,c)):
            result.append((v+i*n, v+((i+1)%4)*n, shade))
    edges = [(u, v) for u, v, _ in result]
    colors = [c for _, _, c in result]
    assert accepts_constraints(named_constraints(edges), colors)
    check_graph(edges)
    return edges, colors, 4*n


def check_graph(edges):
    adj = defaultdict(list)
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges)
    for index, (u, v) in enumerate(edges):
        assert u != v
        adj[u].append((v, index))
        adj[v].append((u, index))
    assert all(len(nbrs) == 3 for nbrs in adj.values())
    for omit in range(len(edges)):
        reached = {0}
        queue = [0]
        for u in queue:
            for v, e in adj[u]:
                if e != omit and v not in reached:
                    reached.add(v)
                    queue.append(v)
        assert reached == adj.keys()


def join(left, right):
    le, lc, n = left
    re, rc, _ = right
    edges = le[1:] + [(u+n,v+n) for u,v in re[1:]] + [(0,n),(1,n+1)]
    return edges, lc[1:], rc[1:]


def run():
    left = cubic_shore(False)
    right = cubic_shore(True)
    edges, lc, rc = join(left, right)
    constraints = named_constraints(edges)
    check_graph(edges)
    seam = len(edges)-2
    incident, windows = constraints
    crossing = ([p for p in incident if max(p) >= seam],
                [(p,q) for p,q in windows if max(*p,*q) >= seam])
    successful = 0
    for perm in permutations(range(6)):
        old = lc + [perm[c] for c in rc]
        for pair in product(range(6), repeat=2):
            successful += accepts_constraints(crossing, old + list(pair))
    assert successful == 0
    print("Rejected 720 x 36 fixed-exterior extensions.")
    # Exhibit a six-coloring after changing the right exterior.
    edges2, lc2, rc2 = join(left, cubic_shore(True, True))
    assert edges2 == edges and lc2 == lc
    for perm in permutations(range(6)):
        colors = lc + [perm[c] for c in rc2] + [perm[0]]*2
        if accepts_constraints(constraints, colors):
            print("Global witness:", ''.join(map(str,colors)))
            return
    raise AssertionError("Missing global witness")


if __name__ == '__main__':
    run()
