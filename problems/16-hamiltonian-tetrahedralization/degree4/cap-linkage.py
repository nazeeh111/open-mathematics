"""Exhaustive two-pair, fixed-layer comparison on small tree prisms."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

extend_trees = run_path(str(Path(__file__).with_name('cap-tree.py')))['extend_trees']


def spine(tree, a, b):
    parents = {a: None}
    queue = [a]
    for v in queue:
        for u in tree[v]:
            if u not in parents:
                parents[u] = v
                queue.append(u)
    result = []
    while b is not None:
        result.append(b)
        b = parents[b]
    return result[::-1]


def chain_assignment(tree, usage):
    # Pick a predecessor toward the root for each zero-spine vertex.
    # Injectivity enforces at most one child even at a singly used root.
    vacant = [v for v in range(len(tree)) if not usage[v]]
    options = [[u for u in tree[v] if usage[u]<2] for v in vacant]
    for parents in product(*options):
        if len(set(parents)) != len(parents):
            continue
        parent = dict(zip(vacant, parents))
        # In a tree the only possible directed cycles are opposite arcs.
        if all(parent.get(u)!=v for v,u in parent.items()):
            return True
    return False


def predicted(tree, pairs):
    routes = [spine(tree, a//2,b//2) for a,b in pairs]
    usage = [sum(v in route for route in routes) for v in range(len(tree))]
    occupied = set()
    for route,(a,b) in zip(routes,pairs):
        layer = a%2
        for v in route:
            if usage[v]==1:
                layer ^= 1
            else:
                if (v,layer) in occupied:
                    return False
                occupied.add((v,layer))
        if layer!=b%2:
            return False
    return chain_assignment(tree,usage)


def graph_search(tree):
    n = 2*len(tree)
    adj = [{v^1} | {2*u+v%2 for u in tree[v//2]} for v in range(n)]
    full = (1<<n)-1

    @lru_cache(None)
    def paths(a,b):
        masks = set()
        def visit(v,mask):
            if v==b:
                masks.add(mask)
                return
            for u in adj[v]:
                if not mask & (1<<u):
                    visit(u,mask | (1<<u))
        visit(a,1<<a)
        return masks

    def test(pairs):
        p,q = pairs
        q_masks = paths(*q)
        return any(full^mask in q_masks for mask in paths(*p))
    return test


def verify(limit=6):
    trees = [[[1],[0]]]
    count = accepted = types = 0
    for n in range(2,limit+1):
        for tree in trees:
            types += 1
            exact = graph_search(tree)
            for a,b,c,d in combinations(range(2*n),4):
                for pairs in (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))):
                    expected = predicted(tree,pairs)
                    assert expected==exact(pairs), (tree,pairs,expected)
                    count += 1
                    accepted += expected
        if n<limit:
            trees = extend_trees(trees)
    print(f'{types} trees, {count} two-pair specifications, {accepted} feasible')


if __name__=='__main__':
    verify()
