"""Compare fixed-port traversals with the tree criteria on all small subcubic trees."""
from functools import lru_cache
from itertools import combinations


def tree_key(tree):
    def rooted(v, parent):
        return '(' + ''.join(sorted(rooted(u,v) for u in tree[v] if u!=parent)) + ')'
    return min(rooted(v,-1) for v in range(len(tree)))


def extend_trees(trees):
    found = {}
    for tree in trees:
        n = len(tree)
        for v in range(n):
            if len(tree[v]) < 3:
                new = [row[:] for row in tree] + [[v]]
                new[v].append(n)
                found[tree_key(new)] = new
    return found.values()


def spine_data(tree, s, t):
    parents = {s: None}
    queue = [s]
    for v in queue:
        for u in tree[v]:
            if u not in parents:
                parents[u] = v
                queue.append(u)
    spine = set()
    v = t
    while v is not None:
        spine.add(v)
        v = parents[v]
    off = {v: len(set(tree[v])-spine) for v in spine}
    shape = max(off.values()) <= 1 and all(len(tree[v])<=2 for v in queue if v not in spine)
    return spine, off, shape


def search(tree, s, t, flip):
    # A flipped column has three side owners. Internal tree edges use
    # the first degree-many owners, leaving rim ports for marked ends.
    cells = [[(v,i) for i in range(3 if v==flip else 2)] for v in range(len(tree))]
    nodes = [p for group in cells for p in group]
    index = {p:i for i,p in enumerate(nodes)}
    adj = [0]*len(nodes)

    def link(p,q):
        i,j = index[p],index[q]
        adj[i] |= 1<<j
        adj[j] |= 1<<i

    def owner(v,u,layer):
        return (v, tree[v].index(u) if v==flip else layer)

    for v,row in enumerate(tree):
        for p,q in combinations(cells[v],2):
            link(p,q)
        for u in row:
            if u>v:
                for layer in range(2):
                    link(owner(v,u,layer),owner(u,v,layer))
    a,b = [index[v,len(tree[v]) if flip==v else 0] for v in (s,t)]

    @lru_cache(None)
    def dfs(v, left):
        if v==b:
            return left==0
        choices = adj[v] & left
        while choices:
            bit = choices & -choices
            choices ^= bit
            if dfs(bit.bit_length()-1,left^bit):
                return True
        return False

    return dfs(a, ((1<<len(nodes))-1) ^ (1<<a))


def verify(limit=8):
    trees = [[[1],[0]]]
    checked = flipped = types = 0
    for size in range(2,limit+1):
        for tree in trees:
            types += 1
            ends = [v for v,row in enumerate(tree) if len(row)<=2]
            for s,t in combinations(ends,2):
                spine, off, shape = spine_data(tree,s,t)
                expected = shape and len(spine)%2==0
                assert search(tree,s,t,None)==expected, (tree,s,t)
                checked += 1
                for v in range(size):
                    expected = shape and v in spine and off[v]==0
                    assert search(tree,s,t,v)==expected, (tree,s,t,v,expected)
                    flipped += 1
        if size<limit:
            trees = extend_trees(trees)
    print(f'{types} trees, {checked} fixed-end prisms and {flipped} single-column flips')


if __name__=='__main__':
    verify()
