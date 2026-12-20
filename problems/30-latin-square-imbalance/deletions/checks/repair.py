"""Build ordinary Latin squares using the two sets of intervals in the proof.

A finite instance is accepted only if the integral flows and edge colorings
actually succeed. The asymptotic size bounds are not used as finite tests.
"""
from collections import deque
from random import Random
from bisect import bisect_right


def folded(p, v):
    return min(v % p, (-v) % p)


def perfect(p):
    assert p > 2 and all(p % i for i in range(2, int(p**.5)+1))
    N = (p-1)//2
    q = [[folded(p, i*x)-1 for x in range(1, N+1)] for i in range(1, N+1)]
    validate(q)
    assert all(3*sum(abs(a-b) for a, b in zip(q[0], row)) == N*(N+1) for row in q[1:])
    return q


def validate(A):
    assert all(sorted(row) == list(range(len(A))) for row in A+list(zip(*A)))


def slabs(n, minimum):
    m = max(1, n//minimum)
    return [k*n//m for k in range(m+1)]


def colour(rows, columns, edges, ranks, gen):
    """Regularize a bipartite graph with dummy edges and match repeatedly."""
    m, d = max(rows, columns), len(ranks)
    adj = [[] for _ in range(m)]
    count = [0]*m
    for i, j in edges:
        adj[i].append(j)
        count[j] += 1
    extra = [j for j, v in enumerate(count) for _ in range(d-v)]
    for row in adj:
        while len(row) < d:
            row.append(extra.pop())
    assert not extra and all(len(row) == d for row in adj)
    todo = set(edges)
    gen.shuffle(ranks)
    for rank in ranks:
        owner = [-1]*m
        def route(i):
            for j in adj[i]:
                if seen[j]:
                    continue
                seen[j] = True
                if owner[j] < 0 or route(owner[j]):
                    owner[j] = i
                    return True
            return False
        for i in range(m):
            seen = [False]*m
            assert route(i)
        for j, i in enumerate(owner):
            adj[i].remove(j)
            if (i, j) in todo:
                todo.remove((i, j))
                yield i, j, rank
    assert not todo


class Flow:
    def __init__(self, n):
        self.g = [[] for _ in range(n)]

    def edge(self, i, j, d):
        a, b = [j, d, None], [i, 0, None]
        a[2], b[2] = b, a
        self.g[i].append(a)
        self.g[j].append(b)
        return a

    def send(self, start, end):
        total = 0
        while True:
            lev = [-1]*len(self.g)
            lev[start] = 0
            queue = deque([start])
            while queue:
                i = queue.popleft()
                for j, cap, _ in self.g[i]:
                    if cap and lev[j] == -1:
                        lev[j] = lev[i]+1
                        queue.append(j)
            if lev[end] == -1:
                return total
            idx = [0]*len(self.g)
            def augment(i, flow):
                if i == end:
                    return flow
                while idx[i] < len(self.g[i]):
                    a = self.g[i][idx[i]]
                    j, cap, back = a
                    if cap and lev[j] == lev[i]+1:
                        f = augment(j, min(flow, cap))
                        if f:
                            a[1] -= f
                            back[1] += f
                            return f
                    idx[i] += 1
                return 0
            while True:
                f = augment(start, 10**8)
                if not f:
                    break
                total += f


def repair(p, removed_rows, removed_cols, w, heavy, seed):
    rng = Random(seed)
    square = perfect(p)
    N, n = len(square), len(square)-len(removed_cols)
    assert n == N-len(removed_rows) and 0 < n < N
    idx = [i for i in range(N) if i+1 not in removed_rows]
    col = [i for i in range(N) if i+1 not in removed_cols]
    rng.shuffle(idx)
    rng.shuffle(col)
    q = [[square[i][j] for j in col] for i in idx]
    before = [[n*(2*v+1)//(2*N) for v in row] for row in q]
    a = [list(row) for row in before]
    # Heavy vertices are listed first on each side.
    h, g = heavy
    W = slabs(n, max(h, g, w*2))
    for l, u in zip(W, W[1:]):
        edges = [(i, j) for i in range(h) for j in range(g) if l <= before[i][j] < u]
        for i, j, v in colour(h, g, edges, list(range(l, u)), rng):
            a[i][j] = v
    for i in range(h):
        free = sorted(set(range(n))-set(a[i][:g]))
        for j, v in zip(sorted(range(g, n), key=q[i].__getitem__), free):
            a[i][j] = v
    for j in range(g):
        free = sorted(set(range(n))-{a[i][j] for i in range(h)})
        for i, v in zip(sorted(range(h, n), key=lambda i: q[i][j]), free):
            a[i][j] = v
    assert all(sorted(t) == list(range(n)) for t in a[:h]+list(zip(*a))[:g])
    borders = slabs(n, 4*w)
    layer = [[bisect_right(borders, x)-1 for x in row] for row in a]
    moved = set()
    for k in borders[1:-1]:
        demand = [sum(x < k for x in row)-k for row in a]
        demand.extend(k-sum(x < k for x in c) for c in zip(*a))
        assert sum(demand) == 0
        cap = max(1, 3*max(map(abs, demand)))
        start, end = 4*n, 4*n+1
        net = Flow(end+1)
        for i, b in enumerate(demand):
            net.edge(2*i, 2*i+1, cap)
            if b > 0:
                net.edge(start, 2*i, b)
            if b < 0:
                net.edge(2*i+1, end, -b)
        arcs = []
        for i in range(h, n):
            for j in range(g, n):
                x = a[i][j]
                if k-w <= x < k+w:
                    u, v, s = (i, n+j, 1) if x < k else (n+j, i, -1)
                    arcs.append((i, j, s, net.edge(2*u+1, 2*v, 1)))
        assert net.send(start, end) == sum(b for b in demand if b > 0)
        for i, j, s, arc in arcs:
            if not arc[1]:
                assert (i, j) not in moved
                layer[i][j] += s
                moved.add((i, j))
    ans = [[-1]*n for _ in range(n)]
    for t, (l, u) in enumerate(zip(borders, borders[1:])):
        edges = [(i, j) for i in range(n) for j in range(n) if layer[i][j] == t]
        assert len(edges) == n*(u-l)
        for i, j, v in colour(n, n, edges, list(range(l, u)), rng):
            assert ans[i][j] == -1
            ans[i][j] = v
    validate(ans)
    peak = max(abs(3*sum(abs(x-y) for x, y in zip(a, b))-n*(n+1))
               for i, a in enumerate(ans) for b in ans[:i]) if n > 1 else 0
    assert all(abs(ans[i][j]-before[i][j]) < 10*w for i in range(h, n) for j in range(g, n))
    return len(moved), len(borders)-1, peak


if __name__ == "__main__":
    examples = [
        (5, {1}, {1}, 1, (0, 0)),
        (47, {1}, {5}, 2, (0, 0)),
        (83, {4}, {6}, 3, (1, 2)),
        (127, {1, 9}, {1, 2}, 4, (2, 1)),
        (179, {1}, {1}, 3, (0, 0)),
        (191, {2, 49, 81}, {1, 2, 3}, 5, (3, 4)),
    ]
    for p, R, C, w, H in examples:
        print("order, transfers, blocks, 3 * max error",
              (p-1)//2-len(C), *repair(p, R, C, w, H, 94274+p), flush=True)
