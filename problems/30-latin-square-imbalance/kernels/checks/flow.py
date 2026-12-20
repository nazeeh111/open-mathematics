"""Grid and integral flow routines from the companion paper on deletions."""
from collections import deque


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


def colour(n, edges, ranks, rng):
    """Euler splitting for even degrees, integral matching for odd degrees."""
    d = len(ranks)
    if d == 1:
        assert len(edges) == n
        for i, j in edges:
            yield i, j, ranks[0]
        return
    if d % 2:
        a, b = 2*n, 2*n+1
        F = Flow(b+1)
        for i in range(n):
            F.edge(a, i, 1)
            F.edge(n+i, b, 1)
        rng.shuffle(edges)
        arcs = [(i, j, F.edge(i, n+j, 1)) for i, j in edges]
        assert F.send(a, b) == n
        rest = []
        for i, j, ar in arcs:
            if ar[1]:
                rest.append((i, j))
            else:
                yield i, j, ranks[-1]
        yield from colour(n, rest, ranks[:-1], rng)
    else:
        adj = [set() for _ in range(2*n)]
        for i, j in edges:
            adj[i].add(n+j)
            adj[n+j].add(i)
        halves = [[], []]
        for v in range(n):
            while adj[v]:
                i = v
                while adj[i]:
                    j = adj[i].pop()
                    adj[j].remove(i)
                    halves[int(i >= n)].append((min(i, j), max(i, j)-n))
                    i = j
                assert i == v
        for part, rank in zip(halves, (ranks[:d//2], ranks[d//2:])):
            yield from colour(n, part, rank, rng)
