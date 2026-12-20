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
