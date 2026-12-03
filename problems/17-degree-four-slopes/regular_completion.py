"""Exact controls for induced quartic completion. Standard library only."""
from itertools import combinations
from collections import deque


def sparse(n, edges):
    return all(4*len(u)-2*sum(a in u and b in u for a,b in edges) >= 4
               for r in range(1,n+1) for u in combinations(range(n),r))


def complete(n, edges):
    labels = [v for v in range(n) for _ in range(4-sum(v in e for e in edges))]
    r = len(labels)
    assert r >= 4
    result = {(i*n+a, i*n+b) for i in range(2*r) for a,b in edges}
    for i in range(r):
        for j in range(r):
            v = labels[(j-i)%r]
            result.add((i*n+v,(r+j)*n+v))
    return 2*r*n, result


def four_paths(adj, target):
    residual = [dict.fromkeys(neighbors,1) for neighbors in adj]
    for _ in range(4):
        prev = {0:None}
        queue = deque([0])
        while queue and target not in prev:
            x = queue.popleft()
            for y,cap in residual[x].items():
                if cap and y not in prev:
                    prev[y] = x
                    queue.append(y)
        if target not in prev:
            return False
        y = target
        while y:
            x = prev[y]
            residual[x][y] -= 1
            residual[y][x] += 1
            y = x
    return True


def main():
    fixtures = [(1, []), (4, list(combinations(range(4),2))),
                (5, [(a,b) for a,b in combinations(range(5),2) if (a,b) not in [(0,1),(2,3)]]),
                (6, [(a,b) for a in range(3) for b in range(3,6)])]
    for n, edges in fixtures:
        assert sparse(n,edges)
        N, full = complete(n,edges)
        adj = [set() for _ in range(N)]
        for a,b in full:
            adj[a].add(b)
            adj[b].add(a)
        assert all(len(v)==4 for v in adj)
        assert {(a,b) for a,b in full if b<n} == set(edges)
        assert all(four_paths(adj,v) for v in range(1,N))
        assert all(a//n==b//n==c//n for a,b in full for c in adj[a]&adj[b])
        print(f'{n} vertices embed in a checked {N}-vertex host')
    assert not sparse(5,list(combinations(range(5),2))[1:])


if __name__ == '__main__':
    main()
