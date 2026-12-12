"""Exact finite runs of the phase construction with boundary flows.

We use the strip widths of the proof with fixed rational phases.
The small cases include a single bin when there is no interior boundary. All comparisons, including
the order of a + b*sqrt(2), are exact.
"""
from math import isqrt
from random import Random
from collections import deque
from orders import matching, latin, as_square, distances


def grid(n):
    """Sort each row of rx/n + (sqrt(2)/10)*f(r/n)*f(x/n), modulo 1."""
    d = 100*n**5
    root = isqrt(2*d*d)
    period = 10*n*n*d
    # After multiplying by 10*n^2 every comparison, including reduction
    # modulo 1, is of the form a + b*sqrt(2). Nonzero differences have
    # size >= 1/(25*n^2) by conjugation. The approximation errs by <= n^2/d.
    values = []
    for r in range(n):
        row = [(10*n*((r*x) % n)*d + min(r,n-r)*min(x,n-x)*root) % period
               for x in range(n)]
        rank = [None]*n
        for j,x in enumerate(sorted(range(n), key=row.__getitem__)):
            rank[x] = j
        values.append(rank)
    return values


def sort_columns(V, seed):
    n = len(V)
    rng = Random(seed)
    scale = 2*n+1
    phases = [rng.randrange(n)*scale + rng.choice((-1,1))*(i+1) for i in range(n)]
    period = n*scale
    Z = [[None]*n for _ in range(n)]
    for x in range(n):
        y = [(V[r][x]*scale + phases[r]) % period for r in range(n)]
        y = [min(v,period-v) for v in y]
        assert len(set(y)) == n
        for j,r in enumerate(sorted(range(n), key=y.__getitem__)):
            Z[r][x] = j
    return Z


def balance(Z, marks, boundary, width):
    """Unit capacities on the strips. Augment along shortest paths."""
    n = len(Z)
    source, sink = 2*n, 2*n+1
    cap = [dict() for _ in range(2*n+2)]
    cell = []

    def edge(u,v,w):
        cap[u][v] = w
        cap[v][u] = 0

    total = 0
    for r,row in enumerate(Z):
        excess = sum(z < boundary for z in row)-boundary
        if excess > 0:
            total += excess
            edge(source,r,excess)
        if excess < 0:
            edge(r,sink,-excess)
        for x,z in enumerate(row):
            if boundary-width <= z < boundary+width:
                u,v = (r,n+x) if z < boundary else (n+x,r)
                edge(u,v,1)
                cell.append((u,v,r,x))

    used = 0
    while used < total:
        level = [-1]*len(cap)
        level[source] = 0
        queue = deque([source])
        while queue:
            u = queue.popleft()
            for v,w in cap[u].items():
                if w and level[v] < 0:
                    level[v] = level[u]+1
                    queue.append(v)
        if level[sink] < 0:
            return False
        neighbors = [list(c) for c in cap]

        def send(u, amount):
            if u == sink:
                return amount
            while neighbors[u]:
                v = neighbors[u][-1]
                if cap[u][v] and level[v] == level[u]+1:
                    sent = send(v, min(cap[u][v],amount))
                    if sent:
                        cap[u][v] -= sent
                        cap[v][u] += sent
                        return sent
                neighbors[u].pop()
            return 0

        while sent := send(source, total-used):
            used += sent
    for u,v,r,x in cell:
        if cap[u][v] == 0:
            assert marks[r][x] == Z[r][x]
            marks[r][x] = boundary if u < n else boundary-1
    for line in marks + list(zip(*marks)):
        assert sum(x < boundary for x in line) == boundary
    return True


def parameters(n):
    width = 1
    while (width+1)**100 <= n**49:
        width += 1
    edges = list(range(0,n+1,4*width))
    if len(edges) == 1:
        edges.append(n)
    else:
        edges[-1] = n
    return edges, width


def realize(n, seed):
    edges, width = parameters(n)
    Z = sort_columns(grid(n),seed)
    marks = [row.copy() for row in Z]
    for b in edges[1:-1]:
        if not balance(Z,marks,b,width):
            return None
    P = [[None]*n for _ in range(n)]
    for start,end in zip(edges,edges[1:]):
        graph = [{x for x,t in enumerate(row) if start <= t < end} for row in marks]
        assert all(len(line) == end-start for line in graph)
        for rank in range(start,end):
            for r,x in enumerate(matching(graph)):
                assert P[r][x] is None
                graph[r].remove(x)
                P[r][x] = rank
    latin(P)
    assert as_square(as_square(P)) == P
    gap = max(abs(a-b) for row,other in zip(P,Z) for a,b in zip(row,other))
    assert gap <= 10*width
    return P, gap, sum(u!=v for row,other in zip(marks,Z) for u,v in zip(row,other))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    for n in (1,2,4,7,10,16,31,37,52,64,82,88,97,124,145,244):
        edges, width = parameters(n)
        bins = len(edges)-1
        result = realize(n,139641)
        assert result is not None, (n,bins)
        P,gap,shifts = result
        value = distances(P) if n <= 100 else "Latin checks only"
        print(f"n={n:3} bins={bins} w={width} switched={shifts} max rank change={gap} I={value}")
