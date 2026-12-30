"""Optimize nonnegative omission costs by sweeping the faces in cycle order."""
from collections import defaultdict, deque
from itertools import accumulate
from orders import accepts, edge, sides, solve


def transfer(previous, m, weights, clauses, profile):
    """One face between chains of lengths len(previous) and m.

    profile[v] is (chain number, smallest position making v red).
    Each edge weight is the sum from the incident triangles in this face.
    """
    n = len(previous)
    red = [0] * (m + 1)
    blue = [n-1] * (m + 1)
    for clause in clauses:
        positive = clause[0] > 0
        cut = [n, m] if positive else [0, 0]
        for lit in clause:
            assert (lit > 0) == positive
            k, j = profile[abs(lit)-1]
            cut[k] = (min if positive else max)(cut[k], j)
        a, b = cut
        if positive:
            red[b] = max(red[b], a)
        else:
            blue[b] = min(blue[b], a-1)
    lo = list(accumulate(reversed(red), max))[::-1]
    hi = list(accumulate(blue, min))

    unary = [[0]*(n+1), [0]*(m+1)]
    cross = [[0]*(n+1), [0]*(m+1)]
    for (a, b), value in weights.items():
        i, p = profile[a]
        j, q = profile[b]
        if i == j:
            unary[i][min(p, q)] += value
            unary[i][max(p, q)] -= value
        else:
            cross[i][p] += value
            cross[j][q] += value
    L, R = [list(accumulate(x)) for x in unary]
    A, B = [list(accumulate(x)) for x in cross]

    # The admissible predecessor interval moves right as j decreases.
    queues = {s: deque() for s in (-1, 1)}
    end = -1
    result, choices = [None]*m, [None]*m
    for j in reversed(range(m)):
        while end < hi[j]:
            end += 1
            if previous[end] is None:
                continue
            for s, Q in queues.items():
                value = previous[end]+L[end]+s*A[end]
                while Q and Q[-1][0] <= value:
                    Q.pop()
                Q.append((value, end))
        for s, Q in queues.items():
            while Q and Q[0][1] < lo[j+1]:
                Q.popleft()
            if not Q:
                continue
            value = Q[0][0]+R[j]-s*B[j]
            if result[j] is None or result[j] < value:
                result[j], choices[j] = value, Q[0][1]
    return result, choices


def optimize(d, rank, G, weights):
    """Minimize total weight missed. The cap has cost zero."""
    assert len(weights) == len(d.T) and min(weights) >= 0 and weights[d.cap] == 0
    clauses, groups, ids, windows = d.core(rank, G, indexed=True)
    model = solve(d.n, clauses)
    if model is None:
        return None
    adj = [[] for _ in d.sites]
    for a, b in G:
        adj[a].append(b)
        adj[b].append(a)
    fixed = set(d.F) | {v for v in d.sites if len(adj[v]) != 2}
    channels, through, crossed = {}, defaultdict(list), {}
    for a in fixed:
        for b in adj[a]:
            if rank[a] > rank[b]:
                continue
            chain = [a, b]
            while chain[-1] not in fixed:
                prev, now = chain[-2:]
                u, = set(adj[now]) - {prev}
                assert rank[now] < rank[u]
                chain.append(u)
            if (a in model) == (chain[-1] in model):
                continue
            assert a in model
            name = edge(a, b)
            channels[name] = chain
            u, v = (ids[t] for t in d.inc[name])
            assert u != v
            for j in (u, v):
                through[j].append(name)
            for p, q in zip(chain, chain[1:]):
                crossed[edge(p, q)] = name
    assert all(len(through[j]) == 2 for j in range(len(groups)))
    start = ids[d.cap]
    x, y, z = d.F
    before = edge(x, y)
    previous = [0]
    j = start
    trace = []
    while True:
        first, second = (ids[t] for t in d.inc[before])
        assert j in (first, second)
        j = second if j == first else first
        if j == start:
            break
        after, = set(through[j]) - {before}
        boundary = defaultdict(list)
        W = defaultdict(int)
        for t in groups[j]:
            for e in sides(d.T[t]):
                W[e] += weights[t]
                if e in G:
                    a, b = e
                    boundary[a].append(b)
                    boundary[b].append(a)
        low = min(boundary, key=rank.__getitem__)
        high = max(boundary, key=rank.__getitem__)
        profile = {}
        for v in boundary[low]:
            path = [low, v]
            active = set()
            while True:
                a, b = path[-2:]
                e = edge(a, b)
                if e in crossed:
                    active.add(crossed[e])
                if b == high:
                    break
                c, = set(boundary[b]) - {a}
                path.append(c)
            name, = active
            assert name in (before, after)
            k = int(name == after)
            chain = channels[name]
            length = len(chain)-1
            for u in path:
                profile.setdefault(u, (k, 0 if u in model else length))
            for i, u in enumerate(chain[1:-1], 1):
                profile[u] = (k, i)
        previous, choices = transfer(previous, len(channels[after])-1, W,
                                     windows[j], profile)
        trace.append((after, choices))
        before = after
    assert len(trace) == len(groups)-1 and before == edge(y, z)
    assert len(previous) == 1 and previous[0] is not None
    R = set(model)
    pos = 0
    for name, choices in reversed(trace):
        for i, v in enumerate(channels[name][1:-1], 1):
            if pos >= i:
                R.add(v)
            else:
                R.discard(v)
        pos = choices[pos]
    assert pos == 0 and accepts(clauses, R)
    missed = sum(weights[t] for t, tri in enumerate(d.T) if len({v in R for v in tri}) == 1)
    assert previous[0] == 2*(sum(weights)-missed)
    return missed, R
