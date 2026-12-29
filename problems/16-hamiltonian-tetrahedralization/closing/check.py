"""Replay the theorem constructions against the actual strip graph."""
from itertools import combinations, product
from random import Random

from strip import (State, admissible, close, parallel_limit,
                   two_switches)


def perfect(xs):
    if not xs:
        yield ()
        return
    for j in range(1, len(xs)):
        for rest in perfect(xs[1:j] + xs[j+1:]):
            yield ((xs[0], xs[j]),) + rest


def mates(pairs):
    p = [-1] * (2*len(pairs))
    for i, j in pairs:
        p[i], p[j] = j, i
    return tuple(p)


def follow(adj):
    assert all(len(v) == 2 for v in adj.values())
    first = next(iter(adj))
    order = [first]
    seen = {first}
    prev, curr = first, adj[first][0]
    while curr != first:
        assert curr not in seen
        seen.add(curr)
        order.append(curr)
        a, b = adj[curr]
        assert prev in (a, b)
        prev, curr = curr, a if prev == b else b
    assert len(order) == len(adj)
    return order


def state_check(m, s):
    n = len(s.x)
    assert n == len(s.p) and 4 <= n < m and not n % 2
    assert all(u < v for u, v in zip(s.x, s.x[1:]+(s.x[0]+m,)))
    assert all(0 <= j < n and j != i and s.p[j] == i
               for i, j in enumerate(s.p))


def recover(adj, ends):
    """Walk disjoint paths. Reject repeated vertices and hidden circuits."""
    index = {v: i for i, v in enumerate(ends)}
    assert len(index) == len(ends) and set(index) <= adj.keys()
    assert all(len(row) == (1 if v in index else 2) for v, row in adj.items())
    seen = set()
    p = [-1]*len(ends)
    for i, root in enumerate(ends):
        if root in seen:
            continue
        seen.add(root)
        prev, v = root, adj[root][0]
        while v not in index:
            assert v not in seen and prev in adj[v]
            seen.add(v)
            u, w = adj[v]
            prev, v = v, w if prev == u else u
        assert v not in seen and adj[v] == [prev]
        seen.add(v)
        p[i], p[index[v]] = index[v], i
    assert len(seen) == len(adj)
    return tuple(p)


def cap_check(m, s, cap, triangles):
    """Derive valid contacts and internal links from the polygon itself."""
    state_check(m, s)
    assert len(triangles) == m-2
    owners = {}
    for i, face in enumerate(triangles):
        assert len(face) == len(set(face)) == 3
        assert all(0 <= v < m for v in face)
        for side in combinations(sorted(face), 2):
            owners.setdefault(side, []).append(i)
    rim = {}
    for j in range(m):
        side = tuple(sorted((j, (j+1) % m)))
        assert side in owners and len(owners[side]) == 1
        rim[j] = owners.pop(side)[0]
    assert len(owners) == m-3 and all(len(v) == 2 for v in owners.values())
    for (a, b), (c, d) in combinations(owners, 2):
        assert not (a < c < b < d or c < a < d < b)
    allowed = {frozenset(pair) for pair in owners.values()}
    assert len(allowed) == m-3
    links, ports = cap
    assert {j % m for j in s.x} == set(ports)
    assert all(rim[j] == u for j, u in ports.items())
    assert len({frozenset(e) for e in links}) == len(links)
    adj = {v: [] for v in range(m-2)}
    for u, v in links:
        assert frozenset((u, v)) in allowed
        adj[u].append(v)
        adj[v].append(u)
    ends = tuple(m+j % m for j in s.x)
    for j, u in ports.items():
        adj[m+j] = [u]
        adj[u].append(m+j)
    assert recover(adj, ends) == s.p


def omissions(m, layer, incoming):
    omitted = set(layer)
    left = {j for j, _ in omitted}
    right = {j for _, j in omitted}
    assert len(layer) == len(left) == len(right) == len(incoming)
    assert left == incoming
    assert all(0 <= j < m and t in (j, (j-1) % m) for j, t in layer)
    return omitted, right


def partial(m, start, end, trace):
    """Derive every intermediate matching from the actual retained edges."""
    state_check(m, start)
    state_check(m, end)
    x, p = start.x, start.p
    for layer in trace:
        dropped, _ = omissions(m, layer, {v % m for v in x})
        adj = {u: [] for u in range(2*m)}
        for j in range(m):
            for t in (j, (j-1) % m):
                if (j, t) not in dropped:
                    adj[j].append(m+t)
                    adj[m+t].append(j)
        for i, j in enumerate(p):
            adj[x[i] % m].append(x[j] % m)
        x = tuple(v if (v % m, v % m) in dropped else v-1 for v in x)
        p = recover(adj, tuple(m+v % m for v in x))
    assert x == end.x and p == end.p


def single(p, q):
    seen = {0}
    stack = [0]
    while stack:
        i = stack.pop()
        for j in (p[i], q[i]):
            if j not in seen:
                stack.append(j)
                seen.add(j)
    return len(seen) == len(p)


def order_check(p, q, i, choice):
    """Apply the reported two switches independently as edits of edge sets."""
    first, answer = choice
    assert type(first) is bool
    n = len(p)
    pairs = {frozenset((u, v)) for u, v in enumerate(p)}
    j = (i+1) % n
    for a in ((i, j) if first else (j, i)):
        edge = frozenset((a, (a+1) % n))
        old = {e for e in pairs if e & edge}
        assert len(old) == 2
        pairs.difference_update(old)
        pairs.update((edge, frozenset().union(*old)-edge))
    assert len(answer) == n
    assert all(0 <= t < n and t != k and answer[t] == k
               for k, t in enumerate(answer))
    assert pairs == {frozenset((u, v)) for u, v in enumerate(answer)}
    assert single(answer, q)


def circuit(m, start, end, trace, caps=None, triangles=None):
    """Ignore the proof's transfer rules and rebuild all vertices and edges."""
    state_check(m, start)
    state_check(m, end)
    assert len(start.x) == len(end.x)
    assert (caps is None) == (triangles is None)
    if caps is not None:
        assert len(caps) == len(triangles) == 2
        for s, cap, faces in zip((start, end), caps, triangles):
            cap_check(m, s, cap, faces)
    adj = {}
    length = len(trace)

    def edge(a, b):
        assert a != b
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)

    prev = {v % m for v in start.x}
    for r, layer in enumerate(trace):
        omitted, right = omissions(m, layer, prev)
        if r:
            for j in prev:
                edge(("b", r-1, j), ("w", r, j))
        for j in range(m):
            for i in (j, (j-1) % m):
                if (j, i) not in omitted:
                    edge(("w", r, j), ("b", r, i))
        prev = right
    assert prev == {x % m for x in end.x}
    for side, (s, part, r) in enumerate([(start, "w", 0), (end, "b", length-1)]):
        if caps is None:
            for i, j in enumerate(s.p):
                if i < j:
                    edge((part, r, s.x[i] % m), (part, r, s.x[j] % m))
            continue
        # The representation of a cap is given in solid.py.
        links, ports = caps[side]
        for x, y in links:
            edge(("c", side, x), ("c", side, y))
        for j, x in ports.items():
            edge(("c", side, x), (part, r, j))
    assert len(adj) == 2*m*length + (0 if caps is None else 2*(m-2))
    return follow(adj)


def local():
    total = 0
    for n in (4, 6, 8):
        match = [mates(p) for p in perfect(tuple(range(n)))]
        for p, q in product(match, repeat=2):
            if single(p, q):
                for i in range(n):
                    order_check(p, q, i, two_switches(p, q, i))
                    total += 1
    print(f"{total} ordered triple checks on single circuits")


def state(rng, m, k, alternating):
    x = tuple(sorted(rng.sample(range(m), 2*k)))
    y = list(range(2*k))
    if alternating:
        a = y[1::2]
        rng.shuffle(a)
        y[1::2] = a
    else:
        rng.shuffle(y)
    return State(x, mates(list(zip(y[::2], y[1::2]))))


def replay(m, x, y, method, extra=0):
    k = len(x.x)//2
    bound = 3*m if method == "sequential" else parallel_limit(k, m-2*k)
    length = bound + extra
    if not admissible(m, x, y, length):
        return False
    trace = close(m, x, y, length, method)
    circuit(m, x, y, trace)
    return True


def samples(number):
    rng = Random(29)
    counts = {}
    for method in ("sequential", "parallel"):
        ok = 0
        while ok < number:
            k = rng.randrange(2, 16)
            h = rng.randrange(1, 10)
            m = 2*k+h
            x = state(rng, m, k, rng.randrange(2))
            y = state(rng, m, k, rng.randrange(2))
            try:
                ok += replay(m, x, y, method, ok % 4)
            except Exception:
                print(method, m, x, y, ok % 4)
                raise
        counts[method] = ok
    print("Additional fixed-seed replays", counts)


def small():
    k, m = 2, 5
    family = [State(x, mates(p)) for x in combinations(range(m), 2*k)
              for p in perfect(tuple(range(2*k)))]
    total = 0
    for x, y in product(family, repeat=2):
        for method, extra in product(("sequential", "parallel"), (0, 1)):
            total += replay(m, x, y, method, extra)
    print(f"{total} admissible width-five replays")


if __name__ == "__main__":
    assert __debug__, "run with assertions enabled"
    local()
    small()
    samples(160)
