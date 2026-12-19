"""Small coloured cubic graphs. Compare every box restriction to direct search."""
from collections import Counter
from itertools import combinations, product
from graph import cycle, pairs
from tree import compact

if not __debug__:
    raise RuntimeError("assertions required")


def connected(G, part):
    if not part:
        return False
    Q = [min(part)]
    found = set(Q)
    for b in Q:
        for a in G[b]:
            if a in part and a not in found:
                Q.append(a)
                found.add(a)
    return found == part


def partitions(n, lo=4):
    if n == 0:
        yield []
    for m in range(lo, n+1, 2):
        for t in partitions(n-m, m):
            yield [m]+t


def graphs(n):
    for rings in partitions(n):
        A = [i ^ 1 for i in range(n)]
        B = [None]*n
        offset = 0
        for s in rings:
            for i in range(1, s, 2):
                a, b = offset+i, offset+(i+1) % s
                B[a], B[b] = b, a
            offset += s
        C = [None]*n

        def gen():
            if None not in C:
                g = list(zip(A, B, C))
                if connected(g, set(range(n))):
                    yield g
                return
            a = C.index(None)
            for b in range(a+1, n):
                if C[b] is None and b not in (A[a], B[a]):
                    C[a], C[b] = b, a
                    yield from gen()
                    C[a] = C[b] = None
        yield from gen()


def trial(G, S, tally):
    n = len(G)
    U = set(range(n))-S
    labels = list(range(n))+[n+v for v in sorted(U)]
    valid = []
    boxes = [v for v in sorted(U) if v < G[v][0] and G[v][0] in U]
    outlets = [v for s in S for v in G[s] if v in U]
    data = Counter(outlets)
    tally['sets'] += 1
    tally['multiple'] += int(bool(S) and not connected(G, S))
    tally['repeat'] += int(any(k > 1 for k in data.values()))
    # Compute adjacency at each outer vertex from its two chosen ports,
    # then add the prescribed internal edges. This test uses no switches.
    for selected in product((0, 1), repeat=len(boxes)):
        into = {x for b, bit in zip(boxes, selected) if bit for x in (b, G[b][0])}
        adj = {v: set() for v in labels}
        for v in range(n):
            a, b, c = G[v]
            if v in S:
                adj[v] = {a, b if b in U else n+next(u for u in G[v] if u in U)}
            elif v in into:
                adj[v] = {b, n+v}
            else:
                adj[v] = {a, b}
        for v in U:
            a, b, c = G[v]
            adj[n+v] = {t for t in range(n) if n+v in adj[t]}
            if a in U and v not in into:
                adj[n+v].add(n+a)
            if c in U:
                adj[n+v].add(n+c)
        for v in labels:
            assert len(adj[v]) == 2 and all(v in adj[t] for t in adj[v])
        if connected(adj, set(labels)):
            valid.append(selected)
    assert valid

    def weight(a, b):
        return (17*a+13*b+len(S)) % 11

    price, tree, support, keep, _ = compact(G, S, weight)
    bitset = {x for x, y in tree}
    assert tuple(int(v not in bitset) for v in boxes) in valid
    assert len(tree) == min(len(w)-sum(w) for w in valid)
    assert price == min(sum(weight(v, G[v][0]) for v, t in zip(boxes, w) if not t)
                        for w in valid)
    tally['weighted'] += 1
    tally['shorter'] += len(keep) < len(support)
    for restriction in product((0, 1, 2), repeat=len(boxes)):
        # 0 forces the horizontal edges, 1 forces the two spokes, 2 allows both.
        possible = any(all(t == 2 or a == t for a, t in zip(w, restriction)) for w in valid)
        blocked = {(v, 1, 2) if b == 0 else (v, 0, 1)
                   for v, b in zip(boxes, restriction) if b != 2}
        result = cycle(G, S, blocked)
        assert bool(result) == possible
        if result:
            used = pairs(G, S, result)
            assert not any(set(used[v]) == {i, j} for v, i, j in blocked)
        tally['restrictions'] += 1
        tally['positive'] += bool(result)
    # A restriction inconsistent at a fixed vertex cannot be met.
    if S:
        a = min(S)
        b = 1 if G[a][1] in U else 2
        assert cycle(G, S, {(a, 0, b)}) is None


def main():
    total = Counter()
    for n in (4, 6, 8, 10):
        tally = Counter()
        for G in graphs(n):
            tally['graphs'] += 1
            for m in [0]+list(range(3, n)):
                for t in combinations(range(n), m):
                    S = set(t)
                    if all(len(S.intersection(G[v])) == 2 for v in S):
                        if connected(G, set(range(n))-S):
                            trial(G, S, tally)
        print(n, dict(tally), flush=True)
        total.update(tally)
    print('total', dict(total))


if __name__ == "__main__":
    main()
