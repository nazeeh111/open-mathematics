"""Enumerate Hamiltonian cycles on prisms and examples with separating cuts."""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Use an interpreter with assertions enabled.")


def prism(k):
    return [frozenset([u, (u+1) % k, x]) for u in range(k) for x in [k, k+1]]


def attach(t, slot, n, shift):
    """Remove one triangle on each sphere and identify their boundaries."""
    z = prism(n)
    old = sorted(t[slot])
    sub = dict(zip(sorted(z[0]), old[shift:]+old[:shift]))
    high = max(set.union(set(), *t))+1
    for i in range(n+2):
        if i not in sub:
            sub[i] = high
            high += 1
    return t[:slot]+t[slot+1:]+[frozenset(sub[i] for i in f) for f in z[1:]]


def cycle_deletions(adj, shared):
    """Enumerate perfect matchings and trace each complementary two-factor."""
    omitted = {}

    def go(left):
        if not left:
            a, p = 0, -1
            seen = set()
            while a not in seen:
                seen.add(a)
                p, a = a, min(adj[a]-{p, omitted[a]})
            if len(seen) == len(adj):
                yield {shared[i, j] for i, j in omitted.items()}
            return
        i = min(left, key=lambda j: len(adj[j] & left))
        for j in sorted(adj[i] & left):
            omitted[i], omitted[j] = j, i
            yield from go(left-{i, j})
            del omitted[i], omitted[j]

    yield from go(set(range(len(adj))))


def link(x, adj, t):
    block = {i for i, f in enumerate(t) if x in f}
    first = min(block)
    a, b = first, min(adj[first] & block)
    rim = []
    while True:
        v, = (t[a] & t[b])-{x}
        assert v not in rim
        rim.append(v)
        if b == first:
            break
        c, = (adj[b] & block)-{a}
        a, b = b, c
    assert len(rim) == len(block) and len(rim) % 2 == 0
    return rim


def check(t, counts):
    m = len(t)
    adj = [{j for j, g in enumerate(t) if len(g & f) == 2} for f in t]
    assert len(set(t)) == m and all(len(a) == 3 for a in adj)
    shared = {(i, j): t[i] & t[j] for i, a in enumerate(adj) for j in a}
    edges = set(shared.values())
    assert 2*len(edges) == 3*m
    queue = [0]
    color = {0: 0}
    for i in queue:
        for j in adj[i]:
            if j not in color:
                color[j] = 1-color[i]
                queue.append(j)
            assert color[i] != color[j]
    assert len(color) == m
    matches = list(cycle_deletions(adj, shared))
    assert matches
    omit = {e: {i for i, a in enumerate(matches) if e in a} for e in edges}
    for x in set.union(set(), *t):
        u = link(x, adj, t)
        d = len(u)
        rim = [frozenset((x, i)) for i in u]
        spokes = [frozenset((i, j)) for i, j in zip(u, u[1:]+u[:1])]
        for i, j in combinations(range(d), 2):
            if (i-j) % 2 == 0:
                assert omit[rim[i]] & omit[rim[j]]
                counts[0] += 1
            a, b = spokes[i], spokes[j]
            inside = a | b
            square = (len(inside) == 4 and
                      all(sum(v in e and e <= inside for e in edges) == 2
                          for v in inside))
            assert bool(omit[a] & omit[b]) != square
            counts[1+square] += 1
            if square and d > 4:
                counts[3] += 1
        for e in rim:
            for f in spokes:
                if not e & f:
                    assert omit[e] & omit[f]
                    counts[4] += 1
        for e, f in combinations(rim+spokes, 2):
            assert omit[e]-omit[f] and omit[f]-omit[e]
            assert len(omit[e] | omit[f]) < len(matches)
    return len(matches)


if __name__ == "__main__":
    cases = [prism(k) for k in range(4, 15, 2)]
    for k in [4, 6, 8]:
        t = prism(k)
        for n in [4, 6]:
            for i in range(3):
                u = attach(t, 0, n, i)
                cases.append(u)
                for j in [0, 2*k-2, len(u)-1]:
                    cases.append(attach(u, j, 4, (i+1) % 3))
    count = [0]*5
    print(len(cases), "inputs,", sum(check(t, count) for t in cases), "cycles")
    print("rim pairs, spoke pairs, square exclusions, those on longer rims, mixed", count)
    assert min(count) > 0
