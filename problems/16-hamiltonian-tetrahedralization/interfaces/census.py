"""Independent checks of the marked disk. Standard library, Python 3.10+."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("enable assertions")

DATA = json.loads((Path(__file__).resolve().parent / "disk.json").read_text())
T = list(map(frozenset, DATA["triangles"]))
R = DATA["cap"]
V = set(range(23))
L = {frozenset(e) for e in DATA["hinges"]}
H = frozenset(DATA["extra"])
G = {frozenset(e) for t in T for e in combinations(t, 2)}


def graph(edges):
    return {x: {y for e in edges if x in e for y in e if x != y} for x in V}


def component(x, sites, adj):
    step = [x]
    seen = {x}
    for v in step:
        for w in (adj[v] & sites) - seen:
            step.append(w)
            seen.add(w)
    return seen


def triple_check():
    assert R == 19 and T[R] == {8, 13, 11}
    assert len(T) == len(set(T)) == 42 and len(G) == 63
    assert set().union(*T) == V
    darts = Counter((v[i-1], v[i]) for v in DATA["triangles"] for i in range(3))
    assert len(darts) == 126 and all(n == darts[b, a] == 1 for (a, b), n in darts.items())
    for x, nb in graph(G).items():
        link = graph([f - {x} for f in T if x in f])
        assert all(len(link[y]) == 2 for y in nb)
        assert component(min(nb), nb, link) == nb
    assert L == {frozenset(e) for e in [(7, 9), (8, 10), (9, 12), (8, 14), (9, 20)]}
    assert H == {0, 1}
    pairs = [frozenset(i for i, t in enumerate(T) if e <= t) for e in L | {H}]
    assert all(len(p) == 2 for p in pairs) and len(set().union(*pairs)) == 12
    outer = {i for i, t in enumerate(T) if len(t & T[R]) == 2}
    assert outer == {14, 20, 23} and not (outer | {R}) & set().union(*pairs)
    for deleted in (L, L | {H}):
        adj = graph(G - deleted)
        for x, y in combinations(V, 2):
            W = V - {x, y}
            assert component(min(W), W, adj) == W
    order = DATA["peel"]
    assert sorted(order) == sorted(V - T[R])
    U = set(V)
    for i in order:
        assert len(graph(G - L)[i] & U) <= 3
        U.remove(i)


def coloring_counts(blue_tip, permitted):
    # Insert in reverse order. A new monochromatic cycle occurs precisely
    # when two already inserted neighbors lie in the same tree.
    A = graph(G - permitted)
    B = graph(G)
    order = list(reversed(DATA["peel"]))
    result = [0, 0]

    def extend(i, U, W):
        if i == len(order):
            result[0] += 1
            if component(min(U), U, B) == U and component(min(W), W, B) == W:
                result[1] += 1
            return
        v = order[i]
        for group in (U, W):
            left = A[v] & group
            while left:
                x = left.pop()
                if left & component(x, group, A):
                    break
            else:
                group.add(v)
                extend(i + 1, U, W)
                group.remove(v)

    extend(0, {blue_tip}, set(T[R]) - {blue_tip})
    return tuple(result)


def switch(edge):
    i, j = [k for k, t in enumerate(T) if edge <= t]
    a, b = sorted(edge)
    new = T[i] ^ T[j]
    assert new not in G
    faces = T.copy()
    # Agree with the positive tour atFlat in InterfaceDisk.lean and make.py.
    faces[i], faces[j] = new | {b}, new | {a}
    return faces, (L - {edge}) | {new}


def cycles(faces, permitted):
    """Direct independent enumeration. Choose zero or one omission per pair.
    In the induced graph remove a perfect matching on the remaining cubic
    nodes and require a single component.
    """
    N = set(range(len(faces)))
    adj = {i: {j for j in N if len(faces[i] & faces[j]) == 2} for i in N}
    assert all(len(q) == 3 for q in adj.values())
    pairs = [[i for i in N if e <= faces[i]] for e in permitted]
    counts = Counter()
    for omitted in product(*[[None] + p for p in pairs]):
        active = N - set(omitted)
        D = {v: adj[v] & active for v in active}
        if min(map(len, D.values())) < 2:
            continue

        def search(A):
            if not A:
                if component(R, active, D) == active:
                    a, b = D[R]
                    x, = faces[R] & faces[a] & faces[b]
                    counts[x, len(faces) - len(active)] += 1
                return
            v = min(A, key=lambda u: len(D[u] & A))
            for w in D[v] & A:
                D[v].remove(w)
                D[w].remove(v)
                search(A - {v, w})
                D[w].add(v)
                D[v].add(w)

        search({v for v in active if len(D[v]) == 3})
    return counts


def totals(table):
    return tuple(sum(v for (x, _), v in table.items() if x == u) for u in (8, 13, 11))


def verify_proof():
    # Rebuild the formula from the colored graph and the specified cuts.
    tiles = DATA["groups"]
    assert sorted(x for g in tiles for x in g) == list(range(42))
    assert all(len(g) in (1, 2) for g in tiles)
    assert {T[a] & T[b] for g in tiles if len(g) == 2 for a, b in [g]} == L
    rules = [[(8, True)], [(11, False)], [(13, False)]]
    for group in tiles:
        sites = set().union(*(T[i] for i in group))
        for c in [True, False]:
            rules.append([(x, c) for x in sorted(sites)])
    A = graph(G)
    for U, x, c, nbr in DATA["cuts"]:
        assert x in U and set(U) <= V and (8 if c else 13) not in U
        assert sorted(set().union(*(A[v] for v in U)) - set(U)) == nbr
        rules.append([(x, not c)] + [(v, c) for v in nbr])

    def walk(t, f):
        if len(t) == 4:
            x, yes, no, _ = t
            assert x in V - f.keys()
            return 1 + walk(yes, f | {x: True}) + walk(no, f | {x: False})
        assert 0 <= t[0] < len(rules)
        rest = [(x, c) for x, c in rules[t[0]] if x not in f or f[x] == c]
        if len(t) == 1:
            assert not rest
            return 1
        _, b, tail = t
        x, y = divmod(b, 2)
        assert x in V - f.keys() and rest == [(x, not y)]
        return 1 + walk(tail, f | {x: not y})

    print("clauses, proof nodes", len(rules), walk(DATA["proof"], {}))


def main():
    triple_check()
    verify_proof()
    forest = [coloring_counts(x, L) for x in (8, 13, 11)]
    assert forest == [(385, 0), (226, 112), (226, 112)]
    print("forest, connected", forest)
    plain = cycles(T, L)
    assert totals(plain) == (0, 112, 112)
    augmented = cycles(T, L | {H})
    assert totals(augmented)[0] == 36
    changed, permissions = switch(frozenset({7, 9}))
    assert changed[11] == {9, 10, 3} and changed[17] == {7, 3, 10}
    turned = cycles(changed, permissions)
    assert totals(turned)[0] == 90 and turned[8, 0] == 70
    for title, row in [("original", plain), ("extra", augmented), ("new diagonal", turned)]:
        print(title, sorted(row.items()))
    # A single flat hinge with no relative degree bound does not suffice.
    e = frozenset({9, 12})
    weak = [coloring_counts(x, {e}) for x in (8, 13, 11)]
    assert [h[0] for h in weak] == [0, 36, 36]
    faces, _ = switch(e)
    assert totals(cycles(T, {e}))[0] == totals(cycles(faces, {frozenset({10, 14})}))[0] == 0
    print("one pair only", weak)


if __name__ == "__main__":
    main()
