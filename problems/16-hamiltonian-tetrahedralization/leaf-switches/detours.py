"""Check the choices in the eight-cycle group, ladder counts and exact flips."""

from collections import defaultdict
from itertools import combinations, product
from examples import eight, strip, EIGHT, STRIP
from check import (Sphere, components, edge_count, signs_and_hulls, flip,
                   assert_path, audit_mesh, volume)


def ladder(T, top, low, chain):
    return [[T.index[tuple(sorted((b, u, v)))] for u, v in zip(chain, chain[1:])]
            for b in (low, top)]


def lifted(S, top, low, chain, skip):
    """Replace the opposite visit by a zigzag, keeping the rest of the cycle."""
    graph, miss = S.arcs(S.blue ^ {top})
    assert len(components(graph)) == 1
    rails = ladder(S, top, low, chain)
    length = len(chain)-1
    assert set(rails[1]) <= miss and set(rails[0]).isdisjoint(miss)
    assert all(v in graph[u] for u, v in zip(rails[0], rails[0][1:]))
    assert not S.rim.intersection(chain[1:-1])
    for x in chain[1:-1]:
        assert len(S.adj[x]) == 4
    order = []
    row = 0
    for col in range(length):
        order.append(rails[row][col])
        if col != skip:
            row ^= 1
            order.append(rails[row][col])
    assert row == 0
    for a, b in zip(rails[0], rails[0][1:]):
        graph[a].remove(b)
        graph[b].remove(a)
    for a, b in zip(order, order[1:]):
        assert b in S.dual[a]
        graph[a].add(b)
        graph[b].add(a)
    graph = {v: N for v, N in graph.items() if N}
    missing = set(S.dual) - set(graph)
    assert len(components(graph)) == 1 and all(len(val) == 2 for val in graph.values())
    assert graph[S.f] == S.initial[S.f]
    assert len(missing) == len(miss) - length + (skip is not None)
    assert all(not S.dual[t] & missing for t in missing)
    return graph, missing


def eight_group(s):
    S = Sphere(*eight(s))
    assert len(S.initial) == len(S.T) and len(components(S.initial)) == 2
    assert len(S.adj[3]) == s+5
    B = {0, 2, 3, 4, 7}
    options = {}
    for b in B:
        assert len(S.blue & S.adj[b]) == 2 and b not in S.rim
        graph, missed = S.arcs(S.blue ^ {b})
        assert len(components(graph)) == 1
        if b == 3 and s > 1:
            chain = [13] + list(range(15, s+14)) + [14]
            if s % 2:
                for col in range(s):
                    lifted(S, 3, 5, chain, col)
            else:
                lifted(S, 3, 5, chain, None)
            for i in ladder(S, 3, 5, chain)[1]:
                missed.remove(i)
        options[b] = [set(S.T[t]) - {b} for t in missed]
    assert options[3] and len(options[3]) == 1+(s == 1)
    assert all(len(opts) == 1 for b, opts in options.items() if b != 3)
    for chosen in product(*options.values()):
        selected = dict(zip(options, chosen))
        H = defaultdict(set)
        for x, y in chosen:
            H[x].add(y)
            H[y].add(x)
        C = [U for U in components(H) if not U & S.rim
             and sum(len(H[u]) for u in U) == 2*(len(U)-1)]
        leaves = (8, 10) if selected[3] == {9, 10} else (11, 14)
        slots = []
        for y in leaves:
            x, = S.adj[y] - S.blue
            assert y not in S.rim and x in H[y]
            intermediate = S.adj[y] - {x} - S.adj[x]
            assert intermediate <= B | S.rim
            deps = set().union(*(selected[b] for b in intermediate - S.rim))
            slots.append({(j, role) for j, U in enumerate(C)
                          for role, D in enumerate(({y}, deps)) if U & D})
        assert len(slots[0]) == 1 and slots[0] == slots[1]


def cyclic_order(S, graph):
    out = []
    last = S.f
    current = min(graph[last])
    while current != S.f:
        out.append(current)
        last, current = current, next(iter(graph[current] - {last}))
    assert len(out) == len(graph)-1
    return out


def replay(name, S, points, top, low, chain):
    P, exterior, free, _ = signs_and_hulls(S, points)
    p = len(points)
    runs = 0
    for col in range(len(chain)-1):
        graph, miss = lifted(S, top, low, chain, col)
        order = cyclic_order(S, graph)
        choices = [[a for a in combinations(S.T[i], 2) if a in free]
                   for i in sorted(miss)]
        for chosen in product(*choices):
            mesh = {frozenset((*t, p)) for t in S.T if t != S.F}
            size = sum(abs(volume(P, c)) for c in mesh)
            path = [frozenset((*S.T[v], p)) for v in order]
            contacts = [frozenset((t & S.rim) | {p}) for t in (path[0], path[-1])]
            assert {tuple(sorted(t - {p})) for t in contacts} == S.turn
            assert_path(path, contacts)
            audit_mesh(mesh, P, exterior, size)
            for u, v in chosen:
                flip(P, {p, u, v}, path, mesh, contacts)
                audit_mesh(mesh, P, exterior, size)
            assert set(path) == mesh and len(path) == len(mesh)
            runs += 1
            if runs == 1:
                print(name, 'first feasible skip', col+1, 'exchanges', chosen)
                print('path', [tuple(sorted(t)) for t in path])
    print(name, 'feasible skip and side choices', runs)
    assert runs > 0


def small_counts():
    for s in range(1, 6):
        S = Sphere(*strip(s))
        assert len(S.vertices) == s+10
        assert len(S.adj[2]) == len(S.adj[4]) == s+4
        answer = edge_count(S)
        print('s =', s, 'cycles', answer)
        assert answer == (0 if s % 2 else 4)
        if s == 1:
            assert len(S.around[10]) == 4
            for i in S.around[10]:
                assert edge_count(S, i) == 2
    for s in range(2, 26):
        S = Sphere(*strip(s))
        chain = [9] + list(range(11, 10+s)) + [10]
        if s % 2 == 0:
            lifted(S, 2, 4, chain, None)
        else:
            for col in range(s):
                lifted(S, 2, 4, chain, col)
    print('strip lengths 2,...,25, all skip positions passed')


if __name__ == '__main__':
    small_counts()
    for i in range(1, 26):
        eight_group(i)
    print('eight-cycle groups s = 1,...,25 passed')
    replay('strip s=3', Sphere(*strip(3)), STRIP, 2, 4, [9, 11, 12, 10])
    replay('eight s=5', Sphere(*eight(5)), EIGHT, 3, 5, [13, 15, 16, 17, 18, 14])
