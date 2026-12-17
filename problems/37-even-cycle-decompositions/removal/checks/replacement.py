"""Direct cycle expansion and suppression check on a 16-vertex graph."""
if not __debug__:
    raise RuntimeError("These tests require assertions enabled.")
from itertools import combinations
from cliques import q, pairs, matchings, cut, partitions

def cycle(V):
    return tuple(tuple(sorted(e)) for e in zip(V, V[1:] + V[:1]))

W = (4, 5, 6, 7)
H = pairs + tuple(combinations(W, 2)) + tuple(zip(q, W))
marks = {(0,1):(8,12), (1,3):(9,), (4,5):(10,), (0,2):(11,), (0,3):(13,), (6,7):(14,), (1,2):(15,)}
C = cycle(tuple(range(8,16)))

def expand(E):
    result = []
    for u, v in E:
        P = (u,) + marks.get((u, v), ()) + (v,)
        result.extend(tuple(sorted(pair)) for pair in zip(P, P[1:]))
    return tuple(result)

G = C + expand(H)
V = tuple(range(16))
assert len(G) == len(set(G)) == 32 and all(len(cut(G, {v})) == 4 for v in V)
assert all(not set(cycle(t)) <= set(G) for t in combinations(V, 3))
assert all(len(cut(G, s)) >= 6 for s in partitions(V) if 2 <= len(s) <= 14)

def suppress(D):
    base = set(V).difference(*D)
    remaining = set(G) - set(D)
    edges = []
    for v in base:
        while any(v in e for e in remaining):
            u = v
            while True:
                e = next(e for e in remaining if u in e)
                remaining.remove(e)
                u = sum(e) - u
                if u in base:
                    break
            edges.append(tuple(sorted((v, u))))
    assert not remaining and all(u != v for u, v in edges)
    assert len(base) >= 2 and min(len(cut(edges, S)) for S in partitions(base)) >= 4
    return edges

def cliques(E):
    return [t for t in combinations(V,4) if set(combinations(t,2)) <= set(E)]

assert sorted(suppress(C)) == sorted(H)
print('Initial cliques', cliques(H))
for M in matchings:
    if not any(e in marks for e in M):
        continue
    D = expand([e for e in pairs if e not in M])
    J = suppress(D)
    assert len(D) == 8 and not cliques(J)
    assert not any(v in e for v in W for e in D)
    print('Kept', M, 'replacement length', len(D), 'cliques', cliques(J))

# This example exercises the exchange, without the minimum-length
# hypothesis. The square below itself attains the minimum for each
# root in W and also for an empty root set.
square = cycle((0, 8, 12, 11))
assert set(square) <= set(G) and set(W).isdisjoint(set().union(*square))
R = suppress(square)
assert not cliques(R)
print('Shorter removable square disjoint from W', square, 'cliques', cliques(R))
