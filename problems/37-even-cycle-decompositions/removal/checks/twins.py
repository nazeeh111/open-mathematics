"""Check why triangle-freeness off a larger protected set need not cover twins."""
if not __debug__:
    raise RuntimeError("These tests require assertions enabled.")
from itertools import combinations


def edge(a, b):
    return tuple(sorted((a, b)))


def neighbours(vertex, edges):
    return {v if u == vertex else u for u, v in edges if vertex in (u, v)}


def minima(vertices, edges, start):
    # Every cut has a shore of size at most half the order.
    def boundary(shore):
        return sum((u in shore) != (v in shore) for u, v in edges)

    return tuple(min(boundary(set(s)) for s in combinations(vertices, k))
                 for k in range(start, len(vertices) // 2 + 1))


V = set(range(16))
K = {0, 1, 2}
twins = {14, 15}
G = {edge(offset + i, offset + (i + 1) % 7)
     for offset in (0, 7) for i in range(7)}
G |= {(i, i + 7) for i in range(7)}
G |= {(0, 2), (1, 4), (3, 6), (5, 8), (7, 11), (9, 12), (10, 13)}
G -= {(0, 1), (1, 2), (0, 2)}
G |= {(14, 15)} | {(i, j) for i in K for j in twins}

assert all(u < v for u, v in G)
assert all(len(neighbours(x, G)) == 4 for x in V)
assert (14, 15) in G and twins.isdisjoint(K)
assert all(neighbours(t, G) - twins == K for t in twins)
assert not any({edge(a, b), edge(b, c), edge(c, a)} <= G
               for a, b, c in combinations(V - K, 3))
atom_minima = minima(V, G, 2)
assert atom_minima == (6, 6, 6, 6, 8, 8, 8)
print('Triangle-free complement of K, uncovered negative twins 14 and 15')
print('G cut minima, shore sizes 2 through 8', atom_minima)

square = (4, 5, 12, 11)
C = set(square)
cycle_edges = {edge(square[i - 1], square[i]) for i in range(4)}
assert C.isdisjoint(K) and cycle_edges <= G
remaining = G - cycle_edges
paths = [edge(*neighbours(x, remaining)) for x in square]
assert all({a, b} <= V - C and a != b for a, b in paths)
# Lists retain edge multiplicities on suppression.
H = [e for e in remaining if C.isdisjoint(e)] + paths
assert all(sum(x in e for e in H) == 4 for x in V - C)
residual_minima = minima(V - C, H, 1)
assert residual_minima == (4, 6, 6, 6, 6, 6)
print('Suppressed paths in square order', paths)
print('H cut minima, shore sizes 1 through 6', residual_minima)
