"""Test both formulas on every subset of the facets of a tetrahedron."""
from functools import lru_cache
from itertools import combinations


def dual(faces):
    return {f: {g for g in faces if len(f & g) == 2} for f in faces}


def cover(graph):
    # Minimize the number of path starts in a permutation of all nodes.
    @lru_cache(None)
    def extend(last, left):
        if not left:
            return 0
        return min((v not in graph[last]) + extend(v, left - {v}) for v in left)
    nodes = frozenset(graph)
    return min(1 + extend(v, nodes - {v}) for v in nodes)


base = list(map(frozenset, combinations(range(4), 3)))
checks = 0
for mask in range(16):
    tips = {4+i:f for i,f in enumerate(base) if mask >> i & 1}
    faces = set(base) - set(tips.values())
    for t,f in tips.items():
        faces.update((f - {x}) | {t} for x in f)
    for apex in sorted(set.union(set(range(4)), set(tips))):
        real = dual([f for f in faces if apex not in f])
        if apex in tips:
            model = dual(set(base) - {tips[apex]})
        else:
            model = dual([f for f in base if apex not in f])
            for t,f in tips.items():
                if apex in f:
                    neighbor, = [g for g in base if g != f and f-{apex} <= g]
                    model[t] = {neighbor}
                    model[neighbor].add(t)
        assert cover(real) == cover(model)
        checks += 1
print(f'{checks} apex comparisons across all 16 subsets')
