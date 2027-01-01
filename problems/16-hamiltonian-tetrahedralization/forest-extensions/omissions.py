"""Exact test permitting designated edge-disjoint monochromatic triangles.

Use arbitrary lists with d(v) <= 2 |L(v)| off the precolored part. The
precolored part may already contain permitted triangles. No planarity is
needed until translating the result to a pentagonal map.
"""

from itertools import combinations, pairwise, product

from extension import components, extendible, offers, roots, transversal
from pentagon import peel, questions


def sides(t):
    return {tuple(sorted(pair)) for pair in combinations(t, 2)}


def suppress(graph, edge):
    x, y = edge
    graph[x].remove(y)
    graph[y].remove(x)


def prepare(graph, colors, triangles):
    g = [set(ns) for ns in graph]
    used = set()
    for face in triangles:
        if not face <= colors.keys() or len({colors[x] for x in face}) > 1:
            continue
        es = sides(face)
        if es & used:
            return None
        used.update(es)
        suppress(g, min(es))
    names = roots(g, colors)
    if names is None:
        return None
    return g, names, used


def isolated_triangle(graph, colors, names, comp, face, lists):
    """Can this component supply just this triangle, making no merger?"""
    vset = comp | colors.keys()
    g = [row & vset if x in vset else set() for x, row in enumerate(graph)]
    # The erased side must be private to the current component.
    suppress(g, min(e for e in sides(face) if set(e) & comp))
    # Joining the original terminal trees of each color rules out any
    # merger between them in a solution of the augmented instance.
    for c in set(colors.values()):
        trees = sorted({names[x] for x in colors if colors[x] == c})
        for x, y in pairwise(trees):
            assert y not in g[x]
            g[x].add(y)
            g[y].add(x)
    choices = [{colors[x]} if x in colors else set(lists[x]) for x in face]
    for c in set.intersection(*choices):
        fixed = {**colors, **dict.fromkeys(face, c)}
        if extendible(g, fixed, lists):
            return True
    return False


def minimum(graph, colors, triangles, lists=None):
    """Least possible number of monochromatic cycles, or None."""
    free = set(range(len(graph))) - colors.keys()
    if lists is None:
        lists = {v: {0, 1} for v in free}
    for v in free:
        assert lists[v] and len(graph[v]) <= 2 * len(lists[v])
    triangles = {frozenset(t) for t in triangles}
    assert all(
        len(t) == 3 and all(y in graph[x] for x, y in sides(t)) for t in triangles
    )
    initial = prepare(graph, colors, triangles)
    if initial is None:
        return None
    g, names, reserved = initial
    choices = []
    aux = {}
    for comp in components(free, g):
        group = offers(comp, g, colors, names, lists)
        if group is None:
            continue
        for t in triangles:
            if not t & comp or sides(t) & reserved:
                continue
            assert t <= (comp | colors.keys())
            if not isolated_triangle(g, colors, names, comp, t, lists):
                continue
            border = tuple(sorted(t & colors.keys()))
            key = border if len(border) == 2 else tuple(sorted(t))
            if key not in aux:
                k = len(graph) + 2 * len(aux)
                aux[key] = (k, k + 1)
            group.add(aux[key])
        choices.append(group)
    fixed = len(reserved) // 3
    labels = set(aux.values())
    for budget in range(min(len(choices), len(labels)) + 1):
        if transversal(choices, labels=labels, budget=budget)[0]:
            return fixed + budget
    return None


def decision(graph, colors, triangles, lists=None):
    return minimum(graph, colors, triangles, lists) is not None


def coloring(graph, colors, triangles, lists=None):
    if lists is None:
        lists = {v: {0, 1} for v in range(len(graph)) if v not in colors}
    triangles = set(map(frozenset, triangles))
    optimum = minimum(graph, colors, triangles, lists)
    if optimum is None:
        return None
    seed = colors.copy()
    for x in range(len(graph)):
        if x in seed:
            continue
        for c in sorted(lists[x]):
            seed[x] = c
            if minimum(graph, seed, triangles, lists) == optimum:
                break
        else:
            raise AssertionError("Failed self-reduction")
    return seed


def repaired(graph, allowed, *, witnesses=False):
    """Return minimum counts or minimizing colors for feasible requests."""
    core, high, removed = peel(graph, set(range(5)))
    eligible = [t for t in allowed if all(core[x] for x in t)]
    result = {}
    for req, boundary, edge in questions():
        g = [set(row) for row in core]
        if edge:
            x, y = edge
            assert y not in g[x]
            g[x].add(y)
            g[y].add(x)
        best = None
        for bits in product((0, 1), repeat=len(high)):
            seed = {**boundary, **dict(zip(high, bits))}
            score = minimum(g, seed, eligible)
            if score is not None and (best is None or score < best):
                best = score
                target = seed
                if not best:
                    break
        if best is None:
            continue
        if not witnesses:
            result[req] = best
            continue
        order = coloring(g, target, eligible)
        for v, neighbors in reversed(removed):
            order[v] = int(sum(order[y] == 0 for y in neighbors) >= 2)
        result[req] = order
    return result
