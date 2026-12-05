"""Build the bounded-degree octahedral expansion of the two-hit family."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, pairwise, product

from twohit_family import cells_form_cycle, protect_facets, pulling_orders, splice, stack_chain


def neighbors(facets):
    adj = defaultdict(set)
    for face in facets:
        for a, b in combinations(face, 2):
            adj[a].add(b)
            adj[b].add(a)
    return adj


def octahedron():
    cap = frozenset((0, 1, 2))
    shell = [frozenset(f) for f in product((0, 3), (1, 4), (2, 5))]
    options = {}
    for cycle in pulling_orders(shell, True):
        i, = (i for i, t in enumerate(cycle) if cap <= t)
        ports = frozenset(cap & cycle[j % len(cycle)] for j in (i - 1, i + 1))
        assert len(ports) == 2 and all(len(e) == 2 for e in ports)
        options.setdefault(ports, cycle)
    assert len(options) == 3 and all(len(row) == 4 for row in options.values())
    return [f for f in shell if f != cap], list(options.values())


def attach_everywhere(facets, cycle, first_label):
    """Replace one cycle cell at a time, updating only its two contacts and sides."""
    successors = dict(pairwise(cycle + cycle[:1]))
    predecessors = {t: s for s, t in successors.items()}
    owners = {t - {v}: t for t in cycle for v in t if t - {v} in facets}
    assert set(owners) == facets
    template, cycles = octahedron()
    final = set()
    for step, seam in enumerate(sorted(facets, key=sorted)):
        label = first_label + 3 * step
        labels = [*sorted(seam), label, label + 1, label + 2]

        def mapped(t):
            return frozenset(labels[i] for i in t)

        disk = set(map(mapped, template))
        assert len(disk) == 7 and all(any(v >= first_label for v in f) for f in disk)
        final.update(disk)
        host = owners.pop(seam)
        previous, following = predecessors.pop(host), successors.pop(host)
        for cap_cycle in cycles:
            patch = splice([previous, host, following], list(map(mapped, cap_cycle)), seam, False)
            if patch:
                break
        else:
            raise AssertionError("no compatible octahedral cap")
        assert patch[0] == previous and patch[-1] == following and len(patch[1:-1]) == 6
        for a, b in pairwise(patch):
            successors[a] = b
            predecessors[b] = a
        for v in host:
            side = host - {v}
            if owners.get(side) == host:
                owners[side], = (t for t in patch[1:-1] if side <= t)
    assert not owners and len(successors) == len(cycle) + 5 * len(facets)
    start = min(successors, key=sorted)
    order = [start]
    for _ in range(len(successors) - 1):
        order.append(successors[order[-1]])
    assert successors[order[-1]] == start and cells_form_cycle(order)
    incidences = Counter(t - {v} for t in order for v in t)
    assert set(incidences.values()) == {1, 2}
    assert {f for f, n in incidences.items() if n == 1} == final
    return final, order


def verify_regions(n, seed, old_faces, first_label, final, patches, graph):
    # Reconstruct regions from private-vertex connectivity, independently of
    # the order in which the original host facets were decorated.
    todo = {v for v in graph if v >= n}
    region = {}
    rims = set()
    while todo:
        start = todo.pop()
        stack = [start]
        block = set(stack)
        rim = set()
        while stack:
            v = stack.pop()
            for w in graph[v]:
                if w < n:
                    rim.add(w)
                elif w in todo:
                    todo.remove(w)
                    block.add(w)
                    stack.append(w)
        border = frozenset(rim)
        assert border in seed and border not in rims
        rims.add(border)
        region.update((v,border) for v in block)
    assert rims == seed
    ordered = sorted(old_faces, key=sorted)
    children = defaultdict(list)
    for tri in final:
        groups = {region[v] for v in tri if v >= n}
        assert len(groups) == 1
        (rim,) = groups
        assert all(v in rim for v in tri if v < n)
        children[ordered[(max(tri)-first_label)//3]].append(tri)
    seen = set()
    for patch in patches:
        expanded = [tri for parent in patch for tri in children[parent]]
        assert len(expanded) == 259 and all(min(tri) >= n for tri in expanded)
        (rim,) = {region[v] for tri in expanded for v in tri}
        assert rim not in seen
        seen.add(rim)
        counts = Counter(frozenset(e) for tri in expanded for e in combinations(tri,2))
        assert sum(v == 1 for v in counts.values()) == 3 and max(counts.values()) == 2
    assert seen == seed


def build(n):
    if n < 10:
        raise ValueError("the two-owner construction uses at least ten seed vertices")
    facets, base_cycle = stack_chain(n)
    seed = set(facets)
    seed_graph = neighbors(facets)
    facets, base_cycle, patches = protect_facets(n, facets, base_cycle)
    old = neighbors(facets)
    size = len(old)
    for v, around in seed_graph.items():
        earlier = sum(u < v for u in around)
        assert len(around) <= 6 and earlier <= 3
        # On a face a<b<c, the three stackings give its corners one, two,
        # and three new neighbors. Each earlier neighbor is counted in
        # exactly two incident faces.
        assert len(old[v]) == 2 * len(around) + 2 * earlier <= 18
    # The three seam vertices had degrees 5,4,3; gluing the template
    # raises them by 3,3,2. The other template degrees are at most eight.
    assert max(len(old[v]) for v in range(n, size)) <= 8
    assert size == 43*n - 84 and len(facets) == 2*size - 4
    assert len(patches) == 2*n - 4
    assert all(len(patch) == 37 and set(patch) <= facets for patch in patches)
    final, cycle = attach_everywhere(facets, base_cycle, size)
    graph = neighbors(final)
    verify_regions(n, seed, facets, size, final, patches, graph)
    assert all(len(graph[v]) == 3 * len(old[v]) for v in old)
    assert all(len(graph[v]) == 4 for v in graph if v >= size)
    # A boundary triangle would lie in a K4 exactly when its three
    # vertices had a common neighbor in the boundary graph.
    assert all(not set.intersection(*(graph[v] for v in f)) for f in final)
    assert len(graph) == 301*n - 600 and len(final) == 2*len(graph) - 4
    assert len(cycle) == 84*n - 171 + 5*len(facets)
    return len(graph), final, cycle, max(map(len, graph.values())), len(patches)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int, default=10)
    args = parser.parse_args()
    size, faces, cycle, degree, disks = build(args.n)
    print(f"Seed order {args.n}: {disks} core facet disks, {43*args.n-84} vertices before expansion.")
    print(f"{size} vertices, {len(faces)} triangular facets, maximum degree {degree}; "
          "no facet is contained in a K4.")
    print(f"Cycle of {len(cycle)} distinct tetrahedra; all face incidences and the closing contact verified.")
