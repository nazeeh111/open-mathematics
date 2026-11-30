"""Verify two page-compression obstructions for static three-row maps."""

from itertools import combinations

from strip_join import hinges


TWO_PAGE_ORDER = "C0 A0 B0 C2 A2 B2 B1 A1 C1"

NATURAL_PAGE_ORDER = (
    "A2 A1 A0 B0 C0 C1 B1 B2 C2 C3 C4 C5 B5 B4 B3 A3 A4 A5 A6 "
    "B6 B7 A7 A8 B8 C8 C7 C6"
)


def cells(width, order):
    return tuple("ABC".index(name[0]) * width + int(name[1:]) for name in order.split())


def alternates(a, b):
    lo, hi = a
    left, right = b
    return lo < left < hi < right or left < lo < right < hi


def intervals(order, edges):
    ranks = {cell: index for index, cell in enumerate(order)}
    return [tuple(sorted((ranks[a], ranks[b]))) for a, b, _ in edges]


def verify_fold(order, width):
    assert sorted(order) == list(range(3 * width))
    edges = list(hinges(3, width))
    spans = intervals(order, edges)
    for (first, edge), (second, other) in combinations(enumerate(edges), 2):
        assert edge[2] != other[2] or not alternates(spans[first], spans[second])
    return edges


def bipartite(spans):
    neighbors = [[] for _ in spans]
    for (i, first), (j, second) in combinations(enumerate(spans), 2):
        if alternates(first, second):
            neighbors[i].append(j)
            neighbors[j].append(i)
    colors = {}
    for root in range(len(spans)):
        if root in colors:
            continue
        colors[root] = 0
        queue = [root]
        while queue:
            edge = queue.pop()
            target = 1 - colors[edge]
            for neighbor in neighbors[edge]:
                if neighbor in colors:
                    if colors[neighbor] != target:
                        return False
                else:
                    colors[neighbor] = target
                    queue.append(neighbor)
    return True


def verify_arbitrary_recoloring_obstruction():
    width = 3
    order = cells(width, TWO_PAGE_ORDER)
    edges = verify_fold(order, width)
    rank = {cell: index for index, cell in enumerate(order)}
    prerequisites = [set() for _ in order]
    for a, b, _ in edges:
        first, second = (a, b) if rank[a] < rank[b] else (b, a)
        prerequisites[second].add(first)

    center, north, east, south, west = cells(width, "B1 A1 B2 C1 B0")
    assert prerequisites[center] == {east, west}
    assert all(center in prerequisites[cell] for cell in (north, south))

    # Independent verification over all topological orders, ignoring the
    # original page assignments when testing two-colorability.
    checked = 0

    def visit(prefix, remaining):
        nonlocal checked
        if not remaining:
            checked += 1
            assert not bipartite(intervals(prefix, edges))
            return
        for cell in sorted(remaining):
            if prerequisites[cell].isdisjoint(remaining):
                visit(prefix + (cell,), remaining - {cell})

    visit((), set(order))
    assert checked
    print(f"3 x 3: valid fold; none of {checked} topological orders admit any two-page assignment")


def verify_natural_merges_obstruction():
    width = 9
    order = cells(width, NATURAL_PAGE_ORDER)
    edges = verify_fold(order, width)
    adjacency = {frozenset((a, b)) for a, b, _ in edges}
    assert all(frozenset((a, b)) in adjacency for a, b in zip(order, order[1:]))
    spans = intervals(order, edges)
    conflicts = {
        tuple(sorted((page, other_page)))
        for ((_, _, page), first), ((_, _, other_page), second)
        in combinations(zip(edges, spans), 2)
        if alternates(first, second)
    }
    assert conflicts == set(combinations(range(4), 2))
    print("3 x 9: valid fold and unique topological order; every natural page pair conflicts")


if __name__ == "__main__":
    verify_arbitrary_recoloring_obstruction()
    verify_natural_merges_obstruction()
