"""Verify a foldable 3 x 5 map with no Hamiltonian stamp trace."""

from itertools import combinations

from strip_join import hinges


WIDTH = 5
# In hinges(3, WIDTH) order, 0 is mountain and 1 is valley.
LABELS = "0110110110011011000000"
WITNESS = (14, 9, 4, 3, 8, 7, 12, 10, 11, 6, 5, 13, 0, 1, 2)


def topological_orders(dependencies, prefix, remaining):
    if not remaining:
        yield prefix
        return
    for cell in sorted(remaining):
        if dependencies[cell].isdisjoint(remaining):
            yield from topological_orders(dependencies, prefix + (cell,), remaining - {cell})


def hamiltonian_paths(neighbors, prefix, remaining):
    if not remaining:
        if prefix[0] < prefix[-1]:
            yield prefix
        return
    for cell in sorted(neighbors[prefix[-1]] & remaining):
        yield from hamiltonian_paths(neighbors, prefix + (cell,), remaining - {cell})


def noncrossing(order, edges):
    rank = {cell: index for index, cell in enumerate(order)}
    pages = [[] for _ in range(4)]
    for a, b, page in edges:
        pages[page].append(sorted((rank[a], rank[b])))
    return all(
        not (a < c < b < d or c < a < d < b)
        for intervals in pages
        for (a, b), (c, d) in combinations(intervals, 2)
    )


def main():
    cells = set(range(3 * WIDTH))
    edges = list(hinges(3, WIDTH))
    dependencies = [set() for _ in cells]
    neighbors = [set() for _ in cells]
    for (a, b, _), label in zip(edges, LABELS, strict=True):
        neighbors[a].add(b)
        neighbors[b].add(a)
        parity = sum(divmod(a, WIDTH)) % 2
        first, second = (b, a) if int(label) ^ parity else (a, b)
        dependencies[second].add(first)

    candidates = list(topological_orders(dependencies, (), cells))
    folds = [order for order in candidates if noncrossing(order, edges)]
    assert len(candidates) == 57
    assert folds == [WITNESS]

    routes = [
        path for first in sorted(cells)
        for path in hamiltonian_paths(neighbors, (first,), cells - {first})
    ]
    assert len(routes) == 132
    for path in routes:
        stamp_edges = [(a, b, index % 2) for index, (a, b) in enumerate(zip(path, path[1:]))]
        assert not noncrossing(WITNESS, stamp_edges)

    print(f"3 x {WIDTH}, MV labels {LABELS}")
    print(f"{len(candidates)} topological orders; {len(folds)} valid full fold")
    print(f"{len(routes)} Hamiltonian paths up to reversal; 0 compatible stamp traces")


if __name__ == "__main__":
    main()
