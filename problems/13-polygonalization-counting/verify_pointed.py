"""Check equal pointed-face histograms and unequal polygonalization counts."""

from itertools import combinations, pairwise, permutations

from count import crosses, is_simple, orientation


EXAMPLES = (
    (((17, 9), (9, 28), (19, 0), (33, 1), (34, 16), (17, 21)), (1, 2, 3, 4), 12),
    (((16, 38), (17, 25), (8, 36), (31, 35), (15, 36), (15, 12)), (2, 5, 3, 0), 13),
)
HISTOGRAM = (1, 11, 46, 94, 95, 38)


def edges_of(cycle):
    return frozenset(tuple(sorted(edge)) for edge in pairwise(cycle + cycle[:1]))


def supported_graphs(points, hull):
    n = len(points)
    hull_edges = edges_of(hull)
    optional = tuple(edge for edge in combinations(range(n), 2) if edge not in hull_edges)
    index = {edge: 1 << number for number, edge in enumerate(optional)}
    forbidden = {
        index[edge] | index[other]
        for edge, other in combinations(optional, 2)
        if crosses(points, edge, other)
    }
    for center in set(range(n)) - set(hull):
        for triangle in combinations(set(range(n)) - {center}, 3):
            sign = orientation(*(points[label] for label in triangle))
            if all(
                orientation(points[a], points[b], points[center]) * sign > 0
                for a, b in pairwise(triangle + triangle[:1])
            ):
                forbidden.add(sum(index[tuple(sorted((center, end)))] for end in triangle))

    for mask in range(1 << len(optional)):
        if all(mask & conflict != conflict for conflict in forbidden):
            yield hull_edges | frozenset(edge for edge in optional if mask & index[edge])


def recover_cycles(graph, hull, n):
    hull_edges = edges_of(hull)
    non_hull = graph - hull_edges
    deficits = [2] * n
    for a, b in non_hull:
        deficits[a] -= 1
        deficits[b] -= 1
    if any(deficits[vertex] != 0 for vertex in set(range(n)) - set(hull)):
        return

    for incoming in (0, 1):
        previous = incoming
        chosen = set()
        for a, b in pairwise(hull + hull[:1]):
            outgoing = deficits[a] - previous
            if outgoing not in (0, 1):
                break
            if outgoing:
                chosen.add(tuple(sorted((a, b))))
            previous = outgoing
        else:
            if previous != incoming:
                continue
            candidate = non_hull | frozenset(chosen)
            reached = {0}
            for _ in range(n - 1):
                reached |= {
                    vertex for a, b in candidate if a in reached or b in reached
                    for vertex in (a, b)
                }
            if len(reached) == n:
                yield candidate


def verify():
    for points, hull, expected in EXAMPLES:
        n = len(points)
        assert all(orientation(*triple) for triple in combinations(points, 3))
        assert all(
            orientation(points[a], points[b], points[vertex]) > 0
            for a, b in pairwise(hull + hull[:1])
            for vertex in set(range(n)) - {a, b}
        )
        graphs = tuple(supported_graphs(points, hull))
        maximum_non_hull = 2 * n - 3 - len(hull)
        histogram = tuple(
            sum(len(graph) == len(hull) + j for graph in graphs)
            for j in range(maximum_non_hull + 1)
        )
        assert histogram == HISTOGRAM and sum(histogram) == len(graphs)

        cycles = {
            edges_of((0,) + tail)
            for tail in permutations(range(1, n))
            if tail[0] < tail[-1] and is_simple(points, (0,) + tail + (0,))
        }
        assert len(cycles) == expected
        assert len({cycle | edges_of(hull) for cycle in cycles}) == expected
        reconstructed = {cycle for graph in graphs for cycle in recover_cycles(graph, hull, n)}
        assert reconstructed == cycles
        print(f"Pointed face histogram {histogram}, polygonalizations {expected}")


if __name__ == "__main__":
    verify()
