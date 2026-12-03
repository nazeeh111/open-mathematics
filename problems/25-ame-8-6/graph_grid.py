"""Verify simultaneous graph-basis grids and the fixed-plane obstruction."""
from itertools import combinations, product

from candidate import BINARY, TERNARY, CUTS, PAIRS, cross_rank

B_PARAMS = ((0, 0), (0, 1), (1, 0), (1, 1), (0, 0), (1, 1), (0, 1), (1, 0))
T_PARAMS = ((0, 0), (0, 1), (1, 2), (1, 1), (1, 1), (2, 0), (0, 0), (2, 1))


def dot(a, b, prime):
    return sum(x * y for x, y in zip(a, b)) % prime


def word(parameters, argument, prime):
    return tuple(dot(row, argument, prime) for row in parameters)


def edge_map(weights):
    return dict(zip(PAIRS, weights))


def edge(graph, i, j):
    return graph[tuple(sorted((i, j)))] if i != j else 0


def grids():
    for cut in CUTS:
        if tuple(cross_rank(weights, cut, p)
                 for weights, p in ((BINARY, 2), (TERNARY, 3))) != (2, 2):
            continue
        for side, other in (cut, cut[::-1]):
            all_kernels = []
            for weights, prime in ((BINARY, 2), (TERNARY, 3)):
                graph = edge_map(weights)
                kernels = []
                for layer in (range(4), range(4, 8)):
                    pair = tuple(i for i in side if i in layer)
                    assert len(pair) == 2
                    normal, = (v for v in product(range(prime), repeat=2)
                               if any(v) and next(t for t in v if t) == 1
                               and all(dot(v, [edge(graph, i, j) for i in pair], prime) == 0
                                       for j in other))
                    kernels.append(tuple(dict(zip(pair, normal)).get(i, 0) for i in range(8)))
                all_kernels.append(kernels)
            yield side, *all_kernels


def grid_labels(shifted):
    for v in product(range(2), repeat=2):
        for w in product(range(3), repeat=2):
            binary = list(word(B_PARAMS, v, 2))
            if shifted and w == (0, 0):
                binary[0] ^= 1
            yield tuple(binary), word(T_PARAMS, w, 3)


def mask(bits):
    return sum(bit << i for i, bit in enumerate(bits))


def parity(x):
    return x.bit_count() % 2


def syndrome(label, normals):
    return tuple(parity(label & n) for n in normals)


def obstruct_fixed_planes(constraints):
    graph = edge_map(BINARY)
    low = {}
    for x in range(1, 256):
        z = mask([sum(edge(graph, i, j) * (x >> j & 1) for j in range(8)) % 2
                  for i in range(8)])
        if (x | z).bit_count() <= 4:
            low[x] = x | z
    constraints = [tuple(mask(n) for n in ns) for _, ns, _ in constraints]
    count = eligible = 0
    for a, b in combinations(range(1, 256), 2):
        if a ^ b < b:
            continue
        count += 1
        if any(len({syndrome(u, ns) for u in (0, a, b, a ^ b)}) != 4
               for ns in constraints):
            continue
        eligible += 1
        first, second = (support for x, support in low.items()
                         if not parity(x & a) and not parity(x & b))
        assert first.bit_count() == second.bit_count() == 4 and first ^ second == 255
    assert (len(low), count, eligible) == (26, 10_795, 32)
    print("32 of 10,795 binary planes pass all grids; each annihilates two complementary low stabilizers.")


def main():
    constraints = list(grids())
    assert len(constraints) == 6
    for shifted in (False, True):
        labels = list(grid_labels(shifted))
        assert len(set(labels)) == 36
        assert len({b for b, _ in labels}) == (8 if shifted else 4)
        for _, binary, ternary in constraints:
            images = {tuple(dot(b, n, 2) for n in binary) + tuple(dot(t, n, 3) for n in ternary)
                      for b, t in labels}
            assert len(images) == 36
    print("Both label sets fill all six 36-element syndrome grids.")
    obstruct_fixed_planes(constraints)


if __name__ == "__main__":
    main()
