"""Exhaust the binary refinements of each Tait coloring of one cubic graph."""
from itertools import product

from pilot import direct_accepts, named_constraints

edges = ((3, 8), (3, 4), (3, 7), (0, 9), (1, 4), (0, 6), (6, 7),
         (1, 7), (8, 9), (2, 6), (4, 5), (0, 5), (2, 5), (1, 9), (2, 8))
incident, windows = named_constraints(edges)


def normalized_tait(prefix=()):
    if len(prefix) == len(edges):
        yield prefix
        return
    index = len(prefix)
    for color in range(min(3, max(prefix, default=-1) + 2)):
        if all(prefix[i] != color for i, j in incident if j == index):
            yield from normalized_tait(prefix + (color,))


def refinements(tait):
    relevant = [((a, c), (b, d)) for (a, c), (b, d) in windows
                if tait[a] == tait[c] and tait[b] == tait[d]]
    free = [e for e in range(len(edges)) if e != tait.index(tait[e])]
    count = 0
    for choices in product((0, 1), repeat=len(free)):
        bits = [0] * len(edges)
        for e, bit in zip(free, choices):
            bits[e] = bit
        if all(bits[a] != bits[c] or bits[b] != bits[d]
               for (a, c), (b, d) in relevant):
            count += 1
    return count


if __name__ == '__main__':
    taits = list(normalized_tait())
    assert len(taits) == 2
    for t in taits:
        count = refinements(t)
        assert count == 0
        print(''.join(map(str, t)), 'valid normalized binary refinements:', count)

    five = (0, 1, 2, 0, 0, 1, 0, 3, 4, 4, 4, 3, 2, 2, 3)
    seven = (0, 3, 5, 1, 0, 5, 2, 4, 4, 3, 5, 4, 2, 6, 5)
    assert direct_accepts(edges, five) and direct_accepts(edges, seven)
    owner = (0, 0, 0, 1, 1, 2, 2)
    assert tuple(owner[c] for c in seven) in taits
    print('Verified unrestricted five-color witness and seven-color Tait refinement.')
