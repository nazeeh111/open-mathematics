"""Further integer parameter sweeps for the layer construction."""

from itertools import product

from check import Block, O, Sphere
from three_arms import verify


def check_windows(u, v, g, h):
    block = Block(u, v, g, h)
    assert block.relaxed() == block.cost
    left, right, cuts = block.odd()
    sphere = Sphere(u)
    sphere.insert(block, cuts)
    sphere.alternate(right, 0, 1)
    first = (left - 1) % u
    sphere.finish(first)
    ends = (sphere.lookup[0][O(first)], sphere.lookup[-2][O(right)])
    n = sphere.verify([1, block.cost, block.cost, 1], ends)
    assert n == 2 * u + 4 * block.m + 3 * v


if __name__ == '__main__':
    count = 0
    for u, v in ((5, 5), (5, 12), (12, 5), (6, 7), (9, 18)):
        for g, h in product(range(1, 42), repeat=2):
            check_windows(u, v, g, h)
            count += 1
    assert count == 8405
    print(count, 'costs, annulus lists and complete prescribed passages checked.')
    for k in (1, 5, 8):
        sizes = tuple(2 + (i * i) % 11 for i in range(k))
        n, cells, loads = verify(sizes, 0)
        print(k, 'blocks per arm,', n, 'sites,', cells, 'cells,',
              len(loads), 'interfaces, maximum', max(loads), 'sum', sum(loads))
