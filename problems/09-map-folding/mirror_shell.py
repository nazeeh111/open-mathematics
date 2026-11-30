"""Verify finite mirrored comparison registers by exact layer-order enumeration."""
import argparse
from collections import Counter
from typing import NamedTuple

from closure import close, maekawa, problem
from strip_join import hinges


class Fixture(NamedTuple):
    width: int
    labels: str
    features: tuple[tuple[int, int], ...]
    witnesses: int
    adjacent_witnesses: int


FIXTURES = (
    Fixture(10, '10101111110000000110111010110111000100101011010',
            ((0, 4), (11, 14)), 8, 4),
    Fixture(16, '11111101010000001111111000000000101011000101001000111011110100110010100101100',
            ((3, 7), (20, 23), (0, 3)), 8, 8),
    Fixture(22, '110011000000101011111100000001111111011001010011110101001110101101110001'
                '00001010110001111001101011010011000',
            ((6, 10), (29, 32), (3, 6), (1, 46)), 92, 36),
)


def mirror(width, cell):
    row, col = divmod(cell, width)
    return row*width + width-1-col


def extend(inner, along, across):
    """Add a left shell and its mirror. Comparison signs use physical directions."""
    width, labels = inner.width, inner.labels
    added = len(along[0])
    total = width + 2*added
    arcs, _ = problem(width, labels)

    def shift(cell):
        row, col = divmod(cell, width)
        return row*total + col + added

    def directed(comparisons, a, b, forward):
        comparisons[min(a, b), max(a, b)] = (a < b) == forward

    signs = {}
    for a, b, _ in arcs:
        directed(signs, shift(a), shift(b), True)
    for a, b, _ in hinges(3, total):
        row, col = divmod(a, total)
        if col >= added:
            continue
        forward = (along if b-a == 1 else across)[row][col] == '+'
        directed(signs, a, b, forward)
        directed(signs, mirror(total, a), mirror(total, b), forward)
    return ''.join(str((not signs[a, b]) ^ (sum(divmod(a, total)) % 2))
                   for a, b, _ in hinges(3, total))


def exact_orders(n, labels, inner_order=()):
    """Enumerate rank tables, using directed closure only as safe pruning."""
    arcs, pairs = problem(n, labels)
    fixed = [(a, b, None) for a, b in zip(inner_order, inner_order[1:])]
    reach = close(n, arcs + fixed, pairs)
    if reach is None:
        return
    size = 3*n
    prerequisites = [sum(1 << a for a, row in enumerate(reach) if row >> b & 1)
                     for b in range(size)]
    incident = [[] for _ in range(size)]
    for a, b, page in arcs:
        incident[a].append((b, page))
        incident[b].append((a, page))
    stacks = [[], [], [], []]
    rank = [0]*size

    def search(left, level):
        if not left:
            yield tuple(rank)
            return
        candidates = left
        while candidates:
            pick = candidates & -candidates
            candidates ^= pick
            cell = pick.bit_length()-1
            if prerequisites[cell] & left:
                continue
            if any(not (left >> other & 1) and stacks[page][-1] != cell
                   for other, page in incident[cell]):
                continue
            for other, page in incident[cell]:
                if left >> other & 1:
                    stacks[page].append(other)
                else:
                    stacks[page].pop()
            rank[cell] = level
            yield from search(left ^ pick, level+1)
            for other, page in incident[cell]:
                if left >> other & 1:
                    stacks[page].pop()
                else:
                    stacks[page].append(cell)

    yield from search((1 << size)-1, 0)


def census(fixture, inner_width, inner_orders):
    n, labels, features, expected, expected_adjacent = fixture
    assert maekawa(n, labels)
    assert all(a % n < n//2 and b % n < n//2 for a, b in features)
    counts = Counter()
    adjacent = 0
    twins = [mirror(n, cell) for cell in range(3*n)]
    layers = []
    for order in inner_orders:
        # Every extension restricts to exactly one already certified inner order.
        extra = (n-inner_width)//2
        lifted = tuple((cell//inner_width)*n + cell%inner_width + extra for cell in order)
        for rank in exact_orders(n, labels, lifted):
            state = tuple(rank[a] < rank[b] for a, b in features)
            reflected = tuple(rank[twins[a]] < rank[twins[b]] for a, b in features)
            assert state == reflected
            counts[state] += 1
            adjacent += all(abs(rank[a]-rank[b]) == 1 for a, b in enumerate(twins))
            layers.append(tuple(sorted(range(3*n), key=rank.__getitem__)))
    assert len(counts) == 2**len(features)
    assert sum(counts.values()) == expected and adjacent == expected_adjacent
    print(f'n={n}: {len(counts)} diagonal states, {expected} witnesses, '
          f'{adjacent} with every twin pair adjacent', flush=True)
    return layers


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, choices=[f.width for f in FIXTURES], default=22)
    through = parser.parse_args().through
    assert extend(FIXTURES[0], ('-+-', '-+-', '-++'), ('-+-', '+-+')) == FIXTURES[1].labels
    assert extend(FIXTURES[1], ('---', '+++', '-+-'), ('---', '--+')) == FIXTURES[2].labels
    previous, orders = 1, [()]
    for fixture in FIXTURES:
        if fixture.width <= through:
            orders = census(fixture, previous, orders)
            previous = fixture.width
