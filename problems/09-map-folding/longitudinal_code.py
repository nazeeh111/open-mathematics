"""Exact static map folding from the two longitudinal page words.

This Python implementation stores explicit rank arrays and events. The packed
code and repeated-scan algorithms give the theoretical working-bit bounds.
"""
import argparse
from collections import Counter
from itertools import permutations, product
from typing import NamedTuple

from closure import maekawa
from orientation_profiles import universal_order
from run_kernel import reduce_run
from strip_join import hinges, orders
from succinct import input_valid, lower_is_first


class Code(NamedTuple):
    endpoints: tuple[int, ...]
    word: tuple[tuple[int, int], ...]


LETTERS = ((1, 1), (1, -1), (-1, 1), (-1, -1))


def encode(n, order):
    """Encode a layer order; decode and verify to check it is valid."""
    order = tuple(order)
    if n < 1 or sorted(order) != list(range(3*n)):
        raise ValueError('expected a full layer order')
    rank = [0] * (3*n)
    for position, cell in enumerate(order):
        rank[cell] = position
    word = [[0, 0] for _ in order]
    endpoints = []
    for row in range(3):
        base = row*n
        endpoints.extend((rank[base], rank[base + n - 1]))
        for col in range(n - 1):
            a, b = rank[base + col], rank[base + col + 1]
            lo, hi = sorted((a, b))
            word[lo][col % 2] = 1
            word[hi][col % 2] = -1
    return Code(tuple(endpoints), tuple(map(tuple, word)))


def decode(n, code):
    """Reconstruct the three named paths, or return None on malformed codes."""
    size = 3*n
    ends, word = code
    if n < 1 or len(ends) != 6 or len(word) != size:
        return None
    if any(not 0 <= position < size for position in ends):
        return None
    if n == 1:
        left = ends[::2]
        if left != ends[1::2] or len(set(left)) != 3 or any(x != (0, 0) for x in word):
            return None
        return tuple(sorted(range(3), key=left.__getitem__))
    if len(set(ends)) != 6:
        return None
    missing = dict(zip(ends, (1, (n-1) % 2)*3))
    mates = [[None] * size for _ in range(2)]
    stacks = [[], []]
    for rank, pair in enumerate(word):
        if len(pair) != 2:
            return None
        for page, event in enumerate(pair):
            if page == missing.get(rank):
                if event != 0:
                    return None
            elif event == 1:
                stacks[page].append(rank)
            elif event == -1 and stacks[page]:
                lo = stacks[page].pop()
                mates[page][lo], mates[page][rank] = rank, lo
            else:
                return None
    if any(stacks):
        return None

    order = [None] * size
    for row in range(3):
        rank = ends[2*row]
        for col in range(n):
            if rank is None or order[rank] is not None:
                return None
            order[rank] = row*n + col
            if col + 1 < n:
                rank = mates[col % 2][rank]
        if rank != ends[2*row + 1]:
            return None
    return tuple(order)


def partial_acyclic(word, first, stop):
    """Ignore outside mates; test the internal two-page union for any cycle."""
    parent = list(range(stop - first))
    stacks = [[], []]

    def root(rank):
        while parent[rank] != rank:
            parent[rank] = parent[parent[rank]]
            rank = parent[rank]
        return rank

    for i in range(first, stop):
        rank = i - first
        for page, event in enumerate(word[i]):
            stack = stacks[page]
            if event == 1:
                stack.append(rank)
            elif event == -1 and stack:
                a, b = root(rank), root(stack.pop())
                if a == b:
                    return False
                parent[a] = b
    return True


def codes(n, bits):
    """Enumerate named endpoints and acyclic words between them."""
    if not input_valid(n, bits):
        raise ValueError('expected 5n-3 binary labels and n >= 1')
    size = 3*n
    if n == 1:
        for ranks in permutations(range(3)):
            ends = tuple(rank for rank in ranks for _ in range(2))
            yield Code(ends, ((0, 0),)*3)
        return
    if not maekawa(n, bits):
        return

    events = []
    inventory = Counter()
    last = n - 2
    for row in range(3):
        left = 1 if lower_is_first(n, bits, row, 0, False) else -1
        right = -1 if lower_is_first(n, bits, row, last, False) else 1
        events.extend(((left, 0), (right, 0) if last % 2 == 0 else (0, right)))
        for col in range(1, n-1):
            west = -1 if lower_is_first(n, bits, row, col-1, False) else 1
            east = 1 if lower_is_first(n, bits, row, col, False) else -1
            inventory[(east, west) if col % 2 == 0 else (west, east)] += 1
    for ends in permutations(range(size), 6):
        if n == 2 and any(
            (ends[2*row] < ends[2*row + 1]) != (events[2*row][0] == 1)
            for row in range(3)
        ):
            continue
        fixed = dict(zip(ends, events))
        word = [(0, 0)] * size
        for rank, event in fixed.items():
            word[rank] = event
        ordinary = [rank for rank in range(size) if rank not in fixed]
        start = []
        first = 0
        for rank in range(size):
            if rank in fixed:
                first = rank + 1
            else:
                start.append(first)
        if not ordinary:
            yield Code(ends, tuple(word))
            continue

        # Iterative depth-first enumeration with one tentative word.
        next_letter = [0] * len(ordinary)
        pos = 0
        while pos >= 0:
            rank = ordinary[pos]
            digit = next_letter[pos]
            if digit == len(LETTERS):
                next_letter[pos] = 0
                pos -= 1
                continue
            next_letter[pos] += 1
            letter = LETTERS[digit]
            if sum(word[i] == letter for i in ordinary[:pos]) >= inventory[letter]:
                continue
            word[rank] = letter
            if not partial_acyclic(word, start[pos], rank+1):
                continue
            if pos == len(ordinary)-1:
                yield Code(ends, tuple(word))
            else:
                pos += 1


def directed_hinges(n, bits):
    for (a, b, page), label in zip(hinges(3, n), bits):
        row, col = divmod(a, n)
        if int(label) != (row + col) % 2:
            a, b = b, a
        yield a, b, page


def valid_order(order, arcs):
    rank = [0] * len(order)
    for i, cell in enumerate(order):
        rank[cell] = i
    intervals = [[], [], [], []]
    for a, b, page in arcs:
        lo, hi = rank[a], rank[b]
        if lo >= hi:
            return False
        if any(lo < x < hi < y or x < lo < y < hi for x, y in intervals[page]):
            return False
        intervals[page].append((lo, hi))
    return True


def verify(n, bits, code):
    if not input_valid(n, bits):
        return False
    order = decode(n, code)
    return order is not None and valid_order(order, directed_hinges(n, bits))


def solve(n, bits):
    """Return a valid full layer order or None if the assignment is infeasible."""
    reduction = reduce_run(n, bits)
    if not maekawa(n, bits):
        return None
    by_profile = universal_order(n, bits)
    if by_profile is not None:
        return by_profile
    whole = reduction.whole_order()
    if whole is not None:
        return whole
    n, bits = reduction.width, reduction.labels
    arcs = tuple(directed_hinges(n, bits))
    if reduction.use_forced_order():
        for order in reduction.orders_extending_run():
            if valid_order(order, arcs):
                return reduction.lift(order)
        return None
    for code in codes(n, bits):
        order = decode(n, code)
        if order is not None and valid_order(order, arcs):
            return reduction.lift(order)
    return None


def order_labels(n, order):
    """Derive the label string for a layer order for independent enumeration."""
    rank = {cell: i for i, cell in enumerate(order)}
    return ''.join(str((rank[a] > rank[b]) ^ (sum(divmod(a, n)) % 2))
                   for a, b, _ in hinges(3, n))


def census():
    a, b, c, d = LETTERS
    assert not partial_acyclic((a, d), 0, 2)
    assert not partial_acyclic((a, b, c, d), 0, 4)
    assert not partial_acyclic((a, c, b, d), 0, 4)
    for n in range(1, 4):
        all_orders = set(orders(3, n))
        feasible = {order_labels(n, order) for order in all_orders}
        for order in all_orders:
            code = encode(n, order)
            assert decode(n, code) == order and verify(n, order_labels(n, order), code)
        if n <= 2:
            for labels in map(''.join, product('01', repeat=5*n-3)):
                result = solve(n, labels)
                assert (result is not None) == (labels in feasible), (n, labels)
                if result is not None:
                    assert result in all_orders and order_labels(n, result) == labels
        mode = 'all assignments and codecs' if n <= 2 else 'all witness codecs'
        print(f'n={n}: {mode} checked, {len(all_orders)} valid orders', flush=True)
    order = solve(3, '110001110111')
    assert order in all_orders and order_labels(3, order) == '110001110111'
    assert '011000000110' not in feasible and solve(3, '011000000110') is None
    print('n=3: end-to-end yes and no fixtures checked', flush=True)
    order = (13, 1, 7, 8, 2, 14, 15, 3, 9, 10, 4, 5, 11, 17, 16, 6, 0, 12)
    labels = '111101110110101110111011011'
    code = encode(6, order)
    assert decode(6, code) == order and verify(6, labels, code)
    assert not verify(6, labels, encode(6, reversed(order)))
    for n in (14, 33):
        outer = range(n)
        order = (*outer, *(n+i for i in reversed(outer)), *(2*n+i for i in outer))
        code = encode(n, order)
        assert decode(n, code) == order and verify(n, order_labels(n, order), code)
    print('n=6,14,33: longer witness codecs checked', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='?')
    parser.add_argument('bits', nargs='?')
    parser.add_argument('order', nargs='*', type=int)
    parser.add_argument('--census', action='store_true')
    args = parser.parse_args()
    if args.census and args.n is None:
        census()
    elif not args.census and args.n is not None and args.bits is not None:
        try:
            if args.order:
                code = encode(args.n, args.order)
                accepted = verify(args.n, args.bits, code) and decode(args.n, code) == tuple(args.order)
                print('valid' if accepted else 'invalid')
            else:
                order = solve(args.n, args.bits)
                print('infeasible' if order is None else ' '.join(map(str, order)))
        except ValueError as exc:
            parser.error(str(exc))
    else:
        parser.error('use --census or give N BITS [LAYER ...]')
