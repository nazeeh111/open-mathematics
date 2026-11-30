"""Compile a bank of independently assignable clause and fanout frames."""
import argparse
from functools import cache
from itertools import product
from typing import NamedTuple

from closure import maekawa, problem
from mirror_shell import exact_orders
from strip_join import hinges


FRAME_WIDTH = 13


class Frame(NamedTuple):
    labels: str
    core: str
    columns: tuple[int, int, int]
    forbidden: str | None
    ports_reversed: bool

    @property
    def width(self):
        return (len(self.labels)+3)//5

    @property
    def core_width(self):
        return (len(self.core)+3)//5


FRAMES = {
    1: Frame('01011011001100110001101111101101100110011010110011001101001011',
             '0011001100011001110100', (4, 5, 6), '100', True),
    2: Frame('00101010010100110011110001000001011010010000111100011100100110',
             '0101001101101001000010', (4, 5, 8), '111', False),
    3: Frame('1110001100000011110111101011110100001011110111000110',
             '000001010000', (4, 5, 6), None, True),
}


class Bank(NamedTuple):
    width: int
    labels: str
    readouts: tuple[tuple[tuple[int, int], ...], ...]
    order: tuple[int, ...] | None


def read(rank, comparisons):
    return ''.join(str(int(rank[a] < rank[b])) for a, b in comparisons)


WITNESS_WORDS = {
    3: {
        '010': ('11 22 23 12 21 32 10 1 2 3 25 26 4 9 31 20 15 '
                '14 13 28 6 7 29 18 17 16 19 30 8 5 27 24 0'),
        '101': ('11 22 6 7 23 12 21 32 10 1 2 3 4 9 25 26 31 '
                '20 15 14 13 28 29 18 17 16 19 30 27 24 8 5 0'),
    },
    1: {
        '000': ('13 26 0 3 2 1 29 28 27 14 15 30 31 32 4 5 6 7 8 '
                '11 10 9 37 36 35 22 23 24 21 34 33 20 19 18 17 16 25 38 12'),
        '001': ('13 26 0 11 37 36 29 30 31 28 10 3 4 5 2 1 6 7 8 '
                '9 27 32 35 22 21 34 33 20 19 14 15 18 17 16 23 24 25 38 12'),
        '010': ('13 26 0 3 2 1 29 28 27 14 15 30 4 5 31 32 6 7 8 '
                '11 10 9 37 36 35 22 23 24 21 34 33 20 19 18 17 16 25 38 12'),
        '011': ('13 26 0 3 2 1 29 28 27 14 15 30 4 5 6 7 8 11 10 '
                '9 37 36 35 22 23 24 21 34 31 32 33 20 19 18 17 16 25 38 12'),
        '101': ('13 26 0 3 4 11 29 30 37 36 31 28 10 5 2 1 6 7 8 '
                '9 27 32 35 22 21 34 33 20 19 14 15 18 23 24 17 16 25 38 12'),
        '110': ('13 26 0 3 2 1 4 5 29 28 27 30 31 32 6 7 8 11 10 '
                '9 37 36 35 22 23 24 21 34 33 20 19 18 17 14 15 16 25 38 12'),
        '111': ('13 26 0 3 2 1 4 5 6 7 8 11 10 9 37 36 35 22 23 '
                '24 21 34 29 28 27 30 31 32 33 20 19 18 17 14 15 16 25 38 12'),
    },
    2: {
        '000': ('0 26 13 14 27 1 6 34 35 7 8 9 12 38 25 22 21 20 17 '
                '16 23 24 37 11 10 36 29 30 33 32 31 3 4 5 2 28 15 18 19'),
        '001': ('0 26 13 14 27 1 6 7 8 9 12 34 35 38 25 22 21 20 17 '
                '16 23 24 37 36 29 30 33 11 10 32 31 3 4 5 2 28 15 18 19'),
        '010': ('0 26 13 14 27 1 6 34 35 7 8 9 12 38 25 22 21 20 17 '
                '16 23 24 37 11 10 36 29 30 33 3 4 5 2 32 31 28 15 18 19'),
        '011': ('0 26 13 14 27 1 6 7 8 9 12 34 35 38 25 22 21 20 17 '
                '16 23 24 37 36 29 30 33 11 10 3 4 5 2 32 31 28 15 18 19'),
        '100': ('0 26 13 14 27 1 6 34 35 7 8 9 12 38 25 22 21 20 17 '
                '16 23 24 37 11 10 36 29 3 4 30 33 32 31 5 2 28 15 18 19'),
        '101': ('0 26 13 14 27 1 6 7 8 9 12 34 35 38 25 22 21 20 17 '
                '16 29 3 4 30 23 24 37 36 33 11 10 32 31 5 2 28 15 18 19'),
        '110': ('0 26 13 14 27 34 35 1 6 7 8 9 12 38 25 22 21 20 17 '
                '16 23 24 37 11 10 3 4 5 2 36 29 30 33 32 31 28 15 18 19'),
    },
}


@cache
def exposed_witnesses(kind):
    return {state: tuple(map(int, word.split()))
            for state, word in WITNESS_WORDS[kind].items()}


def verify_frame(kind):
    frame = FRAMES[kind]
    n = frame.width
    m = frame.core_width
    core_arcs, _ = problem(m, frame.core)
    frame_arcs, _ = problem(n, frame.labels)

    def lift(cell):
        row, col = divmod(cell, m)
        return row*n + col + 4

    inner = {(a, b) for a, b, _ in frame_arcs
             if all(4 <= cell % n < 4+m for cell in (a, b))}
    assert inner == {(lift(a), lift(b)) for a, b, _ in core_arcs}

    if frame.forbidden is None:
        expected = {'010', '101'}
    else:
        expected = {''.join(v) for v in product('01', repeat=3)} - {frame.forbidden}
    core_readouts = [(col-4, 2*m+col-4) for col in frame.columns]
    assert {read(rank, core_readouts) for rank in exact_orders(m, frame.core)} == expected

    rows = (1, 2, 0) if frame.ports_reversed else (0, 2, 1)
    readouts = tuple((col, 2*n+col) for col in frame.columns)
    witnesses = exposed_witnesses(kind)
    assert witnesses.keys() == expected
    for state, order in witnesses.items():
        assert verify(Bank(n, frame.labels, (readouts,), order), (state,))
        rank = {cell: i for i, cell in enumerate(order)}
        for col, page in ((0, 1), (n-1, 0)):
            boundary = [rank[row*n+col] for row in rows]
            assert boundary == sorted(boundary)
            assert not any(rank[a] < end < rank[b]
                           for a, b, side in frame_arcs if side == page for end in boundary)


def build_bank(kinds, states=None):
    """Return fixed labels, ordered comparison pairs, and optional layer order.

    Each comparison pair is oriented so that the first cell being below the
    second reads as a one in the corresponding untransformed clause.
    """
    kinds = tuple(kinds)
    if not kinds or any(kind not in FRAMES for kind in kinds):
        raise ValueError('expected a nonempty sequence of frame types 1, 2 or 3')
    if states is not None:
        states = tuple(states)
        if len(states) != len(kinds) or any(
            state not in WITNESS_WORDS[kind]
            for kind, state in zip(kinds, states)
        ):
            raise ValueError('supply one allowed three-bit assignment per module')
    width = sum(FRAMES[kind].width for kind in kinds)
    labels = {}
    comparisons = []
    order = []

    def add(a, b):
        low, high = sorted((a, b))
        labels[low, high] = str(int(a > b) ^ (sum(divmod(low, width)) % 2))

    offset = 0
    for block, kind in enumerate(kinds):
        frame = FRAMES[kind]
        n = frame.width
        flip = bool((block % 2) ^ frame.ports_reversed)

        def place(cell):
            row, col = divmod(cell, n)
            return row*width + offset + (n-1-col if flip else col)

        def comparison(a, b):
            return (place(b), place(a)) if flip else (place(a), place(b))

        for a, b, _ in problem(n, frame.labels)[0]:
            add(*comparison(a, b))
        comparisons.append(tuple(comparison(col, 2*n+col) for col in frame.columns))
        if states is not None:
            local = exposed_witnesses(kind)[states[block]]
            order.extend(map(place, reversed(local) if flip else local))
        if block + 1 < len(kinds):
            for row in range(3):
                last = row*width + offset + n - 1
                add(last, last+1)
        offset += n
    bits = ''.join(labels[a, b] for a, b, _ in hinges(3, width))
    return Bank(width, bits, tuple(comparisons), None if states is None else tuple(order))


def verify(bank, states):
    if bank.order is None or sorted(bank.order) != list(range(3*bank.width)):
        return False
    rank = {cell: i for i, cell in enumerate(bank.order)}
    if tuple(read(rank, pairs) for pairs in bank.readouts) != tuple(states):
        return False
    edges, pairs = problem(bank.width, bank.labels)
    if any(rank[a] >= rank[b] for a, b, _ in edges):
        return False
    return all(not (rank[a] < rank[c] < rank[b] < rank[d] or
                    rank[c] < rank[a] < rank[d] < rank[b]) for a, b, c, d in pairs)


def check():
    for kind in FRAMES:
        verify_frame(kind)
        print(f'frame type {kind}: {len(exposed_witnesses(kind))} exposed assignments')
    for kinds in ((1, 2), (2, 1, 2), (2, 3, 3), (2, 3, 1), (3, 2, 1)):
        reference = build_bank(kinds)
        assert maekawa(reference.width, reference.labels)
        for states in product(*(exposed_witnesses(kind) for kind in kinds)):
            bank = build_bank(kinds, states)
            assert bank.labels == reference.labels and verify(bank, states)
        count = 1
        for kind in kinds:
            count *= len(exposed_witnesses(kind))
        print(f'frame types {kinds}: all {count} assignments verified')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('modules', metavar='TYPE:BITS', nargs='*')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check and not args.modules:
        check()
    elif args.modules and not args.check:
        try:
            kinds, states = zip(*(module.split(':') for module in args.modules))
            bank = build_bank(map(int, kinds), states)
        except ValueError as exc:
            parser.error(str(exc))
        print(bank.width, bank.labels)
        print('readout pairs:', bank.readouts)
        print('layer order:', *bank.order)
    else:
        parser.error('use --check or give modules as TYPE:BITS')
