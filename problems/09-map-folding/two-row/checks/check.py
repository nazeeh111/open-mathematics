"""Independent checks for the cubic recognizer, using real crease bits.

The physical enumerator does not construct a compass word, choose any
directions, or use interval weights. Every page is one ordinary stack.
"""
from itertools import product
from pathlib import Path
import argparse
import sys

import cubic


def enumerate_stacks(n):
    """Enumerate all legal static ranks and their resulting raw assignments.

    Output is normalized to one global orientation by requiring the top
    square of the first column to be lower. Every reflected order, and
    precisely its complemented assignment, is recovered by reflection.
    """
    cells = 2*n
    neighbors = [[] for _ in range(cells)]
    edges = []

    def link(a, b, page, even):
        neighbors[a].append((b, page))
        neighbors[b].append((a, page))
        edges.append((a, b, even))

    for a in range(cells):
        row, col = divmod(a, n)
        even = (row + col) % 2 == 0
        if col+1 < n:
            link(a, a+1, col % 2, even)
        if row == 0:
            link(a, a+n, 2, even)
    pages = [[], [], []]
    rank = [-1]*cells
    witnesses = {}
    count = 0

    def visit(k):
        nonlocal count
        if k == cells:
            count += 1
            bits = ''.join('0' if (rank[a] < rank[b]) == even else '1'
                           for a, b, even in edges)
            if bits not in witnesses:
                witnesses[bits] = tuple(rank)
            return
        for a in range(cells):
            if rank[a] != -1 or (a == n and rank[0] == -1):
                continue
            for b, page in neighbors[a]:
                if rank[b] >= 0 and pages[page][-1] != a:
                    break
            else:
                rank[a] = k
                for b, page in neighbors[a]:
                    if rank[b] < 0:
                        pages[page].append(b)
                    else:
                        pages[page].pop()
                visit(k+1)
                for b, page in neighbors[a]:
                    if rank[b] < 0:
                        pages[page].pop()
                    else:
                        pages[page].append(a)
                rank[a] = -1

    visit(0)
    return count, witnesses


def labels(word, first='0'):
    """Independent inverse conversion. The incoming seam fixes the majority."""
    west = first
    top, bottom = [], []
    flip = {'0': '1', '1': '0'}
    for c in word:
        major = flip[west] if c == 'W' else west
        bits = [flip[major] if x == c else major for x in 'NESW']
        top += [bits[0], west]
        bottom.append(bits[2])
        west = bits[1]
    return ''.join(top + [west] + bottom)


def known():
    assert cubic.station_pair('ENEN') == (0, 5)  # NCNR needs the longer first piece
    assert cubic.accepts('0') and cubic.accepts('1')
    assert not any(map(cubic.accepts, ('', '00', '11', '010', '1111', '0000', 'N')))
    for raw, name, verdict in [
            ('1110101111010', 'ENWS', True), ('0000010001001', 'SEWS', False),
            ('0000010111101010111101110010', 'SENNENNWS', True),
            (labels('NENWS'), 'NENWS', True), (labels('NEWS'), 'NEWS', False),
            (labels('NWNENWN'), 'NWNENWN', True)]:
        assert cubic.compass(raw) == name and cubic.accepts(raw) == verdict
        print(raw, name, cubic.station_pair(name))


def run(width, reference):
    if reference:
        sys.path.insert(0, str(reference))
        from flat import fold
        from sweep import ray
    for n in range(1, width+1):
        count, ws = enumerate_stacks(n)
        # Each compass word has one label assignment for each first bit.
        positive = 0
        for chars in product("NESW", repeat=n-1):
            word = ''.join(chars)
            x, y = labels(word), labels(word, '1')
            assert cubic.compass(x) == cubic.compass(y) == word
            result = cubic.station_pair(word) is not None
            assert (x in ws) == result, (word, x, ws.get(x))
            if reference and n <= 7:
                assert result == fold(word) == ray(word), word
            positive += result
        # Injectivity of the encoding and this check also exclude positives
        # among assignments rejected on parity, independently of the solver.
        assert positive == len(ws)
        if n <= 5:
            for z in product("01", repeat=3*n-2):
                x = ''.join(z)
                reflected = x.translate(str.maketrans('01', '10'))
                assert cubic.accepts(x) == (x in ws or reflected in ws), x
        print(f'n={n} orders={2*count} words={4**(n-1)} yes={positive} '
              f'no={4**(n-1)-positive}', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Do not disable assertions')
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--width', type=int, default=7)
    cli.add_argument('--reference', type=Path,
                     help='optional path to the earlier boundary directory')
    args = cli.parse_args()
    known()
    run(args.width, args.reference)
