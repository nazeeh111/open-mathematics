"""Verify the two-vacancy examples, decisions and grid certificates.

Python 3.10+ standard library. Run from the article directory. All cell
indices are zero based. The input data for both multiple covers and the
three figure panels are read directly from two-vacancies.tex.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd
from pathlib import Path
import re

from two_deficit import Grid, check, horizontal_pair, two_deficit


def check_records():
    """Reject malformed inputs before using grid geometry."""
    class WrongExtent(Grid):
        @property
        def right(self):
            return 0

    class GridList(list):
        pass

    args = (3, 1, 1, 1, 1)
    good = Grid(0, 0, 1, 1, 1, 1)
    assert check(*args, [good]) and check(*args, (good,))
    # The actual width is 45, so no such grid fits this width-14 board.
    assert not check(14, 13, 3, 4, 15, [WrongExtent(0, 0, 3, 4, 15, 1)])
    for bad in (None, 42, {good}, {0: good}, GridList([good]), [tuple(good)],
                [tuple.__new__(Grid, ())], [tuple.__new__(Grid, (*good, 1))]):
        assert not check(*args, bad)
    for i in range(5):
        for value in (False, True, 0, -1, 1.0, "1", None):
            assert not check(*args[:i], value, *args[i+1:], [good])
    for name in Grid._fields:
        for value in (False, True, -1, 1.0, "1", None):
            assert not check(*args, [good._replace(**{name: value})])
    assert not check(1, 1, 1, 1, 0, [])
    line = [Grid(i, 0, 1, 1, 1, 1) for i in range(12)]
    assert check(13, 1, 1, 1, 11, line[:11])
    assert not check(14, 1, 1, 1, 12, line)
    assert not check(1, 1, -1, 1, 1, [Grid(0, 0, -1, 1, 1, 1)])


def direct(W, H, a, b, holes=()):
    """Exact search, independently fixing the first uncovered cell."""
    if W > H:
        return direct(H, W, a, b, [(j, i) for i, j in holes])
    mask = (1 << (W*H)) - 1
    for x, y in holes:
        mask ^= 1 << (y*W+x)
    rects = [
        (sum(((1 << w)-1) << (j*W) for j in range(h)), w, h)
        for w, h in sorted({(a, b), (b, a)}, reverse=True)
        if w <= W and h <= H
    ]

    @lru_cache(None)
    def rec(empty, spare):
        if empty == 0:
            return True
        bit = empty & -empty
        offset = bit.bit_length()-1
        y, x = divmod(offset, W)
        for shape, w, h in rects:
            if x+w > W or y+h > H:
                continue
            cells = shape << offset
            if empty & cells == cells and rec(empty ^ cells, spare):
                return True
        return spare > 0 and rec(empty ^ bit, spare-1)

    result = rec(mask, 2-len(holes))
    size = rec.cache_info().currsize
    rec.cache_clear()
    return result, size


def grid_test(W, H, a, b, gs, holes=()):
    """Check all boxes, counts and prescribed locations."""
    assert check(W, H, a, b, (W*H-2)//(a*b), gs), (W, H, a, b, gs)
    for x, y in holes:
        assert all(g.x > x or g.right <= x or g.y > y or g.top <= y for g in gs)


def direct_tests():
    counts = Counter()
    for a in range(1, 9):
        for b in range(a, 11):
            if gcd(a, b) != 1:
                continue
            for W in range(1, 17):
                for H in range(W, 17):
                    n, r = divmod(W*H-2, a*b)
                    if r or n <= 0:
                        continue
                    possible, size = direct(W, H, a, b)
                    gs = two_deficit(W, H, a, b, n)
                    assert possible == (gs is not None), (W, H, a, b)
                    if possible:
                        grid_test(W, H, a, b, gs)
                    counts['positive' if possible else 'negative'] += 1
                    counts['states'] += size
    print('Free search', dict(counts), flush=True)
    counts.clear()
    for a in range(1, 6):
        for b in range(a, 8):
            if gcd(a, b) != 1:
                continue
            for W in range(2, 13):
                for H in range(1, 13):
                    n, r = divmod(W*H-2, a*b)
                    if r or n <= 0:
                        continue
                    for x, y in product(range(W-1), range(H)):
                        holes = [(x, y), (x+1, y)]
                        possible, size = direct(W, H, a, b, holes)
                        gs = horizontal_pair(W, H, a, b, x, y)
                        assert possible == (gs is not None), (W, H, a, b, holes)
                        if possible:
                            grid_test(W, H, a, b, gs, holes)
                            assert len(gs) <= 8
                        counts['positive' if possible else 'negative'] += 1
                        counts['states'] += size
    print('Adjacent search', dict(counts), flush=True)


def certify_covers():
    text = Path(__file__).with_name('two-vacancies.tex').read_text()
    part = text.split('% Counts.\n')[1].split('% End counts.')[0]
    rows = part.strip().splitlines()
    assert len(rows) == 8
    data = {2: Counter(), 3: Counter()}
    for y, line in enumerate(rows):
        assert int(line.split('&')[0]) == y
        cells = re.findall(r'\\texttt\{([.123-]+)\}', line)
        assert len(cells) == 4
        for i, field in enumerate(cells):
            w, h = (2, 3) if i % 2 == 0 else (3, 2)
            if y == 7 and h == 3:
                assert field == '-'
                continue
            assert len(field) == 18-w
            for x, c in enumerate(field):
                if c != '.':
                    for yy in {y, 16-h-y}:
                        data[2 + i//2][x, yy, w, h] += int(c)
    target = set(product(range(17), range(16))) - {(2, 4), (2, 11)}

    def loads(placements):
        out = Counter()
        for (x, y, w, h), multiplicity in placements.items():
            assert (w, h) in ((2, 3), (3, 2))
            for cell in product(range(x, x+w), range(y, y+h)):
                out[cell] += multiplicity
        return out

    for d, table in data.items():
        assert loads(table) == {cell: d for cell in target}
        assert sum(table.values()) == d * 45
    assert data[2][3, 2, 2, 3] == data[2][3, 4, 3, 2] == 1
    panels = re.findall(r'\\panel\{[0-9.]+\}\{([0-9,/]+)\}', text)
    assert len(panels) == 3
    combined = Counter()
    for panel in panels:
        placements = Counter(tuple(map(int, term.split('/'))) for term in panel.split(','))
        load = loads(placements)
        assert len(placements) == 30 and set(load) <= target
        assert len(load) == 180 and set(load.values()) == {1}
        combined.update(placements)
    assert combined == data[2]
    impossible, count = direct(17, 16, 2, 3, [(2, 4), (2, 11)])
    assert not impossible
    gs = [Grid(0, 0, 3, 2, 1, 2), Grid(3, 0, 2, 3, 7, 2),
          Grid(2, 6, 3, 2, 5, 5), Grid(0, 4, 2, 3, 1, 4)]
    grid_test(17, 16, 2, 3, gs, [(2, 4), (2, 5)])
    tiles = Counter((g.x + i*g.w, g.y + j*g.h, g.w, g.h)
                    for g in gs for i in range(g.nx) for j in range(g.ny))
    del tiles[2, 10, 3, 2]
    assert len(tiles) == 44 and len(loads(tiles)) == 264 and set(loads(tiles)) <= target
    print('Double and triple covers, three panels, 45 and 44 tiles checked.',
          count, 'states in independent fixed-pair search.', flush=True)



def constructed_figures():
    """Check the grid coordinates printed in Figures 2, 3 and 4."""
    tex = Path(__file__).with_name('two-vacancies.tex').read_text()

    def section(name):
        before = tex.split(r'\label{fig:' + name + '}', 1)[0]
        return before.rsplit(r'\begin{figure}', 1)[1]

    def read_grids(part):
        fields = re.findall(r"\\tiles" + r"\{(\d+)\}" * 6, part)
        return [Grid(*map(int, record)) for record in fields]

    def holes(W, H, a, b, grids, missing):
        grid_test(W, H, a, b, grids, missing)
        # Independently expand every grid box to its cells.
        count = Counter((i, j)
                        for x, y, w, h, c, r in grids
                        for i in range(x, x+w*c) for j in range(y, y+h*r))
        assert count == {z: 1 for z in product(range(W), range(H))
                         if z not in missing}

    moved = section('wall').split('{One vacancy moved}', 1)[1]
    holes(17, 16, 2, 3, read_grids(moved), {(2, 4), (2, 5)})

    diagram = section('core')
    template = tex.split(r'\newcommand{\corepic}', 1)[1].split(r'\begin{figure}', 1)[0]
    assert r'\foreach \i in {0,1,2}' in template
    assert r'({4*\i},{5*\i}) rectangle ++(5,4)' in template
    assert r'\hole{4}{4}\hole{8}{9}' in template
    middle = [Grid(4*i, 5*i, 5, 4, 1, 1) for i in range(3)]
    strip_data, = re.findall(r"\\foreach \\x/\\y/\\h in \{([0-9,/]+)\}", template)
    for item in strip_data.split(','):
        x, y, h = map(int, item.split('/'))
        assert h % 5 == 0
        middle.append(Grid(x, y, 4, 5, 1, h//5))
    assert len(middle) == 7
    holes(13, 14, 5, 4, middle, {(4, 4), (8, 9)})
    for panel, W, H, n in (("Four arms", 37, 46, 85),
                           ("Longer arms", 57, 66, 188)):
        view = diagram.split("{" + panel + "}", 1)[1].split(r'\end{scope}', 1)[0]
        assert r'\begin{scope}[shift={(12,16)}]\corepic' in view
        grids = read_grids(view) + [g._replace(x=g.x+12, y=g.y+16) for g in middle]
        holes(W, H, 5, 4, grids, {(16, 20), (20, 25)})
        assert len(grids) == 11 and sum(g.nx*g.ny for g in grids) == n
        assert set(grids) == set(two_deficit(W, H, 5, 4, n))

    shifted = section('adj').split('{Shift five cells left}', 1)[1]
    holes(28, 9, 2, 5, read_grids(shifted), {(8, 4), (9, 4)})
    print('Figures 2 to 4 checked, including 85 and 188 tiles in eleven grids.')

def arithmetic(W, H, a, b):
    """The wall tests via direct enumeration, independent of base boards."""
    def fills(L):
        return [(x, L-x) for x in range(0, L+1, a) if (L-x) % b == 0]
    cw, ch = fills(W), fills(H)
    if not cw or not ch:
        return False
    for r, u, sga, sgb in product((1, 2), (1, 2), (-1, 1), (-1, 1)):
        s, v = 2//r, 2//u
        if (W-sga*r) % a or (H-sga*s) % a or (W-sgb*u) % b or (H-sgb*v) % b:
            continue
        if len(cw) == 1 and sgb*v*cw[0][0] + sga*s*cw[0][1] != 2:
            continue
        if len(ch) == 1 and sgb*u*ch[0][0] + sga*r*ch[0][1] != 2:
            continue
        return True
    return False


def arithmetic_tests():
    counts = Counter()
    largest = 0
    for a in range(3, 14):
        for b in range(a+1, 21):
            if gcd(a, b) != 1:
                continue
            p = a*b
            for W in range(1, 4*p+1):
                g = gcd(W, p)
                if 2 % g:
                    continue
                H0 = ((2//g)*pow(W//g, -1, p//g)) % (p//g)
                for H in range(H0 or p//g, 4*p+1, p//g):
                    if W*H <= 2:
                        continue
                    n = (W*H-2)//p
                    gs = two_deficit(W, H, a, b, n)
                    good = arithmetic(W, H, a, b)
                    assert good == (gs is not None), (W, H, a, b)
                    if good:
                        grid_test(W, H, a, b, gs)
                        largest = max(largest, len(gs))
                    counts['positive' if good else 'negative'] += 1
    print('Direct sign/filling comparison', dict(counts), 'largest grid count', largest,
          flush=True)


def grid_limits():
    """Exercise both sign choices with and without each extra margin."""
    for W0, H0 in ((37, 46), (43, 34), (46, 37), (34, 43)):
        for i, j in product((0, 1, 2**128), repeat=2):
            W, H = W0 + 20*i, H0 + 20*j
            gs = two_deficit(W, H, 5, 4, (W*H-2)//20)
            assert len(gs) == 11
            grid_test(W, H, 5, 4, gs)
    for W, H, a, b, x, y in ((16, 11, 2, 3, 7, 2), (28, 19, 2, 5, 13, 4),
                             (22, 23, 3, 4, 10, 11)):
        gs = horizontal_pair(W, H, a, b, x, y)
        assert len(gs) == 8
        grid_test(W, H, a, b, gs, [(x, y), (x+1, y)])
    print('Grid bounds attained on 36 free and 3 adjacent examples.')


def large_examples():
    count, mask_count, largest = 0, 0, 0
    for t in (5, 100, 2**100, 2**2048):
        a, b = t, t+1
        p = a*b
        W, H = 2*t*t+t+1, 2*t*t+3*t+2
        for W0, H0 in ((W, H), (W+p, H+p), (W+17*p, H+31*p)):
            n = (W0*H0-2)//p
            for g in (1, 5, 2**127):
                args = (g*W0+g-1, g*H0+g-1, g*b, g*a, n)
                gs = two_deficit(*args)
                assert check(*args, gs)
                assert not check(*args, gs + gs[:1])
                assert not check(*args, [gs[0]._replace(x=-1)] + gs[1:])
                largest = max(largest, n.bit_length())
                count += 1
        for L, R, D, U in product(range(1, 5), repeat=4):
            b = 2*t+1
            x, y = L*b-2, D*b-1
            W, H = (L+R)*b-2, (D+U)*b-1
            if W*H % 2:
                continue
            gs = horizontal_pair(W, H, 2, b, x, y)
            if gs is not None:
                grid_test(W, H, 2, b, gs, [(x, y), (x+1, y)])
                assert len(gs) <= 8
                mask_count += 1
    print('Large/scaled free examples', count, 'largest tile count bits', largest,
          'adjacent grids checked', mask_count, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable the certificate checks.')
    check_records()
    grid_limits()
    certify_covers()
    constructed_figures()
    for x in (8, 13):
        gs = horizontal_pair(28, 9, 2, 5, x, 4)
        assert (gs is not None) == (x == 8)
        if gs is not None:
            grid_test(28, 9, 2, 5, gs, [(8, 4), (9, 4)])
    assert len(two_deficit(37, 46, 5, 4, 85)) == 11
    assert two_deficit(14, 13, 3, 4, 15) is None
    assert two_deficit(17, 16, 2, 3, 45) is not None
    direct_tests()
    large_examples()
    arithmetic_tests()
