"""Independent physical checks of the indexed reader. Run with python3 -B."""
from bisect import bisect_left, insort
from collections import Counter
from itertools import product
from math import gcd
from random import Random
from pathlib import Path
import re
from short_strips import Grid, MissingRow, Strip, permitted_rows


def sweep(W, H, a, b, count, grids):
    events, area = [], 0
    for g in grids:
        assert g.nx > 0 and g.ny > 0
        assert (g.u, g.v) in ((a, b), (b, a))
        x, y = g.x, g.y
        z, w = x+g.u*g.nx, y+g.v*g.ny
        assert 0 <= x < z <= W and 0 <= y < w <= H
        area += (z-x)*(w-y)
        events.extend(((x, 1, y, w), (z, -1, y, w)))
    active = []
    for x, opening, y, z in sorted(events):
        if opening < 0:
            active.remove((y, z))
            continue
        j = bisect_left(active, (y, z))
        assert not j or active[j-1][1] <= y
        assert j == len(active) or z <= active[j][0]
        insort(active, (y, z))
    assert not active and area == count*a*b
    return len(events)//2


def individual(parts):
    for z in parts:
        if isinstance(z, Grid):
            yield z
        else:
            for j, i in product(range(z.n), repeat=2):
                yield z.cell(j, i)


def test_grid_reader(board, verify_ranks=False):
    grids = []
    rank = 0
    for token in range(board.tokens+1):
        if token == board.tokens:
            pieces = board.extra
        else:
            assert board.prefix(token)[1] == rank
            pieces = board.parts(token)
        for g in individual(pieces):
            if verify_ranks:
                for i in range(g.ny):
                    for j in range(g.nx):
                        assert board.tile(rank) == (g.x+j*g.u, g.y+i*g.v, g.u, g.v)
                        rank += 1
            else:
                rank += g.count
            grids.append(g)
    assert board.count == rank == board.W*board.H//(board.a*board.b)
    return sweep(board.W, board.H, board.a, board.b, board.count, grids)


def direct_rows(W, H, a, b, t):
    """Vacancy classes by literal CRT enumeration and filled-wall distances."""
    eta = 1 if W % a == 1 else -1
    theta = 1 if H % b == b-1 else -1
    delta = int(theta == 1)
    margin = a*((-theta*pow(a, -1, b)) % b)-int(theta == -1)
    candidates = {y % a for y in range(margin, H-margin) if (y+delta) % b == 0}
    required = {j % a for j in (range(t) if eta > 0 else range(-t, 0))}
    return required <= candidates


def sums(w, a, b):
    return sum((w-i*a) % b == 0 for i in range(w//a+1))


def cases(limit=30):
    counts = Counter()
    for a, b in product(range(3, limit+1), repeat=2):
        if gcd(a, b) > 1:
            continue
        P = a*b
        U = pow(b, -1, a)
        s = 1 if 2*U < a else -1
        h = min(U, a-U)
        for t, e, q in product(range(1, min(a, b)-1), (-1, 1), (1, 2)):
            m, p = t*h//a, 2*(t*h//a)+2
            F, G = b*((s*e*U) % a), a*((s*pow(a, -1, b)) % b)
            W = F+a*((s*t*pow(a, -1, b)) % b)+p*P
            H = G+b*((s*e*t*U) % a)+q*P
            assert sums(W, a, b) == p+1 and sums(H, a, b) == q+1
            assert W*H % P == t
            allow = direct_rows(W, H, a, b, t)
            assert allow == (q == 2 or permitted_rows(a, h, e, t))
            counts['inputs'] += 1
            try:
                board = Strip.from_board(W, H, a, b)
            except MissingRow:
                assert not allow
                counts[f'exclusions e={e}'] += 1
                continue
            assert allow and (board.a, board.b, board.t, board.e, board.m, board.p, board.q) == (a, b, t, e, m, p, q)
            assert (board.W, board.H) == (W, H)
            counts['grids'] += test_grid_reader(board)
            counts['sweeps'] += 1
            counts[f'e={e} q={q}'] += 1
            counts['zero packet'] += int(any(board.packet_span(i)[2] == 0 for i in range(1, board.n+1)))
            counts['extended'] += int(bool(board.extra))
            counts['both signs reversed'] += int(board.s < 0)
    return counts


def direct_readback():
    examples = [
        (17, 13, 8, 1, 3, 1), (17, 13, 8, -1, 4, 2),
        (13, 17, 8, 1, 3, 1), (17, 13, 7, -1, 4, 2),
        (13, 18, 6, -1, 3, 1), (11, 14, 5, 1, 4, 1),
        (11, 14, 6, 1, 4, 2), (11, 14, 6, 1, 7, 4),
        (5, 6, 1, -1, 2, 2), (7, 8, 2, -1, 1, 1),
        (9, 10, 6, 1, 1, 1), (10, 9, 5, -1, 2, 2)]
    counts = Counter()
    for params in examples:
        B = Strip(*params)
        counts['grids'] += test_grid_reader(B, True)
        counts['all tiles'] += B.count
        counts['expanded boards'] += 1
        for j in (-1, B.count):
            try:
                B.tile(j)
                raise AssertionError(j)
            except IndexError:
                pass
    return counts


def figures():
    """Compare the manuscript's first diagram with the constructed physical grids."""
    source = Path(__file__).with_name("short-strips.tex")
    if not source.is_file():
        return
    B = Strip.from_board(1087, 638, 17, 13)
    G = [g for j in range(B.tokens) for g in individual(B.parts(j))]
    text = source.read_text()
    entries = re.findall(r'\\filledgrids\{[^}]+\}\{(\d+)\}\{(\d+)\}\{([^}]+)\}', text)
    shown = []
    for u, v, record in entries:
        for section in record.split(','):
            shown.append((*map(int, section.split('/')), int(u), int(v)))
    assert sorted(shown) == sorted((g.x, g.y, g.nx*g.u, g.ny*g.v, g.u, g.v) for g in G)
    dots = re.search(r'\\foreach \\xx/\\yy in \{([\d/,]+)\}', text).group(1)
    dots = [tuple(map(int, pair.split('/'))) for pair in dots.split(',')]
    assert len(set(dots)) == len(dots) == B.t
    assert all(0 <= x < B.W and 0 <= y < B.H and all(
        not(g.x <= x < g.x+g.nx*g.u and g.y <= y < g.y+g.ny*g.v) for g in G) for x, y in dots)
    print('opening figure', len(shown), 'grids,', len(dots), 'vacancies')
    for W,H in [(1088,417),(1087,418),(1086,417),(1087,416)]:
        try:
            Strip.from_board(W,H,17,13)
        except MissingRow as exc:
            raise AssertionError("Unrelated residues must not trigger the theorem") from exc
        except ValueError:
            continue
        raise AssertionError((W,H))


def big():
    r = Random(329)
    a = 2**160+1
    t = a-2
    samples = [(a, a+1, t, 1, 1, 1),
               (a, a+2, t, 1, 2*t, 2),
               (a+2, a, t, -1, 2*t, 2),
               (a+1, a, t, -1, 2**252, 2**197)]
    for params in samples:
        B = Strip(*params)
        ranks = {0, B.count-1, B.base_count-1, *(r.randrange(B.count) for _ in range(32))}
        for j in (0, B.tokens//2, B.tokens-1):
            rank = B.prefix(j)[1]
            ranks.update((rank, B.prefix(j+1)[1]-1))
        parts = []
        for j in ranks:
            x, y, w, h = B.tile(j)
            parts.append(Grid(x, y, 1, 1, w, h))
        sweep(B.W, B.H, B.a, B.b, len(parts), parts)
        print('large', B.m.bit_length(), B.tokens.bit_length(), B.count.bit_length(), len(parts))


if __name__ == '__main__':
    figures()
    print(dict(direct_readback()), flush=True)
    big()
    print(dict(cases()), flush=True)
