"""Compare the activated arithmetic reader against actual projected grids."""

from collections import Counter, defaultdict
from itertools import product
from math import ceil, comb

from width_threshold import threshold
from activated_runs import fixed, read_layer, sequences, stage
from audit_moving_runs import board, rectangles


def check(p, tally):
    a, b = p.a, p.b
    actual = [(g.x, g.x+b*g.columns, g.y, g.y+a*g.rows)
              for g in rectangles(p) if g.w == b]
    expected = list(fixed(p))
    for seq in sequences(p):
        for m in range(seq.length):
            for l, r, lo, hi, _ in stage(p, seq, m):
                assert 0 <= l <= r <= p.W and 0 <= lo <= hi <= p.H
                assert (r-l) % b == (hi-lo) % a == 0
                if l < r and lo < hi:
                    expected.append((l, r, lo, hi))
    assert Counter(actual) == Counter(expected), (p, Counter(actual)-Counter(expected))
    Q = threshold(p.beta, p.s)
    assert Q <= 4*p.h**2
    cap = 25+3*min(p.beta//2, p.s)
    if p.beta == 2:
        cap = 12
    for residue in (0, b-1):
        true = defaultdict(list)
        for left, right, low, high in actual:
            for j in range((left+b-1-residue)//b, (right+b-1-residue)//b):
                true[j].append((low, high))
        affine = {}
        levels = defaultdict(list)
        for j in range(1+(p.W-1-residue)//b):
            readings = list(read_layer(p, residue, j))
            assert len(readings) <= (34 if j < Q else 1)
            assert sorted((g.lo, g.hi) for g in readings) == sorted(true[j])
            assert len({g.family for g in readings}) == len(readings)
            for g in readings:
                assert g.interval(j) == (g.lo//a, g.hi//a)
                for expr, value in ((g.left, g.lo), (g.right, g.hi)):
                    assert ceil(expr.at(j)) == value//a
                assert affine.setdefault(g.family, (g.left, g.right)) == (g.left, g.right)
                levels[g.family].append((j, g.lo, g.hi))
            tally['layers'] += 1
            tally['active_records'] += len(readings)
        assert len(affine) <= cap
        for key, seq in levels.items():
            for k in (1, 2):
                coords = [v[k] for v in seq]
                assert coords == sorted(coords) or coords == sorted(coords, reverse=True)
                if p.beta == 2:
                    assert all(abs(r[k]-l[k]) <= a*(r[0]-l[0]) for l, r in zip(seq, seq[1:]))
        tally['families'] += len(affine)
    tally['boards'] += 1


def audit():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled")
    tally = Counter()
    for beta, s in product(range(2, 10), range(1, 6)):
        h = (beta-1)*s+1
        for d, extra in ((h, 0), (h*h, 2)):
            check(board(beta, s, d, extra), tally)
    # Newton interpolation on consecutive layers, including inactive slots.
    for D in (1, 2, 7, 13):
        for p in (board(2, 1, 2), board(3, 4, 9), board(4, 3, 12)):
            Q = threshold(p.beta, p.s)
            for start in range(0, Q, D+1):
                layers = [list(read_layer(p, 0, j)) for j in range(start, min(Q, start+D+1))]
                for rank in range(max(map(len, layers))):
                    for side in ('lo', 'hi'):
                        for scale in (1, p.a):
                            vals = [getattr(v[rank], side)//scale if rank < len(v) else 0
                                    for v in layers]
                            coeff, row = [], vals
                            while row:
                                coeff.append(row[0])
                                row = [r-l for l, r in zip(row, row[1:])]
                            assert len(coeff) <= D+1
                            assert all(sum(comb(j, i)*c for i, c in enumerate(coeff)) == v
                                       for j, v in enumerate(vals))
                            tally['interpolation_checks'] += len(vals)
    for t in (2, 7, 31, 127, 1024):
        s = 2**t
        for beta in (2, 2*s, 2*s+1):
            h = (beta-1)*s+1
            p = board(beta, s, h+2)
            for residue in (0, p.b-1):
                for j in (0, p.q//2, p.q-1):
                    for g in read_layer(p, residue, j):
                        assert 0 <= g.lo < g.hi <= p.H
                        assert g.interval(j) == (g.lo//p.a, g.hi//p.a)
                    tally['large_queries'] += 1
    print("Activated horizontal descriptions")
    for k, v in sorted(tally.items()):
        print(k, v)


if __name__ == '__main__':
    audit()
