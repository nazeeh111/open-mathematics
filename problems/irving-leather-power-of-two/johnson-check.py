"""Separate replay of Jamar Johnson's order-eight inequalities, version 1.0.1.

Usage: python3 johnson-check.py /path/to/unrestricted-stable-matchings-8 [generated-tables]
The external input is data. No code from the supplied paths is executed.
See prior-work.md for sources, the search that produces those data and scope.
"""

from fractions import Fraction
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import gzip
import json
import sys


def witness():
    data = json.loads((Path(__file__).parent / 'schedules/best.json').read_text())
    a, b = data['men'], data['women']
    n = 8
    assert a == [[i ^ t for t in range(n)] for i in range(n)]
    assert b == [[j ^ t for t in reversed(range(n))] for j in range(n)]
    assert all(sorted(x) == list(range(n)) for x in a + b)
    found = []
    for p in permutations(range(n)):
        inv = [p.index(j) for j in range(n)]
        if not any(a[i].index(j) < a[i].index(p[i]) and
                   b[j].index(i) < b[j].index(inv[j])
                   for i in range(n) for j in range(n)):
            found.append(list(p))
    assert found == data['stable_matchings'] and len(found) == 268
    assert len({(i, w) for p in found for i, w in enumerate(p)}) == 64
    print('XOR: 268 of 40320 bijections, exact list and 64 pairs verified')


def table(repo, directory, n):
    name = {5: 'five', 6: 'six'}[n]
    with gzip.open(repo / 'spectra' / (name + '.txt.gz'), 'rb') as src:
        saved = src.read()
    expected = {
        5: 'b9510de365abfbf3f0e5c99f0717f590d5a37f9687244377acf25c97b1f03409',
        6: 'd93e50ced93c39fade7f9879519d5f8e4d5caecd728a2ba63db2d3d7aa2f913c'
    }
    assert sha256(saved).hexdigest() == expected[n]
    rows = [tuple(map(int, line.split())) for line in saved.splitlines()]
    assert all(len(row) == 2*n-3 and min(row) >= 0 for row in rows)
    assert rows == sorted(set(rows)) and len(rows) == {5: 1893, 6: 146546}[n]
    if directory:
        with (directory / (name + '.txt')).open() as generated:
            assert rows == [tuple(map(int, row.split())) for row in generated]
    print(n, 'people,', len(rows), 'joint signatures')
    return rows


UNIT = 3312


def scale(q):
    a = Fraction(q) * UNIT
    assert a.denominator == 1
    return int(a)


def test(cert, rows, m):
    # Work in one common integer scale throughout. For each nonempty
    # interval use its bit set of slots, with 0 the leftmost slot.
    rhs = UNIT
    global_weights = dict(cert['weights'])
    assert set(global_weights) <= {'r', 'f', 'E1', 'E2', 'E3', 'N1', 'N2', 'N3'}
    assert len(global_weights) == len(cert['weights'])
    g = {key: scale(q) for key, q in global_weights.items()}
    assert min(g.values()) >= 0
    rhs += g['r']*m + g['f']*17
    net = [0, g['r'], 0, 0, g['f']]
    intervals = {}
    for k in (1, 2, 3):
        u, v = g.get('N'+str(k), 0), g.get('E'+str(k), 0)
        net[k] -= u*(8-2*k)
        net[k+1] += v*2*(k+1)
        for length in range(1, 8-2*k):
            for start in range(8-length):
                intervals[k, ((1 << length)-1) << start] = u-length*v

    local = 0
    for n, start, indices, vector in cert['local']:
        assert n in rows and 0 <= start <= n
        # Slot one represents index zero. Two extra slots at the
        # ends make out-of-range extensions detectable.
        width = 7-n
        base = ((1 << width)-1) << (start+1)
        cols = []
        for left, right in [(0, 0), (1, 0), (0, 1), (1, 1)]:
            mask = base | (left << start) | (right << (start+1+width))
            for k in range(1, (n-left-right)//2+1):
                cols.append((k, mask))
        assert indices == [j for j, (_, mask) in enumerate(cols) if not mask & 257]
        terms = [(j, scale(q)) for j, q in zip(indices, vector, strict=True)]
        # A whole signed combination is bounded by its maximum on a
        # common row. The bound applies once for each marked person.
        value = max(sum(row[j]*z for j, z in terms) for row in rows[n])
        local += 8*value
        for j, z in terms:
            level, w = cols[j]
            w >>= 1
            for k, mask in intervals:
                if k == level and mask & w == w:
                    intervals[k, mask] += z
    assert min(net[1:]) >= UNIT and min(intervals.values()) >= 0
    assert len(intervals) == 50  # lengths 1..5, 1..3 and 1
    print('event cap', m, 'antichain coefficients', *net[1:],
          'minimum interval coefficient', min(intervals.values()),
          'local', local, 'global with empty', rhs, 'scale', UNIT)
    return Fraction(rhs + local, UNIT)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) not in (2, 3):
        raise SystemExit('Run with assertions and the pinned checkout, optionally a table directory.')
    root = Path(sys.argv[1])
    generated = Path(sys.argv[2]) if len(sys.argv) == 3 else None
    witness()
    data = {n: table(root, generated, n) for n in (5, 6)}
    for file, limit, target in [('short', 24, 268), ('long', 28, Fraction(54452, 207))]:
        c = json.loads((root / 'checkers' / (file + '.json')).read_text())
        result = test(c, data, limit)
        assert result == target < 269
        print(file, 'bound', result)
