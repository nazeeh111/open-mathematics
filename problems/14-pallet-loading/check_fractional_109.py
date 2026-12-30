"""Exact placement LP certificates for 7 by 12 tiles on a 109 by 109 board.

Run with python3 check_fractional_109.py. No solver or library is needed.
The first line gives the denominator. Each following x y w m line assigns
mass m/denominator to (x, y, width w) and its three axis reflections.
"""
from pathlib import Path


def primal(text):
    rows = text.splitlines()
    d = int(rows[0])
    assert d > 0
    cells = [[0] * 109 for _ in range(109)]
    counts = {7: 0, 12: 0}
    seen = set()
    for line in rows[1:]:
        x, y, w, m = map(int, line.split())
        h = 19 - w
        assert w in counts and m > 0
        assert 0 <= 2*x < 109-w and 0 <= 2*y < 109-h
        for i in (x, 109-x-w):
            for j in (y, 109-y-h):
                assert (i, j, w) not in seen
                seen.add((i, j, w))
                counts[w] += m
                for a in range(i, i+w):
                    for b in range(j, j+h):
                        cells[a][b] += m
    assert counts[12] == 68*d and counts[7] == 73*d
    assert max(map(max, cells)) <= d
    return len(seen), d, sum(v == d for col in cells for v in col)


def dual():
    # Each original unit cell inherits the marked area of its image.
    s = [max(3*((t-12*j)//7) + 5*j for j in range(t//12+1)) for t in range(110)]
    assert s[0] == 0 and s[-1] == 46 and s == sorted(s)
    intervals = [range(x, y) for x, y in zip(s, s[1:])]
    weights = [[sum((x+y) % 3 == 2 for x in ix for y in iy)
                for iy in intervals] for ix in intervals]
    assert sum(map(sum, weights)) == 705
    checks = 0
    for w, h in ((12, 7), (7, 12)):
        for x in range(110-w):
            for y in range(110-h):
                assert sum(sum(weights[i][y:y+h]) for i in range(x, x+w)) >= 5
                checks += 1
    return checks


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions')
    n, d, t = primal(Path(__file__).with_name('fractional_109.txt').read_text())
    print(f'{n} positions, denominator {d}, {t} of 11881 cells tight')
    print(f'Width 12 has mass 68 and width 7 has mass 73. Total 141.')
    print(f'{dual()} placements checked. Upper bound 705/5 = 141.')
