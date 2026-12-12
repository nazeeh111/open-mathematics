"""Independent labelled mass and direct cycle recounts for twelve.cpp."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import factorial, prod
from pathlib import Path
import sys


@cache
def labelled(scores):
    """Number on a fixed labelled set with this prescribed list of outdegrees."""
    n = len(scores)
    if n <= 1:
        return int(not scores or scores == (0,))
    if scores[0] < 0 or scores[-1] >= n:
        return 0
    # Remove the first vertex. Its in-neighbours lose one point.
    count = 0
    for beaten_by in combinations(range(1, n), n-1-scores[0]):
        rest = [scores[i] - int(i in beaten_by) for i in range(1, n)]
        count += labelled(tuple(sorted(rest)))
    return count


@cache
def placements(scores, bounds):
    """Distinct assignments of a multiset of scores to labelled intervals."""
    if not bounds:
        return 1
    lo, hi = bounds[0]
    return sum(placements(scores[:i] + scores[i+1:], bounds[1:])
               for i, x in enumerate(scores) if lo <= x <= hi and
               (not i or scores[i-1] < x))


def masses():
    dist = [(s, labelled(s)) for s in combinations_with_replacement(range(2, 8), 10)
            if sum(s) == 45]
    yield (), sum(ways*placements(scores, ((2, 7),)*10) for scores, ways in dist)
    for d in (4, 5):
        for r in range(2, d):
            for k in range(d, 12-d):
                counts = (10-(d-1)-k+r, d-1-r, k-r, r)
                # Incidences to x,y are encoded only by category sizes.
                intervals = tuple((d-2+gain, 9-d+gain)
                                  for gain, number in zip((0, 1, 1, 2), counts)
                                  for _ in range(number))
                assignments = factorial(10)//prod(map(factorial, counts))
                size = sum(ways*placements(scores, intervals) for scores, ways in dist)
                yield (d, r, k), assignments*size


def census(g):
    """Root every directed cycle at its least label, using no endpoint deltas."""
    n = len(g)
    answer = [0]*(n+1)
    for v in range(n-2):
        dp = {(1 << v, v): 1}
        for size in range(1, n+1-v):
            nxt = {}
            for (mask, end), count in dp.items():
                if size >= 3 and g[end] & (1 << v):
                    answer[size] += count
                for i in range(v+1, n):
                    if (g[end] & ~mask) >> i & 1:
                        key = (mask | (1 << i), i)
                        nxt[key] = nxt.get(key, 0)+count
            dp = nxt
    return answer


def verify(path):
    expected = dict(masses())
    lines = path.read_text().splitlines()
    assert lines[0] == 'order 12 parents 191536 stride 1'
    _, encodings, _, base_mass, _, denom = lines[1].split()
    assert int(encodings) > 0 and int(denom) == 2520
    assert 2520*expected.pop(()) == int(base_mass)
    print('labelled ten-vertex bases', int(base_mass)//2520)
    print('d r k labelled-completions cycles-before cycles-after change')
    for line in lines[2:]:
        desc, rows = line.split(' rows ')
        fields = desc.split()
        info = dict(zip(fields[::2], map(int, fields[1::2])))
        d, r, k = (info[x] for x in ('d', 'r', 'k'))
        count = expected.pop((d, r, k))
        assert info['scaled_mass'] == 2520*count and info['checks'] > 0
        g = list(map(int, rows.split()))
        assert len(g) == 12 and all(0 <= v < 4096 for v in g)
        assert all(not (g[i] >> i & 1) and d <= g[i].bit_count() <= 11-d for i in range(12))
        assert all(((g[i] >> j) ^ (g[j] >> i)) & 1 for i, j in combinations(range(12), 2))
        assert g[11] >> 10 & 1 and g[11].bit_count() == d and g[10].bit_count() == k
        assert (g[10] & g[11]).bit_count() == r
        before = sum(census(g))
        g[11] ^= 1 << 10
        g[10] ^= 1 << 11
        after = sum(census(g))
        assert after-before == info['peak'] < 0
        print(d, r, k, count, before, after, after-before)
    assert not expected


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    if sys.argv[1:] == ['--masses']:
        for key, count in masses():
            print(*key, count, flush=True)
    else:
        verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('twelve.txt'))
