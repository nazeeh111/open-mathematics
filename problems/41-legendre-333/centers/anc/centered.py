"""Cubic characters. Check centered arrays, all row shifts, and all block shifts."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from functools import lru_cache
import argparse
import json

from audit_rows import read
from rows import expand, mask, shapes, SUMS
from runtime import where, run


def rotate(x, j):
    return (x & 4096) | (((x & 4095) >> j | (x & 4095) << (12-j)) & 4095)


def normalize(k, x):
    return k, min(tuple(rotate(v, i) for v in x) for i in range(12))


def blocks(x):
    # Dihedral moves of a block preserve (0,d) and (3,d) only.
    choices = []
    for w in (0, 9):
        for t in range(3):
            triple = x[w+t:w+9:3]
            s = [sum(expand(i)) for i in triple]
            keep = {triple}
            for c in range(3):
                p = [(2*c-j) % 3 for j in range(3)]
                if s == [s[j] for j in p]:
                    keep.add(tuple(rotate(triple[j], 6) for j in p))
            choices.append(keep)
    for v in product(*choices):
        yield tuple(v[i//9*3+i%3][(i % 9)//3] for i in range(18))


def signs(x, key):
    a = list(map(expand, x))
    shift = (0, key % 37, key // 37)
    return [a[i % 9][(i-shift[i % 3]) % 37] for i in range(333)]


def verify_signs(x, i, j):
    a, b = signs(x[:9], i), signs(x[9:], j)
    assert sum(a) == sum(b) == 1
    # Direct integer products in ordinary cyclic order.
    c = [sum(u*v + w*z for u, v, w, z in zip(a, a[h:]+a[:h], b, b[h:]+b[:h]))
         for h in range(333)]
    assert c[0] == 666 and c[3::3] == [-2] * 110
    # Independently count differences of negatives by cyclic intersections.
    A, B = mask(a), mask(b)
    f, g = A | (A << 333), B | (B << 333)
    assert all(c[h] == 4*((A & (f >> h)).bit_count() + (B & (g >> h)).bit_count()) - 662
               for h in range(333))
    return sum(z != -2 for z in c[1:])


@lru_cache(None)
def cross(a, b):
    u, v = expand(a), expand(b)
    return [sum(x*y for x, y in zip(u, v[d:] + v[:d])) for d in range(37)]


def lines(x):
    g = [tuple(map(sum, zip(*(cross(x[i], x[(i+1) % 9]) for i in range(t, 9, 3)))))
         for t in range(3)]
    # Only eight lags are needed for this comparison.
    return [tuple(g[0][(h-a) % 37] + g[1][(h+a-b) % 37] + g[2][(h+b) % 37]
                  for h in range(8)) for a, b in product(range(37), repeat=2)]


def prefixes(x):
    a, b = lines(x[:9]), lines(x[9:])
    b = [tuple(-2-z for z in row) for row in b]
    counts = [37**4]
    for j in range(1, 9):
        d = Counter(v[:j] for v in a)
        counts.append(sum(d[v[:j]] for v in b))
        if not counts[-1]:
            return counts
    raise AssertionError('check the surviving sign choices')


def table():
    rows = shapes()
    valid = {x for a in rows.values() for col in a.values() for x in col}
    valid |= {x ^ 8191 for x in valid}
    return valid


def minority():
    # Independent 37-bit inputs for the low-moment and block checks.
    lines = []
    for x in sorted(table()):
        a = expand(x)
        if sum(a) > 0:
            lines.append(f'row {a.count(-1)} {mask(a)}\n')
    assert len(lines) == 74
    return ''.join(lines)


def verify_hits(hits, traces, short=False):
    valid = table()
    direct = set()
    totals = Counter()
    for j, (k, v, counts) in enumerate(hits):
        x = tuple(v)
        assert k in (0, 1) and len(x) == 18 and set(x) <= valid
        assert tuple(sum(expand(q)) for q in x) == sum(SUMS[k], ())
        if not short or j in (0, 48, 159):
            assert verify_signs(x, 0, 0) > 0
            assert prefixes(x) == counts
        totals.update(dict(enumerate(counts)))
        assert (k, x) not in direct
        direct.add((k, x))
    assert len(direct) == len({normalize(*a) for a in direct}) == 160
    assert Counter(k for k, x in direct) == {0: 48, 1: 112}
    assert [totals[i] for i in range(9)] == [
        299865760, 19886654, 1310315, 85942, 5637, 382, 26, 1, 0]
    reached = set()
    for k, v, counts in traces:
        orbit = {(k, y) for y in blocks(tuple(v))}
        assert not reached.intersection(orbit) and min(orbit) == (k, tuple(v))
        reached |= orbit
    assert len(traces) == 17 and reached == direct
    assert Counter(tuple(c) for k, x, c in traces) == {
        (769, 559873): 13, (770, 560602): 2, (961, 699841): 1, (962, 700570): 1}
    print('centered arrays and representatives', len(direct), len(traces), flush=True)


def ranges(k, alt):
    end = 28836 if alt else 21705
    width = 192 if alt else 128
    start = k * (192 if alt else 40)
    if start:
        yield k, 0, start
    for i in range(start, end, width):
        yield k, i, min(i+width, end)


def parse(output, job, alt):
    tag = 'pair' if alt else 'match'
    *lines, (last, counts) = read(output)
    assert last == 'done' and tuple(counts[:3]) == job and counts[-1] == len(lines)
    assert len(counts) == (6 if alt else 7)
    assert all(t == tag and len(a) == 18 for t, a in lines)
    return counts[3:5], [a for t, a in lines]


def search(hits, pool, alt):
    def task(job):
        output = run('check_centered', *job) if alt else run(
            'centered', *job, job[0]*21705+job[1]+1)
        return parse(output, job, alt)
    for k in range(2):
        q = list(ranges(k, alt))
        assert q[0][1] == 0 and q[-1][-1] == (28836 if alt else 21705)
        assert all(a[2] == b[1] for a, b in zip(q, q[1:]))
        counts = []
        found = []
        for c, v in pool.map(task, q):
            counts.append(c)
            found.extend(v)
        expected = (24751156736, 9326481312) if alt else (36371854336, 4663240656)
        assert tuple(map(sum, zip(*counts))) == expected
        want = [x for h, x, _ in hits if h == k]
        if alt:
            assert sorted(normalize(k, x) for x in found) == sorted(normalize(k, x) for x in want)
        else:
            assert sorted(found) == sorted(want)
        print('template placements', alt, k, expected, len(found), flush=True)


def displaced(traces, pool):
    def test(t):
        k, v, (n, restored) = t
        word = ' '.join(map(str, v)) + '\n'
        for name in ('trace', 'check_trace'):
            trials, (key, c) = list(read(run(name, data=word)))
            assert trials == ('lift', [0]*12)
            assert key == 'trace' and c[0] == c[1] == 457**3
            assert c[2] >= n and c[3:] == [n, restored, 1]
    list(pool.map(test, traces))
    print('all trace matches and all restored displacements', len(traces), flush=True)


def sparse():
    assert run('varying').splitlines() == ['total 33600 0']
    assert run('check_varying', data=minority()).splitlines() == [
        '0 0 1 18432', '0 0 3 960', '1 0 3 960', '1 1 3 18432', 'total 38784 0']
    print('one or two varying blocks', flush=True)


def verify_shifts(hits, report, short=False):
    total = Counter()
    best = 333
    best_axis = 333
    passing = 0
    for i, (v, (k, x, _)) in enumerate(zip(report, hits)):
        j, e, a, b, mult, axis, other, both, sol, *hist = v
        assert j == i and len(hist) <= 112 and 0 <= a < 1369 and 0 <= b < 1369
        assert all(type(n) is int and n >= 0 for n in v)
        assert both == sol == 0 and 0 <= axis <= 37**4
        assert sum(hist) == 37**4 and mult == hist[-1] > 0 and e == 2*(112-len(hist))
        assert (e <= other <= 222 and other % 2 == 0) if axis else other == 333
        if not short or i in (0, 48, 159) or e == 172:
            assert verify_signs(x, a, b) == e
        total.update(dict(enumerate(hist)))
        best = min(e, best)
        best_axis = min(other, best_axis)
        passing += axis
    assert len(hits) == len(report) == 160 and sum(total.values()) == 299865760
    assert (best, best_axis, passing) == (172, 178, 88272)
    print('translations', sum(total.values()), 'minimum failures', best,
          'all nonunits', passing, 'minimum in this subset', best_axis, flush=True)


def recheck_shifts(hits, report, short):
    for l in ([0, 159] if short else range(0, 160, 10)):
        n = 1 if short else 10
        data = ''.join(' '.join(map(str, [i] + hits[i][1])) + '\n' for i in range(l, l+n))
        for prog in ('blocks', 'check_blocks'):
            got = list(read(run(prog, data=data)))
            assert got == [('block', row) for row in report[l:l+n]]


def verify(workers, full=False, smoke=False):
    hits = json.loads((where / 'centered.json').read_text())
    traces = json.loads((where / 'traces.json').read_text())
    report = json.loads((where / 'blocks.json').read_text())
    verify_hits(hits, traces, smoke and not full)
    verify_shifts(hits, report, smoke and not full)
    if full or smoke:
        recheck_shifts(hits, report, not full)
    if full:
        with ThreadPoolExecutor(workers) as pool:
            for alt in (False, True):
                search(hits, pool, alt)
            displaced(traces, pool)
        sparse()


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--smoke', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    args = parser.parse_args()
    assert args.workers > 0
    verify(args.workers, args.full, args.smoke)
