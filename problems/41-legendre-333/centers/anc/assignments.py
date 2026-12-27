"""Check the actual pairs passing the within-row correlations."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import argparse
import json
import struct

from audit_rows import read
from centered import minority, table
from locations import colors, check, get_four, catalog
from rows import SUMS, FULL, mask, expand
from runtime import digest, where, run


@lru_cache(None)
def choices():
    return {mask(expand(x)) for x in table()}


def unpack(k, v, masks):
    assert len(masks) == 18
    for x, c, t in zip(masks, v, sum(SUMS[k], ())):
        assert 0 < x < FULL and 37 - 2*x.bit_count() == t
        assert ((x >> c) | (x << (37-c))) & FULL in choices()
    return [sum(((masks[u+i%9] >> (i % 37)) & 1) << i for i in range(333))
            for u in (0, 9)]


def integers(rows):
    text = ''.join(str(i) + ' ' + ' '.join(map(str, t[2])) + '\n'
                   for i, t in enumerate(rows))
    direct = run('integer', data=text).splitlines()
    assert len(direct) == len(rows)
    hist = Counter()
    for i, (line, (m, wrong, _)) in enumerate(zip(direct, rows)):
        j, *c = map(int, line.split())
        assert i == j and len(c) == 333 and c[0] == 666
        assert wrong == sum(z != -2 for z in c[1:]) and wrong > 0
        assert c[9::9] == [-2] * 36
        # Independent computation on the two 333-bit negative supports.
        a, b = m
        assert a.bit_count() == b.bit_count() == 166
        x, y = a | (a << 333), b | (b << 333)
        assert all(t == 4*((a & (x >> k)).bit_count() + (b & (y >> k)).bit_count()) - 662
                   for k, t in enumerate(c))
        hist[wrong] += 1
    return hist


def terminal(ref, four):
    k, s, n, key, stamp, totals, sample, hits = ref
    assert k in (0, 1) and s in (None, 0, 1)
    assert n > 0 and len(bytes.fromhex(key)) == len(bytes.fromhex(stamp)) == 32
    assert len(totals) == 4 and totals[0] == n*12**2*13**4
    assert 0 < totals[3] == len(hits) <= totals[2] and 0 < totals[1] <= totals[2]
    rows = []
    seen = set()
    for c, failed, *x in hits:
        v = bytes(c)
        check(k, v, s)
        assert v != bytes(18) and tuple(x) not in seen
        seen.add(tuple(x))
        if s is None:
            assert v in four
        else:
            assert max(colors(v)) > 4
        rows.append((unpack(k, v, x), failed, x))
    return integers(rows)


# Use ordered bytes for centers and three unsigned counts per center.
def report(k, s, stream):
    from hashlib import sha256
    h, r = sha256(), sha256()
    hits = []
    sums = [0]*4
    sample = []
    prev = None
    n = 0
    for v, values, passed in stream:
        assert prev is None or prev < v
        prev = v
        rank, choices, labels, expanded, inner, solutions = values
        assert rank == 12 and choices == 12**2*13**4 and solutions == 0
        assert inner == len(passed) <= expanded and 0 <= labels <= expanded
        h.update(v)
        r.update(v + struct.pack('<3Q', labels, expanded, inner))
        sums = [x+y for x, y in zip(sums, values[1:5])]
        if n < 5 or (passed and len(sample) < 9):
            sample.append([list(v), labels, expanded, inner])
        n += 1
        hits.extend([list(v), *t] for t in sorted(passed))
    return [k, s, n, h.hexdigest(), r.hexdigest(), sums, sample, hits]


@lru_cache(None)
def minority_input():
    return minority()


def batch(job):
    k, centers = job
    text = ''.join(f'center {k} 0 ' + ' '.join(map(str, v)) + '\n' for v in centers)
    a = run('assign', 12, data=text)
    b = run('check_assign', data=minority_input()+text)
    out = []
    for second, lines in enumerate([a, b]):
        i, hits = 0, []
        for key, (profile, *r) in read(lines):
            assert profile == k
            if key == 'test':
                if second:
                    assert r.pop(0) == i
                assert len(r) == 19 and 0 < r[0] <= 332
                hits.append(r)
                continue
            assert key == 'case' and r.pop(0) == i
            if second:
                assert [r, sorted(hits)] == [out[i][1][2:5], out[i][2]]
            else:
                out.append([centers[i], r, sorted(hits)])
            i += 1
            hits = []
        assert not hits and i == len(centers)
    return out


def smoke(ref):
    k, s, n, key, stamp, totals, sample, hits = ref
    assert len(sample) == 9 and len({bytes(t[0]) for t in sample}) == 9
    for c, t, u, v in sample:
        check(k, bytes(c), s)
    out = batch((k, [bytes(a[0]) for a in sample]))
    for (v, a, raw), (c, *numbers) in zip(out, sample):
        assert list(v) == c and a == [12, 12**2*13**4, *numbers, 0]
        assert len(raw) == numbers[2]
        assert raw == [z[1:] for z in hits if z[0] == c]


def check_group(ref, centers, workers):
    k, s, n, key = ref[:4]
    assert len(centers) == n and digest(b''.join(centers)) == key
    jobs = [(k, centers[i:i+1024]) for i in range(0, n, 1024)]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        items = (item for data in pool.map(batch, jobs) for item in data)
        assert report(k, s, items) == ref


def verify(full=False, trial=False, workers=1):
    f = get_four(json.loads((where/'locations.json').read_bytes()), False)
    refs = json.loads((where/'four-lifts.json').read_bytes())
    assert [r[:3] for r in refs] == [[0, None, 876], [1, None, 913]]
    assert [r[5] for r in refs] == [[3602798784, 505328, 2117350, 10],
                                    [3754971792, 525668, 2202158, 13]]
    hist = Counter()
    for ref in refs:
        k = ref[0]
        assert digest(b''.join(f[k][1:])) == ref[3]
        hist.update(terminal(ref, f[k]))
        if trial:
            smoke(ref)
        if full:
            check_group(ref, f[k][1:], workers)
    assert sum(hist.values()) == 23 and min(hist) == 268
    print('four centers', sorted(hist.items()), flush=True)


def verify_three(full=False, trial=False, workers=1):
    refs = json.loads((where/'three-lifts.json').read_bytes())
    assert [v[:3] for v in refs] == [
        [0, 0, 106286], [0, 1, 105773], [1, 0, 105876], [1, 1, 105515]]
    assert [v[5] for v in refs] == [
        [437131360224, 61254298, 257046736, 1504],
        [435021502032, 60950870, 255792402, 1535],
        [435445118784, 61018848, 256029168, 1584],
        [433960403760, 60817932, 255202208, 1489]]
    hist = Counter()
    for ref in refs:
        hist.update(terminal(ref, []))
        if trial:
            smoke(ref)
    assert sum(hist.values()) == 6112 and min(hist) == 252
    print('three centers on one side', sorted(hist.items()), flush=True)
    if full:
        found = set()
        for k, s, values in catalog(True, False, workers):
            if s is None:
                continue
            assert (k, s) not in found
            check_group(refs[2*k+s], values, workers)
            found.add((k, s))
            print('Both searches checked', k, s, len(values), flush=True)
        assert len(found) == len(refs)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--full', action='store_true')
    p.add_argument('--smoke', action='store_true')
    p.add_argument('--three', action='store_true', help='test the additional three-center cases')
    p.add_argument('--workers', type=int, default=1)
    a = p.parse_args()
    if a.three:
        verify_three(a.full, a.smoke, a.workers)
    else:
        verify(a.full, a.smoke, a.workers)
