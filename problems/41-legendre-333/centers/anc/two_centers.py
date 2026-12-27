"""Full sign test with at most two row centers on each side.

Use both implementations at each step. The public table records the counts
of the individual intervals and a digest of the ordered records in each.
"""
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from pathlib import Path
import argparse
import json
import math

import defects
from audit_rows import powers, read
from runtime import digest, run, where


def ac9(x):
    return tuple(sum(x[i]*x[(i+h) % 9] for i in range(9)) for h in range(5))


def third(x):
    return (3*sum(sum(x[i::3])**2 for i in range(3))-1)//2


def dihedral(x):
    c = sum(i*z for i, z in enumerate(x)) % 9
    a = x[c:] + x[:c]
    b = a[:1] + a[:0:-1]
    p, q = sum(a[1::3]), sum(a[2::3])
    return min(a, b) if p == q else a if p < q else b


@lru_cache(maxsize=80000)
def images(x):
    return tuple(dihedral(tuple(x[(i*k) % 9] for i in range(9))) for k in (1, 4, 7))


def group(words):
    assert len(words) == 22853
    first, second = defaultdict(set), defaultdict(set)
    for x in words:
        assert len(x) == 9 and sum(x) == 1
        for z in images(x):
            p = third(z)
            assert min(p, 668-p) in powers
            if p < 334:
                first[ac9(z)].add(z)
            else:
                y = tuple(668*(j == 0)-74-v for j, v in enumerate(ac9(z)))
                second[y].add(z)
    result = set()
    for v in first.keys() & second.keys():
        for x in first[v]:
            for y in second[v]:
                result.add(min(zip(images(x), images(y))))
    return sorted(x+y for x, y in result)


def sums(pairs, full=True):
    assert pairs == sorted(set(pairs))
    if full:
        assert len(pairs) == 2407
    lines = []
    for z in pairs:
        a, b = z[:9], z[9:]
        assert len(z) == 18 and sum(a) == sum(b) == 1
        assert min(zip(images(a), images(b))) == (a, b)
        assert third(a) in powers
        assert all(x % 2 and (x % 3 or abs(x) == 9) for x in z)
        assert all(x+y == 668*(j == 0)-74 for j, (x, y) in enumerate(zip(ac9(a), ac9(b))))
        row = [third(a), sum(abs(x) == 1 for x in z), sum(abs(x) == 9 for x in z), *z]
        lines.append(' '.join(map(str, row))+'\n')
    return ''.join(lines)


def extract(a, b):
    def one(s):
        tot, hits = {}, set()
        for tag, r in read(s):
            if tag == 'hit':
                assert len(r) == 23 and tuple(r) not in hits
                hits.add(tuple(r))
            else:
                k = tuple(r[:2])
                assert tag == 'total' and k not in tot
                tot[k] = r[2:]
        return tot, hits
    s, x = one(a)
    t, y = one(b)
    assert x == y and len(x) == 6170
    assert {k: v[-3:] for k, v in s.items()} == t
    return [list(k)+s[k] for k in sorted(s)], sorted(x)


def centers(r):
    _, a, b, d, y = r[:5]
    assert min(a, b) >= 0 and max(a, b) < 256 and 0 <= y <= 18
    assert (not y) == (not (a or b))
    if a and b:
        assert 1 <= d <= 36
    else:
        assert d == int(bool(a or b))
    return [(w << 1 >> i & 1)*u % 37 for w, u in ((a, y), (b, d*y)) for i in range(9)]


def validate(pairs, tables, hits):
    assert hits == sorted(set(hits))
    labels = list(tables)
    weight = [37-2*tables[d][0].bit_count() for d in labels]
    def second(x):
        return -2*sum(i*i for i in range(37) if x >> i & 1) % 37
    moment = [second(tables[d][0]) for d in labels]
    assert all(second(w) == m for d, m in zip(labels, moment) for w in tables[d])
    for r in hits:
        assert 0 <= r[0] < len(pairs) and len(r) == 23
        s = pairs[r[0]]
        c = centers(r)
        t = r[5:]
        bad = [i for i in t if i != -1]
        assert 3 <= len(bad) <= 6 and all(0 <= i < 72 for i in bad)
        assert not any(map(sum, zip(*(labels[i] for i in bad))))
        assert all((v % 3 != 0 if j == -1 else abs(v) == weight[j]) for j, v in zip(t, s))
        p = [(1 if v > 0 else -1)*moment[j] if j != -1 else 0 for j, v in zip(t, s)]
        for h in range(5):
            l = q = 0
            for i in range(18):
                j = i//9*9+(i+h) % 9
                u = s[i]*s[j]*(c[j]-c[i])
                l += u
                q += u*(c[j]-c[i])+s[i]*p[j]+p[i]*s[j]
            assert l % 37 == q % 37 == 0


def rotation(z, s, r, tables):
    assert not r[4]
    labels = list(tables.values())
    assert len(z) == sum(t >= 0 for t in r[5:])
    entire = (1 << 37)-1
    rows = {}
    for i, k in enumerate(r[5:]):
        if k < 0:
            continue
        w = z[len(rows)]
        assert (w if s[i] > 0 else w ^ entire) in labels[k]
        rows[i] = w
    if max(rows) < 9 or min(rows) >= 9:
        return 0
    for side in (0, 9):
        block = [k for k in rows if k//9*9 == side]
        assert len(block) == 3 and len({i % 3 for i in block}) == 1
        def works(m):
            for i in block:
                v = rows[side+(i+m) % 9]
                if any((v >> j ^ rows[i] >> (10*j % 37)) & 1 for j in range(37)):
                    return False
            return True
        assert works(3) or works(6)
    return 1


def signs(case):
    _, res, *m = case
    assert len(m) == 18 and all(0 <= v < 2**37 for v in m)
    a, b = ([1 - 2*((m[o+i % 9] >> (i % 37)) & 1) for i in range(333)] for o in (0, 9))
    assert sum(a) == sum(b) == 1
    c = [sum(a[i]*a[(i+h) % 333]+b[i]*b[(i+h) % 333] for i in range(333)) for h in range(333)]
    assert c[0] == 666 and c[9::9] == [-2]*36
    assert sum(v != -2 for v in c[1:]) == res
    print('Terminal masks', m, 'failed lags', res, flush=True)
    return tuple(m)


def consistent(totals, row, alt):
    tested, passed, solved, cycles, *data = row
    n, u, v, block, rate, open_cases, *other = alt
    assert len(data) == 44 and len(other) == 33
    assert min(row+alt) >= 0
    assert (n, u, v) == (tested, passed, solved) and n >= u >= v
    assert not open_cases and cycles == block+rate
    assert data[:22] == other[:22] and data[33:] == other[22:]
    a, b, f = (other[i:i+11] for i in range(0, 33, 11))
    assert sum(f) == sum(a[1:])+n
    assert all(p >= q for p, q in zip(a, b))
    assert b[0] >= cycles
    assert row[4] == totals


def join(k, hits, pairs, tables, first, second):
    def load(program):
        res, seen, at = [], [], k
        events = [0, 0]
        for tag, row in read(program):
            if tag == 'done':
                assert row == [k, k+len(hits)] and at == k+len(hits)
                return res, sorted(seen)
            assert row[0] == at
            if tag == 'terminal':
                seen.append(signs(row))
            elif tag == 'cycle':
                key = hits[at-k]
                kind = rotation(row[1:], pairs[key[0]], key, tables)
                events[kind] += 1
            else:
                assert tag == 'run'
                if len(row) == 49:
                    assert row[4] == sum(events)
                    res.append((row[1:], events))
                else:
                    assert len(row) == 40 and events == [0, 0]
                    res.append(row[1:])
                events = [0, 0]
                at += 1
        raise AssertionError('missing completion')
    a, s = load(first)
    b, t = load(second)
    assert len(a) == len(b) == len(hits) and s == t
    assert sum(x[1] for x, _ in a) == len(s)
    result = []
    labels = list(tables.values())
    for h, (row, events), alt in zip(hits, a, b):
        product = math.prod(len(labels[z]) for z in h[5:] if z >= 0)
        assert events == alt[3:5]
        consistent(product, row, alt)
        result.append(row+events)
    return result


def compact(t):
    return digest(json.dumps(t, separators=(',', ':')).encode())


def summarize(lo, labels, records):
    assert len(labels) == len(records) and records
    assert all(len(v) == 50 for v in records)
    total = list(map(sum, zip(*records)))
    return [lo, len(records), total[:4]+total[48:]+total[4:7]+total[37:40],
            compact(list(zip(labels, records)))]


def encode(hits):
    return ''.join('hit '+' '.join(map(str, r))+'\n' for r in hits)


def confirm(doc):
    summary = doc['ranges']
    pos = 0
    for start, n, counts, stamp in summary:
        assert start == pos and n == min(6170-pos, 40) and len(counts) == 12 and min(counts) >= 0
        assert counts[1:3] == [0, 0] and counts[3] == sum(counts[4:6])
        assert len(stamp) == 64 and stamp == stamp.lower() and int(stamp, 16) > 0
        pos += n
    assert pos == 6170
    total = list(map(sum, zip(*(r[2] for r in summary))))
    assert total == doc['total'] and total[1:6] == [0, 0, 120, 8, 112]
    assert sum(r[-2] for r in doc['shapes']) == pos
    assert sum(r[-1] for r in doc['shapes']) == 2300
    assert sum(r[-3] for r in doc['shapes']) == 204511342
    assert compact([summary, doc['shapes'], doc['pairs'], doc['hits']]) == doc['checksum']
    return total


def run_range(lo, stop, pairs, tables, hits, mask, profiles):
    raw = encode(hits[lo:stop])
    # Both programs take zero-based indices in their local input.
    left, right = (run(name, mask, profiles, 0, stop-lo, data=raw)
                   for name in ('two_centers', 'check_two_centers'))
    result = join(0, hits[lo:stop], pairs, tables, left, right)
    return summarize(lo, hits[lo:stop], result)


def check(full, workers):
    doc = json.loads((where/'two-centers.json').read_bytes())
    total = confirm(doc)
    prior = json.loads((where/'defects.json').read_bytes())
    text, tables = defects.supplied_masks(prior['masks'])
    path = defects.material(text)
    if not full:
        for sample in doc['examples']:
            short = [tuple(sample[0])]
            hit = [(0, *sample[1])]
            sample_text = sums(short, False)
            validate(short, tables, hit)
            item = run_range(0, 1, short, tables, hit, path, defects.material(sample_text))
            assert item == sample[2]
    else:
        base = ''.join(run('paired', p, 'exceptions') for p in sorted(powers))
        words = defects.normalize(base)
        assert words == defects.normalize(run('partitions', 'exceptions'))
        pairs = group(words)
        seq = sums(pairs)
        assert compact(pairs) == doc['pairs']
        variants, _ = defects.shapes(text, tables)
        assert digest(variants.encode()) == prior['shape']
        types, hits = extract(run('two_centers', path, defects.material(variants), data=seq),
                              run('check_two_centers', path, data=seq))
        assert types == doc['shapes'] and compact(hits) == doc['hits']
        validate(pairs, tables, hits)
        src = defects.material(seq)

        def work(entry):
            lo, n = entry[:2]
            assert run_range(lo, lo+n, pairs, tables, hits, path, src) == entry

        with ThreadPoolExecutor(workers) as ex:
            list(ex.map(work, doc['ranges']))
    print('Two centers', total, 'mode', 'full' if full else 'examples')


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--full', action='store_true')
    p.add_argument('--workers', type=int, default=1)
    args = p.parse_args()
    check(args.full, args.workers)
