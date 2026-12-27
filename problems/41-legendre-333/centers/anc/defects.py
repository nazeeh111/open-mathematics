"""Replay the extension from exact order-three row symmetry to modulus 16."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from math import comb, factorial, gcd, prod
from pathlib import Path
import argparse
import json
import struct
import tempfile

from audit_rows import powers, read, field_check
from rows import ac, field
from runtime import cache, where, digest, run


def material(text):
    raw = text.encode()
    path = cache / ('input-' + digest(raw))
    if not path.exists():
        with tempfile.NamedTemporaryFile(dir=cache, delete=False) as f:
            f.write(raw)
        Path(f.name).replace(path)
    assert path.read_bytes() == raw
    return str(path)


def supplied_masks(masks):
    assert len(masks) == len(set(masks)) == 180
    lines, sets = [], {}
    for w in masks:
        assert 0 < w < 2**37 and w.bit_count() in (14, 18)
        x = [1-2*((w >> j) & 1) for j in range(37)]
        assert sum(j*u for j, u in enumerate(x)) % 37 == 0
        c = ac(x)
        v = [c[10*j % 37] - t for j, t in enumerate(c)]
        assert gcd(*v) == 16 and max(map(abs, v)) == 16
        k = tuple(z//16 for z in v[1:19])
        sets.setdefault(k, []).append(w)
        values = [(37-t)//4 for t in c[1:19]]
        lines.append('partial ' + ' '.join(map(str, [w, *values])) + '\n')
    assert Counter(map(len, sets.values())) == {2: 54, 4: 18}
    assert Counter(37 - 2*w.bit_count() for w in masks) == {1: 108, 9: 72}
    for g in sets.values():
        assert len(set(w.bit_count() for w in g)) == 1
    return ''.join(lines), sets


def shapes(text, sets):
    first = run('cancel', data=text)
    second = run('check_cancel', material(text))
    a = [s for s in first.splitlines() if s.startswith('shape ')]
    b = [s for s in second.splitlines() if s.startswith('shape ')]
    assert a == b and len(a) == len(set(a)) == 2059
    keys = list(sets)
    # No single defect vanishes and no two defects are negatives.
    assert all(any(k) and tuple(-v for v in k) not in sets for k in keys)
    def permute(v, h):
        def coord(j):
            t = (j*h) % 37
            return v[min(t, 37-t)-1]
        return tuple(coord(j) for j in range(1, 19))
    moves = [[keys.index(permute(v, 2**i)) for v in keys] for i in range(18)]
    assert all(len(set(o)) == 18 for o in zip(*moves))
    n = Counter()
    counts = {}
    for tag, (k, w, stabilizer, *v) in read('\n'.join(a)):
        assert tag == 'shape' and v == sorted(v) and len(v) == k
        assert all(0 <= i < 72 for i in v) and 3 <= k <= 9
        assert not any(map(sum, zip(*(keys[i] for i in v))))
        assert w == sum(sets[keys[i]][0].bit_count() == 14 for i in v)
        images = [sorted(p[i] for i in v) for p in moves]
        assert v == min(images) and stabilizer == images.count(v)
        n[k] += 18//stabilizer
        mul = prod(factorial(s) for s in Counter(v).values()) * stabilizer
        orders, rem = divmod(factorial(w)*factorial(k-w), mul)
        assert not rem
        count = orders * prod(len(sets[keys[i]]) for i in v)
        counts.setdefault((k, w), []).append([orders, count])
    assert [n[t] for t in range(1, 10)] == [0, 0, 24, 18, 54, 489, 1314, 5166, 24038]
    return ''.join(s+'\n' for s in a), counts


def normalize(s):
    a = {}
    for tag, (b, *w) in read(s):
        assert tag == 'word' and b in (0, 1) and len(w) == 9 and sum(w) == 1
        assert all(t % 2 and (t % 3 or abs(t) == 9) and abs(t) <= 19 for t in w)
        k = min(tuple(w[(i*u+h) % 9] for i in range(9))
                for u in (1, 2, 4, 5, 7, 8) for h in range(9))
        assert k not in a
        a[k] = b
    assert len(a) == 22853 and sum(a.values()) == 4068
    return a


def census(words):
    return Counter((sum(abs(t) == 1 for t in v), sum(abs(t) == 9 for t in v))
                   for tag, (b, *v) in read(words))


def select(words, k, w):
    return [v for tag, (b, *v) in read(words)
            if sum(abs(t) == 1 for t in v) >= k-w and sum(abs(t) == 9 for t in v) == w]


def check_jobs(records, sizes, counts):
    lengths = {(k, w): sum(n for (a, b), n in sizes.items() if a >= k-w and w == b)
               for k, w in counts}
    areas = Counter()
    rectangles = {}
    totals = Counter()
    for key, profile_count, nums, fingerprint in records:
        k, w, x, y, l, r = key
        s = (k, w)
        assert 0 <= x < y <= lengths[s] == profile_count
        assert 0 <= l < r <= len(counts[s])
        for i, j, a, b in rectangles.setdefault(s, []):
            assert i >= y or j <= x or a >= r or b <= l
        rectangles[s].append((x, y, l, r))
        areas[s] += (r-l)*(y-x)
        assert len(nums) == 7 and min(nums) >= 0
        assert len(bytes.fromhex(fingerprint)) == 32
        orders, raw, centers, aligned, passed, six, signs = nums
        assert orders <= raw and aligned <= centers and six <= signs
        totals.update(dict(enumerate(nums)))
    assert areas == {s: v*len(counts[s]) for s, v in lengths.items() if v}
    for k, w in areas:
        n = sum(comb(a, k-w)*v for (a, b), v in sizes.items() if b == w)
        for j in (0, 1):
            full = sum(t[j] for t in counts[k, w])*n
            assert full == sum(a[j] for key, _, a, _ in records if key[:2] == [k, w])
    assert len(records) == 94
    values = [totals[j] for j in range(7)]
    assert values == [24098366, 374258698912, 12991760, 924, 262418, 8164467, 46826840]
    return values


@lru_cache(None)
def reflect(v):
    if v < 37:
        return (-v) % 37
    return 37+sum(((v-37) >> j & 1) << (-j % 37) for j in range(37))


def canonical(v):
    i, *u = v
    assert len(u) == 18 and u[0] == 0 and min(u) >= 0 and max(u[:9]) < 37
    if next((t for t in u[:9] if t), 0) > 18:
        u = [reflect(z) for z in u]
    return struct.pack('<H9B9Q', i, *u)


def intermediate(text, key, length, size, other=False):
    k, w, x, y, l, r = key
    lines = text.splitlines()
    assert lines[-1].split() == ['done']+list(map(str, [*key, length] +
                                                     ([] if other else [y-x]) + [size]))
    cases, statistics, encoded = [], [], []
    pos = x
    for tag, t in read('\n'.join(lines[:-1])):
        assert t[0] == pos < y
        if tag == ('item' if other else 'candidate'):
            encoded.append(canonical(t))
            cases.append(t)
        else:
            assert tag == ('total' if other else 'count')
            z = t[1:]
            assert min(z) >= 0
            if other:
                assert len(z) == 6
                statistics.append(z[:4]+[z[5]])
            else:
                assert len(z) == 18 and not z[8] and sum(z[9:]) == z[5]
                statistics.append(z[1:5]+[z[7]])
            pos += 1
    assert pos == y
    encoded.sort()
    assert all(x < y for x, y in zip(encoded, encoded[1:]))
    assert len(encoded) == sum(q[4] for q in statistics)
    return statistics, encoded, cases


def entry(key, length, size, first, second, ends):
    a, canon, _ = intermediate(first, key, length, size)
    b, other, _ = intermediate(second, key, length, size, True)
    assert a == b and canon == other
    return [key, length, [*map(sum, zip(*a)), *ends], digest(b''.join(canon))]


def finish(inputs):
    text = ''.join('case ' + ' '.join(map(str, t)) + '\n' for t in inputs)
    lines = list(read(run('finish', data=text)))
    assert all(tag == 'rank' for tag, t in lines[:-1])
    tag, (count, empty, linear, six, tested, found) = lines[-1]
    assert tag == 'result' and count == len(inputs) and found == 0
    assert sum(t[-1] for _, t in lines[:-1]) + empty == count
    assert linear <= count
    assert list(read(run('check_finish', data=text))) == [
        ('checked', [count, six, tested, 0])]
    return [six, tested]


def recheck(record, selected, size, paths):
    key, length, nums, h = record
    y = key[3]
    assert y <= len(selected) <= length
    # The programs number rows only after filtering on the numbers of ones and nines.
    text = ''.join('word 0 ' + ' '.join(map(str, v)) + '\n' for v in selected)
    first = run('orient', *key, *paths, data=text)
    second = run('check_orient', *key, *paths, data=text)
    rows = [v for tag, v in read(first) if tag == 'candidate']
    tests = [selected[i]+t for i, *t in rows]
    z = entry(key, len(selected), size, first, second, finish(tests))
    assert z[2:] == [nums, h]


def control():
    # Fix complete centered masks in the input so the symmetry test
    # must find the known invariant word, including the proper shift of each bit.
    from rows import expand, mask
    x = [mask(expand(t)) for t in (1, 3, 5, 7, 8, 10, 42, 305, 789)]
    pick = [37-2*v.bit_count() for v in x] + [0]*9 + [v+37 for v in x]
    text = 'case ' + ' '.join(map(str, pick)) + '\n'
    for name in ('finish', 'check_finish'):
        got = list(read(run(name, data=text)))
        assert got[0] == ('word', x) and got[-1][1][-3:] == [1, 1, 1]


def verify(full=False, smoke=False, workers=1):
    d = json.loads((where/'defects.json').read_text())
    text, sets = supplied_masks(d['masks'])
    sizes = {(a, b): c for a, b, c in d['sizes']}
    assert sum(sizes.values()) == 22853 and all(v > 0 for v in sizes.values())
    records = d['ranges']
    if full:
        field_text = run('field')
        field_check(field_text)
        assert d['masks'] == [r[0] for tag, r in read(field_text) if tag == 'partial']
        assert field() == set(d['masks'])
        words = ''.join(run('paired', p, 'exceptions') for p in sorted(powers, key=str))
        assert normalize(words) == normalize(run('partitions', 'exceptions'))
        assert census(words) == sizes
    if full or smoke:
        control()
        shape, counts = shapes(text, sets)
        assert digest(shape.encode()) == d['shape']
        paths = material(text), material(shape)
    else:
        counts = {(k, w): items for k, w, items in d['types']}
    assert [[k, w, items] for (k, w), items in sorted(counts.items())] == d['types']
    total = check_jobs(records, sizes, counts)
    if full:
        def task(group):
            k, w = group
            v = select(words, k, w)
            for rec in records:
                if rec[0][:2] == [k, w]:
                    assert len(v) == rec[1]
                    recheck(rec, v, len(counts[k, w]), paths)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            list(pool.map(task, sorted({tuple(r[0][:2]) for r in records})))
    elif smoke:
        r = records[0]
        assert r[0] == [3, 0, 0, 35, 0, 2] and len(d['first']) == 35
        recheck(r, d['first'], len(counts[3, 0]), paths)
        assert finish(d['trial']) == d['sample'] and d['sample'][1] > 0
    print('defect checks', total)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--full', action='store_true')
    p.add_argument('--smoke', action='store_true')
    p.add_argument('--workers', type=int, default=1)
    args = p.parse_args()
    verify(args.full, args.smoke, args.workers)
