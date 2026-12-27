"""The complete lists for the two restrictions on numbers of row centers."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import argparse
import json

from audit_rows import read, signature
from rows import SUMS
from runtime import digest, where, run


def colors(v):
    return len(set(v[:9])), len(set(v[9:]))


def scale(v):
    u = pow(next((x for x in v if x), 1), -1, 37)
    return bytes(x * u % 37 for x in v)


def check(k, v, side=None):
    assert len(v) == 18 and max(v) < 37 and v[0] == v[9] == 0
    if side is None:
        assert max(colors(v)) <= 4
    else:
        assert side in (0, 1) and colors(v)[side] <= 3
    order = v if not side else v[9:] + v[:9]
    assert scale(order) == order
    u, w = SUMS[k]
    a, b = signature(u, v[:9]), signature(w, v[9:])
    assert all((x+y) % 37 == 0 for x, y in zip(a, b))


def describe(data):
    assert len(set(data)) == len(data)
    c = Counter(map(colors, data))
    return [len(data), digest(b''.join(sorted(data))),
            [[i, j, n] for (i, j), n in sorted(c.items())]]


def four(k):
    a, b = [], []
    for name, (j, n, *v) in read(run('four', k)):
        assert name == 'center' and k == j
        assert n == sum(len(set(v[i:i+7:3])) > 1 for i in (0, 1, 2, 9, 10, 11))
        a.append(bytes(v))
    *rows, end = read(run('check_four', k, 0, 1))
    assert end == ('counts', [k, 1 + 36 * 9352430, len(a)])
    for name, (j, *v) in rows:
        assert name == 'pair' and k == j
        b.append(bytes(v))
    assert sorted(a) == sorted(b)
    return sorted(a)


def three(job):
    k, s, start, end, second = job
    name = 'check_three' if second else 'three'
    *lines, final = read(run(name, k, s, start, end))
    out = []
    hist = [0] * 9
    for tag, v in lines:
        if second:
            assert tag == 'row'
        else:
            assert tag == 'case' and v[:2] == [k, s]
            v = v[2:]
        i, *z = v
        assert start <= i < end
        out.append(bytes(z))
        hist[colors(z)[1-s]-1] += 1
    assert final == ('done', [k, s, start, end, len(out)] + ([] if second else hist))
    return out


def batches(k, s, second):
    first, step = (2048, 2048) if second else (256, 1024)
    yield k, s, 0, first, second
    for i in range(first, 106131, step):
        yield k, s, i, min(i + step, 106131), second


def enumerate_three(k, s, ref, small, workers):
    words = []
    for second in (False, True):
        jobs = list(batches(k, s, second))
        if small:
            jobs = jobs[:1]
        out = []
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for i, part in enumerate(pool.map(three, jobs)):
                if i == 0:
                    assert describe(part) == ref['sample'][int(second)]
                out.extend(part)
        if not small:
            assert describe(out) == ref['all']
        if not second:
            words = sorted(out)
        elif not small:
            assert sorted(out) == words
        else:
            for v in out:
                check(k, v, s)
    return words


def get_four(ref, full):
    data = {}
    for k, x in enumerate(ref['four']):
        v = list(map(bytes, x))
        assert len(v) == (877, 914)[k] and v == sorted(set(v)) and v[0] == bytes(18)
        for t in v:
            check(k, t)
        if full:
            assert four(k) == v
        data[k] = v
    assert set(data) == {0, 1}
    return data


def validate_three(k, s, x, all_four, small):
    for v in x:
        check(k, v, s)
    embedded = {scale(v) for v in x if max(colors(v)) <= 4}
    sub = {v for v in all_four if colors(v)[s] <= 3}
    assert embedded <= sub
    if not small:
        assert embedded == sub
    return [v for v in x if max(colors(v)) > 4]


def catalog(full=False, smoke=False, workers=1):
    ref = json.loads((where / 'locations.json').read_bytes())
    f = get_four(ref, full)
    assert len(ref['three']) == 4
    yield from ((k, None, f[k][1:]) for k in range(2))
    count = 0
    for k, s in product(range(2), repeat=2):
        r = ref['three'][2*k+s]
        n, h, table = r['all']
        assert n == (106299, 105783, 105891, 105525)[2*k+s]
        assert len(bytes.fromhex(h)) == 32 and sum(t[2] for t in table) == n
        assert all(1 <= i <= 9 and 1 <= j <= 9 and (i, j)[s] <= 3 and u > 0
                   for i, j, u in table)
        overlap = Counter(colors(v) for v in f[k] if colors(v)[s] <= 3)
        assert overlap == {(i, j): u for i, j, u in table if max(i, j) <= 4}
        count += n - sum(overlap.values())
        if full or smoke:
            w = enumerate_three(k, s, r, not full, workers)
            new = validate_three(k, s, w, f[k], not full)
            yield k, s, new
    assert count == 423450


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--full', action='store_true')
    p.add_argument('--smoke', action='store_true')
    p.add_argument('--workers', type=int, default=1)
    a = p.parse_args()
    for k, s, v in catalog(a.full, a.smoke, a.workers):
        print('centers', k, s, len(v), flush=True)
