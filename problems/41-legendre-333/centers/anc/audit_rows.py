"""Counts, sign witnesses and two independent length-nine searches."""
from collections import Counter
from itertools import product
from math import comb, gcd
from pathlib import Path
import argparse
import json

import rows
from runtime import run, where

powers = (16, 64, 76, 112, 172, 256, 268, 304)


def read(data):
    for l in data.splitlines():
        v = l.split()
        if v:
            yield v[0], list(map(int, v[1:]))


def necklaces(data):
    records = {}
    for key, arr in read(data):
        w, t, *a = arr
        if key == 'example':
            r, word = a
            assert word.bit_count() == w and 0 < word <= rows.FULL
            ac = rows.ac([1 - 2 * (word >> j & 1) for j in range(37)])
            assert gcd(*(ac[i] - ac[(10 if t == 3 else 6) * i % 37]
                         for i in range(37))) == 4 * r
            continue
        assert key == 'count' and (w, t) not in records
        n, fixed, *hist = a
        assert n * 37 == comb(37, w) and sum(hist) == n
        assert 0 <= fixed <= hist[0] and len(hist) == 19
        if t == 3:
            assert fixed == hist[0]
        records[w, t] = a
    assert set(records) == set(product(range(1, 19), (3, 4)))
    for h, values in [(3, [4095, 4095, 1856830500, 442080, 6300, 180]),
                      (4, [511, 3239, 1853570424, 3610560, 91264, 6420, 1032, 216])]:
        a = [records[w, h] for w in range(1, 19)]
        total = list(map(sum, zip(*a)))
        assert total == [1857283155] + values + [0] * (20 - len(values))
    return [records[k] for k in sorted(records)]


def field_check(raw):
    d = {}
    for tag, a in read(raw):
        if tag == 'gcd':
            h, g, n = a
            assert (h, g) not in d
            d[h, g] = n
        elif tag == 'partial':
            w, *v = a
            x = [1 - 2 * (w >> i & 1) for i in range(37)]
            c = rows.ac(x)
            assert v == [(37 - z) // 4 for z in c[1:19]]
            assert gcd(*(c[i] - c[10*i % 37] for i in range(37))) == 16
    assert d == {(10, 0): 4095, (10, 2): 442080, (10, 4): 180,
                 (6, 0): 3239, (6, 2): 3610560, (6, 4): 6420, (6, 6): 216}


def signature(word, c):
    return [sum(x * word[(i+s) % 9] * (c[(i+s) % 9] - c[i])**e
                for i, x in enumerate(word)) % 37 for e in (1, 2) for s in range(1, 5)]


def canonical(v, second):
    i, j, d, *w = v
    x, y = tuple(w[:9]), tuple(w[9:])
    assert 0 < i < 256 and 0 < j < 256 and 1 <= d < 37 and len(y) == 9
    assert sum(x) == sum(y) == 1 and all(t % 2 for t in w)
    assert [a+b for a, b in zip(rows.ac(x), rows.ac(y))] == [594] + [-74] * 8
    assert any(t % 3 == 0 for t in w)
    k = 0 if second else 1
    u = [i >> ((r-k) % 9) & 1 for r in range(9)]
    z = [d * (j >> ((r-k) % 9) & 1) for r in range(9)]
    assert all((a + b) % 37 == 0 for a, b in zip(signature(x, u), signature(y, z)))

    # A reversal of the r-index alone here also reverses the field coordinate.
    def which(a, b, q, e, l):
        t = [(l + e * q * r) % 9 for r in range(9)]
        return tuple(a[i] for i in t), tuple((e * (b[i] - b[l])) % 37 for i in t)

    versions = []
    for q in (1, 2, 4):
        args = list(product((1, -1), range(9)))
        for (a, b), (p, t) in product([which(x, u, q, *s) for s in args],
                                     [which(y, z, q, *s) for s in args]):
            scale = pow(next(h for h in b + t if h), -1, 37)
            versions.append(a + p + tuple(r * scale % 37 for r in b + t))
    return min(versions)


def compare(a, b):
    left, right = [], []
    m = {}
    for key, v in read(a):
        if key == 'hit':
            left.append(canonical(v, False))
            continue
        assert key == 'total'
        p, t, c, h = v
        assert p not in m and h == (2 if p == 256 else 0)
        m[p] = (t, c)
    assert set(m) == set(powers)
    assert tuple(map(sum, zip(*m.values()))) == (1208755, 402977)
    for key, v in read(b):
        if key == 'pair':
            right.append(canonical(v, True))
        elif key == 'three':
            assert v == [1082]
        elif key == 'four':
            assert v[::2] == [0, 272, 10075, 56718, 131576, 138449, 56028, 9476, 383, 0]
            assert not any(v[1::2]) and sum(v) == 402977
        else:
            assert m.pop(int(key)) == tuple(v[-2:])
    assert not m and len(left) == len(set(left)) == 2 and sorted(left) == sorted(right)
    return sorted(left)


def verify(exhaust=False):
    data = json.loads((where / 'rows.json').read_bytes())
    old = necklaces(data['necklaces'])
    compare(data['paired'], data['partitions'])
    rows.field()
    rows.profiles()
    if exhaust:
        field_check(run('field'))
        new = necklaces(''.join(run('necklaces', i) for i in range(1, 19)))
        assert old == new
        a = ''.join(run('paired', p) for p in powers)
        b = run('partitions')
        assert sorted(a.splitlines()) == sorted(data['paired'].splitlines())
        assert sorted(b.splitlines()) == sorted(data['partitions'].splitlines())
        compare(a, b)
    print('row checks passed', 'with complete replay' if exhaust else 'with recorded counts')


if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('--full', action='store_true')
    verify(cli.parse_args().full)
