"""Enumerate the orbit tables and compare full lists of affine slopes and signs."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import json

from runtime import where, digest, material, run


def trit_orbit():
    c = [6] * 37
    for i in range(36):
        c[pow(2, i, 37)] = i % 6
    return c


def correlations(x, y):
    assert len(x) == len(y) == 111 and sum(x) == sum(y) == 1
    for s in range(111):
        assert sum(x[i]*x[(i+s) % 111] + y[i]*y[(i+s) % 111] for i in range(111)) == 668*(s == 0)-6


def check_input(raw):
    orbit = trit_orbit()
    t = []
    for k, line in enumerate(raw.splitlines()):
        tag, *a = map(int, line.split())
        assert tag == k and len(a) == 42 and all(abs(x) in (1, 3) for x in a)
        rows = [a[7*i:7*i+7] for i in range(6)]
        assert [r[6] for r in rows] == [3, -1, -1, 1, 1, -1]
        assert sum(abs(x) == 1 for r in rows for x in r[:6]) == 27
        full = [[rows[b+i % 3][orbit[i % 37]] for i in range(111)] for b in (0, 3)]
        correlations(*full)
        assert [sum(z[i::3]) for z in full for i in range(3)] == [-9, -1, 11, -11, 1, 11]
        assert a not in t
        t.append(a)
    assert len(t) == 9
    return t


def sign_result(masks, bad):
    assert len(masks) == 18 and all(0 <= x < 2**37 for x in masks)
    x, y = ([1 - 2*((masks[b+i % 9] >> (i % 37)) & 1) for i in range(333)] for b in (0, 9))
    assert sum(x) == sum(y) == 1
    c = [sum(x[i]*x[(i+s) % 333] + y[i]*y[(i+s) % 333] for i in range(333)) for s in range(333)]
    assert c[0] == 666 and all(z == -2 for z in c[9::9])
    assert bad == sum(z != -2 for z in c[1:])
    print('Terminal signs', bad, masks, flush=True)
    return tuple(masks)


def profile_data(a, b):
    *x, last = a.splitlines()
    y = b.splitlines()
    assert last == 'patterns 18974 20'
    assert len(x) == len(set(x)) == len(y) == 18974 and sorted(x) == sorted(y)
    for line in x:
        f, *r = map(int, line.split())
        assert len(r) == 18 and 0 <= f < 9
        assert max(map(abs, r)) <= 21 and all(z % 2 for z in r)
        assert [sum(a[i::3]) for a in (r[:9], r[9:]) for i in range(3)] == [-9, -1, 11, -11, 1, 11]
        for h in range(5):
            assert sum(r[j]*r[9*(j//9)+(j+h) % 9] for j in range(18)) == 668*(h == 0)-74
    return digest(('\n'.join(sorted(x))+'\n').encode())


def equal_data(k, a, b):
    *x, s = a.splitlines()
    *y, v = b.splitlines()
    a1, i, n, m, candidate, size = s.split()
    b1, j, n1, m1, size1 = v.split()
    assert a1 == 'done' and b1 == 'even' and int(i) == int(j) == k
    assert int(n)*int(m) == int(n1)*int(m1) == 3**27
    assert int(candidate) >= int(size) == int(size1) == len(x) == len(y)
    assert len(set(x)) == len(x)
    rows = list(map(int, y))
    assert rows == sorted(map(int, x)) and rows[0] == 0 and rows[-1] < 3**27
    return dict(split=[int(n), int(m)], matches=int(candidate), count=len(x),
                digest=digest(('\n'.join(y)+'\n').encode()))


def even_result(k, lo, hi, a, b):
    *x, last = a.splitlines()
    *y, alt = b.splitlines()
    tag, *s = last.split()
    assert tag == 'done' and tuple(map(int, s[:3])) == (k, lo, hi)
    tag2, *t = alt.split()
    p = list(map(int, s[4:]))
    q = list(map(int, t))
    assert tag2 == 'results' and len(p) == 95 and len(q) == 149 and min(p+q) >= 0
    assert p[10] == 0 and p[:10] == q[:10] and p[11:] == q[65:]
    size, fit, systems, consistent, even, trials, signs, sym, inner, full = p[:10]
    assert size in (hi-lo, hi-lo-1) and size >= fit and systems >= consistent
    assert sum(q[10:65]) == sum(p[11:39]) == sum(p[39:67]) == consistent
    assert sum(p[67:]) == even and sum(t*3**j for j, t in enumerate(p[11:39])) == even
    assert sum(t*3**j for j, t in enumerate(p[67:])) == trials >= signs >= sym
    assert signs >= inner >= full and inner == len(x) == len(y)
    left, right = [], []
    for line in x:
        tag, g, r, index, bad, *w = line.split()
        assert tag == 'hit' and int(g) == k and lo <= int(r) < hi and 0 <= int(index) < 18974
        left.append(sign_result(list(map(int, w)), int(bad)))
    for line in y:
        tag, bad, *w = line.split()
        assert tag == 'reached'
        right.append(sign_result(list(map(int, w)), int(bad)))
    assert sorted(left) == sorted(right)
    return p


def add(rows):
    rows = list(rows)
    assert rows and len(set(map(len, rows))) == 1
    return list(map(sum, zip(*rows)))


def test_equal(k, src, data, limit=None):
    n = len(data.splitlines())-1
    f = material(data)
    rows = []
    for i in range(0, n if not limit else min(n, limit), 1000):
        j = min(i+1000, n, limit or n)
        a = run('lifts', k, i, j, f, data=src)
        b = run('check_lifts', k, 0, i, j, f, data=src)
        row = even_result(k, i, j, a, b)
        assert row[0] == sum(int(t) != 0 for t in data.splitlines()[i:j])
        rows.append(row)
    return add(rows)


def verify_equal(summary):
    tables = json.loads((where/'equal.json').read_bytes())['tables']
    assert len(summary) == len(tables) == 9
    for row, tab in zip(summary, tables):
        assert len(row) == 95 and all(type(x) is int and x >= 0 for x in row)
        assert row[0] == tab['count']-1 and row[8:11] == [0, 0, 0]
        assert sum(row[11:39]) == sum(row[39:67]) == row[3]
        assert sum(row[67:]) == row[4] == sum(q*3**i for i, q in enumerate(row[11:39]))
        assert row[5] == sum(q*3**i for i, q in enumerate(row[67:]))
    assert add(summary)[:11] == [175480, 102206, 2615498, 2532999, 38932695,
                                 1090157859, 2228865, 116399, 0, 0, 0]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--slopes', action='store_true', help='test all nine tables for equal slopes')
    ap.add_argument('--equal', action='store_true', help='test every nonzero equal slope on signs')
    ap.add_argument('--workers', type=int, default=1)
    args = ap.parse_args()
    expect = json.loads((where/'equal.json').read_bytes())
    summary = json.loads((where/'equal-lifts.json').read_bytes())
    verify_equal(summary)
    src = run('classify')
    assert check_input(src) == expect['profiles']
    assert profile_data(run('equal', -1), run('check_lifts', -1, 0, 0, 0, 'unused')) == expect['short']

    def one(k):
        data = run('equal', k, data=src)
        q = equal_data(k, data, run('check_equal', k, data=src))
        assert q == expect['tables'][k]
        print('Equal slopes', k, q['count'], flush=True)
        if args.equal:
            result = test_equal(k, src, data)
            assert result == summary[k]
            print('Sign lifts', k, result[:11], flush=True)
        elif not k:
            p = test_equal(k, src, data, 1000)
            assert p[:10] == [999, 586, 22206, 21631, 289287, 8103105, 10973, 253, 0, 0]
            print('First sign range', p[:10], flush=True)
        return q['count']

    with ThreadPoolExecutor(args.workers) as pool:
        total = sum(pool.map(one, range(9 if args.slopes or args.equal else 1)))
    assert total == (175489 if args.slopes or args.equal else 19167)


if __name__ == '__main__':
    main()
