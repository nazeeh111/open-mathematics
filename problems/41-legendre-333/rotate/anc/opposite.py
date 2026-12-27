"""Compare complete slope lists and check the associated signs at length 333."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import json

from phase import check_input, sign_result, add, profile_data
from runtime import digest, material, run, where


def word(a, b):
    assert min(a, b) >= 0 and a & b == 0 and a | b < 2**27
    return a, b


def unfold(x, y, u, v):
    word(x, y)
    word(u, v)
    assert x | y
    for a, b in ((x, y), (y, x)):
        yield a, b, u, v
        if u | v:
            yield a, b, v, u


def primary(k, text, extra):
    *items, last = text.splitlines()
    tag, *data = last.split()
    i, degree, count, trials, odd, mixed, size, *dims = map(int, data)
    assert tag == 'done' and i == k and degree == 15 and 2*count+1 == 3**degree
    assert len(dims) == 28 and sum(dims) == count
    if extra:
        assert not odd
    else:
        assert sum(x*(1+3**j)//2 for j, x in enumerate(dims)) == trials
    points = set()
    pure = 0
    for line in items:
        tag, i, *s = line.split()
        assert tag == 'slope' and int(i) == k and len(s) == 4
        x, y, u, v = map(int, s)
        assert ((x | y) & (u | v)).bit_count() == extra
        pure += not (u | v)
        for t in unfold(x, y, u, v):
            assert t not in points
            points.add(t)
    assert pure == odd and odd+mixed == len(items) and 2*odd+4*mixed == size == len(points)
    return points, list(map(int, data))


def slope_summary(k, ordinary, single, other):
    *items, last = other.splitlines()
    tag, *tail = last.split()
    i, count, m0, m1, n0, n1, *dims = map(int, tail)
    assert tag == 'odd' and i == k and len(dims) == 28
    sets = [set(), set()]
    for line in items:
        bit, x, y, u, v = map(int, line.split())
        word(x, y)
        word(u, v)
        assert (x | y) & -(x | y) & x
        assert bit in (0, 1) and ((x | y) & (u | v)).bit_count() == bit
        sets[bit].update(((x, y, u, v), (y, x, v, u)))
    assert len(items) == n0+n1 and list(map(len, sets)) == [2*n0, 2*n1]
    stats = []
    for bit, data in enumerate((ordinary, single)):
        points, a = primary(k, data, bit)
        assert a[2] == count and a[7:] == dims and points == sets[bit]
        assert (2*a[3] == m1 if bit else 2*a[3]-count == m0)
        compact = json.dumps(sorted(points), separators=(',', ':')).encode()
        stats.append([a[3], a[4], a[5], len(points), digest(compact)])
    return [*stats, dims]


def read_first(k, text, lo, hi):
    *hits, last = text.splitlines()
    tag, i, *r = last.split()
    assert tag == 'done' and int(i) == k and len(r) == 65
    n, fit, systems, passed, trials, wide, signs, inner, ok, reserved, *h = map(int, r)
    assert wide == reserved == 0 and n == hi-lo
    assert n >= fit and systems >= passed == sum(h) and trials == sum(t*3**j for j, t in enumerate(h))
    assert trials >= signs >= inner >= ok and inner == len(hits)
    reached = []
    for item in hits:
        t, i, j, index, bad, *masks = item.split()
        assert t == 'hit' and int(i) == k and lo <= int(j) < hi and 0 <= int(index) < 18974
        reached.append(sign_result(list(map(int, masks)), int(bad)))
    return [n, fit, systems, passed, trials, signs, inner, ok, *h], reached


def read_second(text, lo, hi):
    *hits, last = text.splitlines()
    tag, *r = last.split()
    assert tag == 'results' and len(r) == 149
    n, fit, systems, passed, even, trials, signs, plain, inner, ok, *z = map(int, r)
    h = z[:55]
    assert not even and not any(z[55:]) and n == hi-lo and signs >= plain
    assert n >= fit and systems >= passed == sum(h) and trials == sum(t*3**j for j, t in enumerate(h))
    assert trials >= signs >= inner >= ok and inner == len(hits)
    reached = []
    for item in hits:
        t, bad, *masks = item.split()
        assert t == 'reached'
        reached.append(sign_result(list(map(int, masks)), int(bad)))
    return [n, fit, systems, passed, trials, signs, inner, ok, *h], reached


def same(one, two):
    assert all(one) and all(two)
    a, b = (add(q for q, v in data) for data in (one, two))
    assert a == b
    x, y = (sorted(w for q, v in data for w in v) for data in (one, two))
    assert x == y and len(x) == a[6]
    return a


def compare(k, src, first, second, extra, count):
    one, two = [], []
    step = 48 if extra else 12
    for i in range(0, count, step):
        j = min(i+step, count)
        text = run('opposite_lifts', k, i, j, material(first), extra, data=src)
        one.append(read_first(k, text, i, j))
    for i in range(0, count, 64):
        j = min(i+64, count)
        text = run('check_lifts', k, 1+extra, i, j, material(second), data=src)
        two.append(read_second(text, i, j))
    return same(one, two)


def check_report(doc):
    stats = doc['slopes']
    assert len(stats) == 9 and [sum(q[i][3] for q in stats) for i in (0, 1)] == [1322, 11264]
    for a, b, dims in stats:
        assert len(dims) == 28 and sum(dims) == (3**15-1)//2
        for v in (a, b):
            assert len(v) == 5 and 2*v[1]+4*v[2] == v[3] and len(v[4]) == 64
        assert not b[1] and a[0] == sum(x*((1+3**j)//2) for j, x in enumerate(dims))
    for mode, key in enumerate(('opposite', 'single')):
        assert len(doc[key]) == 9
        for k, q in enumerate(doc[key]):
            assert len(q) == 63 and min(q) == 0 and q[0] == stats[k][mode][3]
            assert q[6:8] == [0, 0] and q[3] == sum(q[8:])
            assert q[4] == sum(x*3**j for j, x in enumerate(q[8:]))
    assert add(doc['opposite'])[:8] == [1322, 612, 12152, 9692, 4082175468, 11109082, 0, 0]
    assert add(doc['single'])[:8] == [11264, 3716, 40004, 40004, 17776347156, 74739742, 0, 0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--all-tables', action='store_true', help='test all slope lists')
    parser.add_argument('--lifts', action='store_true', help='test the opposite-slope sign lifts too')
    parser.add_argument('--single', action='store_true', help='lift slopes with one unmatched rotation')
    parser.add_argument('--workers', type=int, default=1)
    args = parser.parse_args()
    expected = json.loads((where/'opposite.json').read_bytes())
    check_report(expected)
    common = json.loads((where/'equal.json').read_bytes())
    src = run('classify')
    assert check_input(src) == common['profiles']
    assert profile_data(run('equal', -1), run('check_lifts', -1, 0, 0, 0, 'unused')) == common['short']

    def check(k):
        a = run('opposite', k, 0, data=src)
        b = run('opposite', k, 1, data=src)
        c = run('check_opposite', k, 1, data=src)
        s = slope_summary(k, a, b, c)
        assert s == expected['slopes'][k]
        print('Checked all slopes with odd part', k, s[0][3], s[1][3], flush=True)
        if args.lifts:
            z = compare(k, src, a, c, 0, s[0][3])
            assert z == expected['opposite'][k]
            print('Checked opposite lifts', k, z[:8], flush=True)
        if args.single:
            z = compare(k, src, b, c, 1, s[1][3])
            assert z == expected['single'][k]
            print('Checked single exceptions', k, z[:8], flush=True)

    with ThreadPoolExecutor(args.workers) as ex:
        list(ex.map(check, range(9) if args.all_tables or args.lifts or args.single else (1,)))


if __name__ == '__main__':
    main()
