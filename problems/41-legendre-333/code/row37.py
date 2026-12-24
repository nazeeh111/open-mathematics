"""Enumerate complementary 37-sign rows, retaining the independent signs and centers."""
from collections import Counter
from functools import lru_cache
from math import comb, gcd
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess

if not __debug__:
    raise SystemExit('Enable Python assertions.')

D = Path(__file__).resolve().parents[1]
E = D/'evidence'
COLLECTION = E/'row-pairs-37.txt'
LOG = E/'row-orbits-37.json'
XX = (12, 13, 16, 18)
PARAMETERS = ((18, 18, 17), (16, 13, 11), (13, 12, 8))
FULL = (680, 537, 209)
FIXED = (12, 12, 4)
LEVELS = ((650, 28, 1, 1), (518, 19, 0, 0), (200, 9, 0, 0))


def count(k):
    # Fixed centered supports under each decimation. Each nonidentity
    # element forces an additive sum of zero on its own orbits.
    n = comb(37, k)//37
    total = n
    for j in range(1, 36):
        orbits = gcd(j, 36)
        d = 36//orbits
        total += sum(comb(orbits, i//d) for i in (k-1, k) if i % d == 0)
    a, b = divmod(total, 36)
    assert b == 0
    return a, n


def check_cosines():
    from cosines import table
    # The original table covers all 333 angles. Only indices divisible by nine
    # are used for these smaller rows.
    assert list(map(int, (E/'cosines.txt').read_text().split())) == [25846028, *table()]
    code = (D/'code'/'check_row37_pairs.cpp').read_text()
    lower = tuple(map(int, re.search(r'low\[18\]=\{([^}]+)\}', code).group(1).split(',')))
    assert len(lower) == 18 and all(a > b+1 for a, b in zip(lower, lower[1:]))
    assert 10000 > lower[0]+1 > lower[-1] > -10000
    def poly(x):
        a, b = 1, 10000 + 2*x
        for i in range(17):
            a, b = b, 2*x*b-10000**2*a
        return b
    assert all(poly(x)*poly(x+1)<0 for x in lower)


@lru_cache(maxsize=10000)
def points(x):
    return tuple(i for i in range(37) if x >> i & 1)


def scale(x, d):
    return sum(1 << (d*i % 37) for i in points(x))


def canonical(t, pair):
    a, b = pair
    def transform(d):
        u, v = (min(scale(x, d), scale(x, -d)) for x in (a, b))
        return (v, u) if not t and u > v else (u, v)
    return min(transform(d) for d in range(1, 19))


def centered(x):
    return not (sum(points(x)) % 37)


def fixed(x):
    return scale(x, 10) == x


def moment(x, d):
    # Use only 1 <= d < 36.
    assert 1 <= d < 36
    return (-2*sum(pow(i, d, 37) for i in points(x))) % 37


def read():
    it = iter(COLLECTION.read_text().splitlines())
    out = []
    for i, n in enumerate(FULL):
        assert next(it) == f'catalogue {i} {n}'
        group = [tuple(map(int, next(it).split())) for _ in range(n)]
        assert sorted(set(group)) == group
        out.append(group)
    assert next(it, None) is None
    return out


def table_five(groups):
    # Negative supports in Table 5, pp. 22-23 of arXiv:0707.2173v4.
    # Use a bit at j for element j and index each catalogue from one.
    blocks = (
        ((0x130a9c5bf, 0x59531db7),
         (0x2702659bf, 0x50b5d452f),
         (0x991e52df, 0x28351a777),
         (0x211e9ab2f, 0x1644d0ef7)),
        ((0x20985a99f, 0x100b46517),
         (0xc24e629f, 0x44150adb),
         (0x10a96591f, 0x405318bb),
         (0x1239514b7, 0x860b937)),
        ((0x4411961f, 0x432212d5),
         (0x2225839d, 0x14148967)),
    )
    positions = ((37,679,104,680), (295,47,34,511), (8,42))
    def center(x):
        v = -sum(points(x))*pow(x.bit_count(),-1,37)
        return sum(1<<((i+v)%37) for i in points(x))
    a, b = (set(points(x)) for x in blocks[0][1])
    initial = [a, b]
    assert 34 in b and 33 not in b
    def counts(pair):
        return Counter((i-j)%37 for u in pair for i in u for j in u if i!=j)
    good = Counter({i:17 for i in range(1,37)})
    assert counts(initial)[1]==16
    moves = []
    for r,u in enumerate(initial):
        for i in sorted(u):
            for j in sorted(set(range(37))-u):
                trial = initial.copy()
                trial[r] = (u-{i}) | {j}
                if counts(trial)==good:
                    moves.append((r,i,j))
    assert moves==[(1,34,33)]
    x, y = groups[0][678]
    assert a=={(5*i+32)%37 for i in points(x)}
    assert (b-{34})|{33}=={(5*i+34)%37 for i in points(y)}
    for t, pairs in enumerate(blocks):
        for j, (p,q) in enumerate(pairs):
            if (t,j)==(0,1):
                q ^= 3<<33
            assert canonical(t,(center(p),center(q)))==groups[t][positions[t][j]-1]


def verify():
    check_cosines()
    log = json.loads(LOG.read_bytes())
    assert set(log) == {'blocks', 'control'}
    counts = []
    for k, r in zip(XX, log['control'], strict=True):
        assert r[0] == k and 0 < r[3] <= r[1] and tuple(r[1:3]) == count(k)
    assert len(log['blocks']) == 32
    for i, row in enumerate(log['blocks']):
        assert len(row) == 15 and row[:2] == [64*i, 64*(i+1)]
        assert all(type(x) is int and x >= 0 for x in row)
        assert all(row[j+2] <= row[j] <= row[j+1] <= 36*row[j] for j in range(3, 15, 3))
    for j, k in enumerate(XX):
        c = [sum(row[3+3*j+t] for row in log['blocks']) for t in range(3)]
        assert tuple(c[:2]) == count(k) and c[2] <= log['control'][j][3]
        counts.append(c[0])
    groups = read()
    table_five(groups)
    for t, group in enumerate(groups):
        u, v, target = PARAMETERS[t]
        jumps = Counter()
        short = []
        for a, b in group:
            assert (a.bit_count(), b.bit_count()) == (u, v)
            assert 0 < a < 2**37 and 0 < b < 2**37 and centered(a) and centered(b)
            assert canonical(t, (a, b)) == (a, b)
            diffs = Counter((i-j) % 37 for x in (a, b) for i in points(x) for j in points(x))
            assert diffs[0] == u+v and all(diffs[i] == target for i in range(1, 37))
            jumps[next(d for d in range(2, 36) if moment(a, d) or moment(b, d))] += 1
            if not any(moment(x, d) for x in (a, b) for d in (2, 4)):
                short.append((a, b))
        assert tuple(jumps[d] for d in (2, 3, 9, 18)) == LEVELS[t]
        assert len(short) == (16, 12, 4)[t]
        assert sum(fixed(a) and fixed(b) for a, b in short) == FIXED[t]
    print('Centered row orbits', counts, 'paired classes', FULL)


def replay(cache):
    from replay import digest
    verify()
    log = json.loads(LOG.read_bytes())
    exe = cache.compile('row37_orbits')
    folder = cache.folder / ('row37-'+digest(exe)[:20])
    folder.mkdir(exist_ok=True)
    table = (E/'cosines.txt').read_bytes()
    files = []
    for row in log['blocks']:
        a, b = row[:2]
        want = ('block '+' '.join(map(str, row))+'\n').encode()
        source = table + f'\n{a} {b}\n'.encode()
        stamp = hashlib.sha256(source+want).hexdigest()
        f = folder/f'{a}.dat'
        mark = folder/f'{a}.sha256'
        if not (mark.exists() and f.exists() and mark.read_text() == stamp+digest(f)):
            temp = f.with_suffix('.part')
            cmd = [exe, temp]
            record = subprocess.run(cmd, input=source, capture_output=True, check=True)
            assert record.stdout == want and temp.stat().st_size == 5*sum(row[5::3])
            temp.replace(f)
            mark.write_text(stamp+digest(f))
        files.append(f)
    data = COLLECTION.read_bytes()
    cache.job('row37-pairs', [cache.compile('row37_pairs'), folder], sources=files,
              out=data, err=None)
    out = cache.job('check-row37-pairs', [cache.compile('check_row37_pairs')], out=data, err=None)
    lines = (out.parent/'err').read_text().splitlines()
    assert [list(map(int, line.split())) for line in lines[:4]] == log['control']
    print('Both complete row catalogues match.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache', type=Path, help='rerun both exhaustive methods in this directory')
    arg = p.parse_args()
    if arg.cache is None:
        verify()
    else:
        from replay import Replay
        replay(Replay(arg.cache))
