"""Nonternary cases at power-of-two norms up to 16."""
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
from subprocess import run
import os

ROOT = Path(__file__).resolve().parent
REC = ROOT/'records'/'weighted'
# Both prior enumerators take the site and magnitude counts as arguments.
# Only widen the list of admitted targets in copies in a temporary directory.
GUARDS = {
    'first': ('if(p!=5&&p!=13&&p!=17)return 1;', 'if(p!=8&&p!=16)return 1;'),
    'second': ('insist(p==5||p==13||p==17);', 'insist(p==8||p==16);')
}


def budgets():
    for norm in (8, 16):
        for a, b in product(range(5), range(2)):
            ones = norm-4*a-9*b
            n = ones+a+b
            if ones >= 0 and n >= 4 and a+b and ones+b:
                yield n, a, b


def replay(base):
    for name, (old, new) in GUARDS.items():
        src = (ROOT.parent/'triple'/(name+'.cpp')).read_text()
        assert src.count(old) == 1
        out = base/name
        cpp = out.with_suffix('.cpp')
        cpp.write_text(src.replace(old, new))
        run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', '-Wall', '-Wextra',
             str(cpp), '-o', str(out)], check=True)
        for budget in budgets():
            args = list(map(str, budget))
            data = run([out, *args], check=True, stdout=-1).stdout
            assert data == (REC/('-'.join(args)+'.'+name)).read_bytes()


def key(rows):
    def oriented(w, flip, alt):
        t = w[::-1] if flip else w
        s = 1 if t[0] > 0 else -1
        return tuple(x*s*(-1 if alt and i%2 else 1) for i, x in enumerate(t))
    x, y = rows
    return min(tuple(sorted((oriented(x, r, a), oriented(y, s, a))))
               for r, s, a in product((0, 1), repeat=3))


def aligned(x, y):
    def trim(v):
        u = [i for i, a in enumerate(v) if a%2]
        assert u
        return [i-u[0] for i in u]
    return trim(x) in (trim(y), trim(y[::-1]))


def family(line, n, wanted):
    # A site is its vector of values on all generating rays. Equality
    # here proves equality for every point on the parameter cone.
    front, rest = line.split(' rays / ')
    tag, m, *sites = front.split()
    minus = int(sites.pop(0)) if tag == 'family' else 0
    rays = sorted((0, *map(int, x.split())) for x in rest.split(' / '))
    assert len(sites) == n == int(m) and len(rays) == 2
    assert all(list(v) == sorted(v) for v in rays)
    rows = [{}, {}]
    for j, item in enumerate(sites):
        arm, i, value = map(int, item.split(':'))
        coord = tuple(2*v[-1]-v[i] if arm%2 else v[i] for v in rays)
        row = rows[arm//2]
        assert coord not in row
        row[coord] = -value if minus >> j & 1 else value
    assert Counter(abs(w) for r in rows for w in r.values()) == wanted
    assert {i for i,v in rows[0].items() if v%2} == {i for i,v in rows[1].items() if v%2}
    corr = Counter()
    for r in rows:
        for x, a in r.items():
            for y, b in r.items():
                diff = tuple(i-j for i,j in zip(x, y))
                corr[diff] += a*b
    assert corr[(0, 0)] == 16 and all(d == (0, 0) or not a for d, a in corr.items())
    return tuple(rays)


def parse(path, budget):
    n, a, b = budget
    energy = n+3*a+8*b
    wanted = Counter({1: n-a-b})
    if a:
        wanted[2] = a
    if b:
        wanted[3] = b
    rows, cones = [], []
    *body, last = path.read_text().splitlines()
    for line in body:
        if line.startswith(('family ', 'cone ')):
            cones.append(family(line, n, wanted))
        elif line.startswith(('pair ', 'exact ')):
            _, m, u, v = line.split()
            x, y = [[ord(z)-69 for z in w] for w in (u, v)]
            assert int(m) == n and len(x) == len(y) and x[0]*x[-1]*y[0]*y[-1]
            assert Counter(abs(z) for z in x+y if z) == wanted
            assert gcd(*(i for w in (x, y) for i, z in enumerate(w) if z)) == 1
            for k in range(len(x)):
                assert sum(w[i]*w[i-k] for w in (x, y) for i in range(k, len(w))) == (
                    0 if k else energy)
            rows.append((x, y))
        else:
            assert line.startswith('level ')
    ends = last.split()
    assert int(ends[1]) == n and int(ends[ends.index('records')+1]) == len(rows)
    assert int(ends[ends.index('families' if ends[0] == 'end' else 'cones')+1]) == len(cones)
    return rows, cones


def additional():
    out = []
    for budget in budgets():
        tag = '-'.join(map(str, budget))
        (a, b), (c, d) = (parse(REC/(tag+'.'+f), budget) for f in GUARDS)
        assert {key(row) for row in a} == {key(row) for row in c} and set(b) == set(d)
        remaining = [(x, y) for x, y in a if not aligned(x, y)]
        assert not remaining or budget == (13, 1, 0)
        out.extend((16, x, y) for x, y in remaining)
        print('Sites, twos, threes', budget, 'raw', len(a), len(c), 'families', len(b),
              len(d), 'classes', len({key(row) for row in a}), 'retained', len(remaining))
    assert len(out) == 9
    return out
