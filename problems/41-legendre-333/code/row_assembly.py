"""Check the sign searches from repeated complementary length-37 rows."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import argparse
import json
import subprocess

import check_pair
import row37
import row_zero

if not __debug__:
    raise SystemExit("Enable Python assertions.")

E = Path(__file__).resolve().parents[1]/'evidence'
DATA = E/'row-templates.txt'
FIXED = E/'row-centered.json'
CENTERS = (53, 0, 1, 0, 34543, 35078)
DIRECTIONS = (4750, 142, 105, 8, 1298199, 1298199)
FIFTH = [[1032192,0,0,[]]]*4 + [[45416448,48,0,[]]]*2
SUMS = ((1928448,40904,34588224,2364120,0), (1202688,19008,45370368,3193344,0),
        (1202688,19008,45370368,3193344,0), (544320,0,0,0,0),
        (133291008,0,0,0,0), (125494272,8,2112,260,0))
SIZES = (1,1,5,11,11,13)
CENTERS_SHA = '07b9a0bfdf111db241eaab6c2a87e9585561f5038a8f05d5b4e44cc26d6a20fb'


def digest(s):
    return sha256(s).hexdigest()


def parse():
    data = iter(DATA.read_text().split())
    profiles = [tuple(int(next(data)) for _ in range(18)) for _ in range(6)]
    sets = []
    for n in (12,72,24):
        assert int(next(data)) == n
        sets.append([(int(next(data)), int(next(data))) for _ in range(n)])
    assert next(data, None) is None
    return profiles, sets


def canon(x,y):
    def line(v,d):
        return min(tuple(v[(i*j+b)%9] for i in range(9))
                   for j in (d,-d) for b in range(9))
    return min(tuple(sorted((line(x,d),line(y,d)))) for d in (1,2,4))


def alphabet():
    # Use the positive positions at powers of two to read a twelve-bit mask.
    groups = [[(a,b) for a,b in group if row37.fixed(a) and row37.fixed(b)]
              for group in row37.read()]
    def convert(x):
        return sum((1-((x>>pow(2,i,37)) & 1)) << i for i in range(12))
    def single(x):
        return min(convert(x), convert(row37.scale(x, -1)))
    def orbit(pair):
        return [tuple(single(row37.scale(x,j)) for x in pair) for j in range(1,19)]
    out = []
    for t,g in enumerate(groups):
        if t == 0:
            members = {min(tuple(sorted(y)) for y in orbit(pair)) for pair in g}
        else:
            members = {y for pair in g for y in orbit(pair)}
        out.append(members)
    return out


def profiles_check():
    prof, sets = parse()
    expected = alphabet()
    assert all(len(set(g))==len(g) and set(g)==u for g,u in zip(sets,expected))
    keys = set()
    for i,p in enumerate(prof):
        x,y = p[:9],p[9:]
        assert sum(x) == sum(y) == 1
        assert check_pair.all_lags(x,y) == [594]+[-74]*8
        keys.add(canon(x,y))
        assert Counter(map(abs,p)) == (Counter({1:10,5:4,11:4}) if i<4 else
                                       Counter({1:12,5:2,11:3,13:1}))
    assert len(keys)==6
    return prof


def verify_fixed():
    prof = profiles_check()
    data = json.loads(FIXED.read_bytes())['counts']
    assert [(x[0],x[1]) for x in data] == list(product(range(6),range(12)))
    for i in range(6):
        rows = data[12*i:12*(i+1)]
        assert tuple(map(sum,zip(*(r[2:7] for r in rows)))) == SUMS[i]
        for _,_,n,b,c,d,s,fail in rows:
            assert all(type(x) is int and x>=0 for x in (n,b,c,d,s))
            assert b<=c and 2*b<=d<=2*c and not s
            assert sum(k for j,k in fail) == c
            assert all(1<=j<=166 and k>0 for j,k in fail)
            assert [j for j,k in fail] == sorted(set(j for j,k in fail))
    assert sum(r[4] for r in data)==125331072
    print("Constant centers. Checked six profiles, the row alphabets and 72 recorded intervals.")
    return prof


def run_centers(cache, prof):
    reps = None
    for name in ('row_centers','check_row_centers'):
        stream = cache.job(name,[cache.compile(name)],stdin=DATA,err=None)
        hist = [0]*6
        keys = []
        rows = stream.read_bytes().splitlines()
        assert len(rows) == sum(CENTERS)
        for line in rows:
            j,v,*numbers = line.split()
            w = int(j)
            assert w in range(6) and len(v)==18
            roles = tuple(b-48 for b in v)
            assert all(0<=u<6 for u in roles) and roles.index(0)<roles.index(1)
            assert tuple(roles.count(k) for k in range(6)) == (
                (5,5,4,4,0,0) if w<4 else (6,6,2,2,1,1))
            assert tuple(SIZES[r] for r in roles)==tuple(map(abs,prof[w]))
            c = list(map(int,numbers))
            assert len(c)==20+(w>=4) and all(0<=t<37 for t in c)
            assert c[0]==c[9]==0 and any(c[:18])
            for h in (0,9):
                assert len(set(roles[h:h+9]))==len(set(zip(roles[h:h+9],c[h:h+9])))
            t = pow(next(b for b in c[:18] if b),-1,37)
            vals = [str((a*(t if i<18 else t*t))%37).encode() for i,a in enumerate(c)]
            keys.append(b' '.join([j,v,*vals]))
            hist[w] += 1
        assert tuple(hist)==CENTERS and len(set(keys))==sum(hist)
        assert digest(b'\n'.join(sorted(keys)))==CENTERS_SHA
        err = (stream.parent/'err').read_text().splitlines()
        assert len(err)==6
        for i,v in enumerate(err):
            a = v.split()
            b = list(map(int, (a[:5] if name.startswith('check') else
                               [a[j]for j in (0,2,6,8,10)])))
            assert b == [i,126 if i<4 else 1386,DIRECTIONS[i],CENTERS[i],2 if i>=4 else 0]
        if reps is None:
            reps = rows
    return reps


def fixed_search(cache,prof):
    output = cache.job('row_profiles',[cache.compile('row_profiles')],stdin=DATA)
    assert output.read_text().splitlines()[-1]=='six row profiles verified'
    assert row_zero.run(prof) == FIFTH
    text = ''.join(f'{j} {a} {b} {c}\n' for j,(a,b,c,_) in enumerate(FIFTH))
    cache.job('check_row_zero',[cache.compile('check_row_zero'),row37.COLLECTION],
              sources=[row37.COLLECTION],stdin=DATA,out=text.encode())
    rows = json.loads(FIXED.read_bytes())['counts']
    for name in ('row_fixed','check_row_fixed'):
        exe = cache.compile(name)
        for i,k,*rest in rows:
            target = 'join '+' '.join(map(str,[i,k,*rest[:-1]]))
            path = cache.folder/f'rows-{i}-{k}.in'
            path.write_bytes(DATA.read_bytes()+f'{i} {k}\n'.encode())
            log = cache.job(f'{name}-{i}-{k}',[exe],stdin=path,err=None)
            lines = log.read_text().splitlines()
            assert len(lines)==2 and lines[0].startswith('rows ') and lines[1]==target
            if name.startswith('check'):
                z=(log.parent/'err').read_text().split()
                assert list(map(int,z[:2]))==[i,k]
                assert [list(map(int,v.split(':'))) for v in z[3:]]==rest[-1]
    print("Constant centers. The two methods agree on the counts and neither found a solution.")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path,help='check center generation and rerun both constant-center searches')
    args=p.parse_args()
    prof=verify_fixed()
    if args.cache is not None:
        from replay import Replay
        cache=Replay(args.cache)
        run_centers(cache, prof)
        fixed_search(cache, prof)


if __name__ == '__main__':
    main()
