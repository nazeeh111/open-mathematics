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
SHIFTED = E/'row-shifted.json'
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
    assert digest(FIXED.read_bytes())=='2eec506b48e818778db9608abccb4b775733bef79b542b99695f54f4a0f6c4d8'
    data = json.loads(FIXED.read_bytes())['counts']
    assert [(x[0],x[1]) for x in data] == list(product(range(6),range(12)))
    for i in range(6):
        rows = data[12*i:12*(i+1)]
        assert tuple(map(sum,zip(*(r[2:7] for r in rows)))) == SUMS[i]
        for _,_,n,b,c,d,s,fail in rows:
            assert all(type(x) is int and x>=0 for x in (n,b,c,d,s))
            assert b<=c and 2*b<=d<=2*c and not s
            assert sum(k for j,k in fail) == c
            assert all(1<=j<=7 and k>0 for j,k in fail)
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


def shifted_record():
    t = json.loads(SHIFTED.read_bytes())
    assert digest(SHIFTED.read_bytes())=='a9c11f6ff3ca0e00a9b79f5cb14b5e989d3743e7f75de8164105682a596e858e'
    n = sum(CENTERS)
    assert len(t) == (n+127)//128
    h = sum(CENTERS[:4])
    for i,r in enumerate(t):
        a,b = 128*i,min(n,128*(i+1))
        assert r[:2]==[a,b] and len(r)==12 and all(type(k) is int and k>=0 for k in r)
        assert r[2]==4096*(b-a)+12288*(min(h,b)-min(h,a))
        assert r[2]==sum(r[3:9]) and r[9]==sum(c*37**j for j,c in enumerate(r[4:9]))
        assert r[11]>=r[10] and r[10]<=r[9]
    assert list(map(sum,zip(*(row[2:] for row in t)))) == [
        286052352,1103153,1077,284941919,6203,0,0,10551343987,73006,84850]
    return t


def verify():
    prof=verify_fixed()
    shifted_record()
    print("Nonconstant centers. Verified coverage and statistics of the 545 recorded intervals.")
    return prof


def shifted_trial(cache,reps,blocks,name):
    exe=cache.compile(name)
    stamp=digest(exe.read_bytes()+DATA.read_bytes()+row37.COLLECTION.read_bytes())
    folder=cache.folder/(name+'-'+stamp[:20])
    folder.mkdir(exist_ok=True)
    path=folder/'trials.jsonl'
    done={}
    full=shifted_record()
    def expected(row):
        return 'work '+' '.join(map(str,row))
    def packet(row):
        a,b=row[:2]
        return (f'{a} {b}\n').encode()+b'\n'.join(reps[a:b])+b'\n'
    if path.exists():
        for raw in path.read_bytes().splitlines():
            a,tag,value=json.loads(raw)
            assert type(a) is int and 0<=a<len(reps) and a%128==0 and a not in done
            row=full[a//128]
            assert row[0]==a and expected(row)==value
            assert tag==digest(stamp.encode()+packet(row)+value.encode())
            done[a]=row
    missing=[row for row in blocks if row[0] not in done]
    if missing:
        with (folder/'times').open('ab') as err, subprocess.Popen(
                [exe,DATA,row37.COLLECTION],stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,stderr=err) as p:
            for row in missing:
                a=row[0]
                data=packet(row)
                p.stdin.write(data)
                p.stdin.flush()
                val=p.stdout.readline().decode().strip()
                if val=='solution':
                    text=[p.stdout.readline().decode().strip() for _ in (0,1)]
                    assert all(len(w)==333 and set(w)=={'+','-'} for w in text)
                    pair=[[1 if s=='+' else -1 for s in w] for w in text]
                    f=folder/f'pair-{a}.json'
                    f.write_text(json.dumps(pair)+'\n')
                    verdict=check_pair.check(pair)
                    f.with_suffix('.lags').write_text(json.dumps(verdict)+'\n')
                    assert verdict['accepted']
                    raise SystemExit(f'Verified pair saved in {f}')
                assert val==expected(row), (a,val,row)
                msg=[a,digest(stamp.encode()+data+val.encode()),val]
                with path.open('a') as records:
                    records.write(json.dumps(msg)+'\n')
                done[a]=row
                if len(done)%32==0:
                    print(name,len(done),'of',len(blocks),flush=True)
            p.stdin.close()
            assert not p.stdout.read() and p.wait()==0
    assert all(done[row[0]]==row for row in blocks)
    print(name,'checked',len(blocks),'records')


def replay(cache, sample=False):
    prof=verify()
    reps=run_centers(cache,prof)
    blocks=shifted_record()
    if sample:
        blocks=[blocks[j] for j in (0,1,64,256,374,540)]
    else:
        fixed_search(cache,prof)
    for name in ('row_shifted','check_row_shifted'):
        shifted_trial(cache,reps,blocks,name)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache',type=Path,help='recompute the finite searches here')
    p.add_argument('--sample',action='store_true',help='check centers and six translated intervals')
    args=p.parse_args()
    if args.cache is None:
        assert not args.sample
        verify()
    else:
        from replay import Replay
        replay(Replay(args.cache),args.sample)


if __name__ == '__main__':
    main()
