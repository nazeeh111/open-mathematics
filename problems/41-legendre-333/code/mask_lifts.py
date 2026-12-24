"""Sign lifts with reflected disagreement sets. Supports independent resumable searches."""
from functools import lru_cache
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
import argparse
import json
import subprocess

import check_pair

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

UNITS = [j for j in range(333) if gcd(j,333)==1]
ORDERS = (3,9,37,111,333)
PROGRAMS = ('mask_lifts','check_mask_lifts')


def generate(*gens):
    s = {1}
    for v in gens:
        for u in list(s):
            w = u*v % 333
            while w not in s:
                s.add(w)
                w = w*v % 333
    return frozenset(s)


def group(g):
    if 5<=g<=7:
        return generate(10+111*(g-5),-1)
    if g==4:
        return generate(112,260,-1)
    return generate(10,112,-1) if g==3 else generate(10+111*g,260,-1)


@lru_cache(None)
def factors(H,d):
    M = {i%d for i in H}
    f = 1
    while pow(2,f,d) not in M:
        f += 1
    q,r = divmod(len({j%d for j in UNITS}),f*len(M))
    assert not r
    return M,f,q


def size(H,orders):
    return prod((2**f-1)**q for d in orders for M,f,q in [factors(H,d)])


def dimension(H,orders):
    return sum(f*q for d in orders for M,f,q in [factors(H,d)])


def invariant(K, u, d):
    # Count fixed points of the inverse followed by multiplication of indices by u.
    M,f,q = factors(K,d)
    if u%d in M:
        return 1
    if any(u*pow(2,i,d)%d in M for i in range(1,f)):
        assert f%2==0
        return (2**(f//2)+1)**q
    assert q%2==0
    return (2**f-1)**(q//2)


def orbits(H,orders):
    total = 0
    for u in UNITS:
        total += size(generate(*H,u),orders)
        K = generate(*H,u*u%333)
        total += prod(invariant(K,u,d) for d in orders)
    count,r = divmod(total,2*len(UNITS))
    assert not r
    return count


def regular(H):
    # Count masks on which the quotient by H acts freely. A nontrivial
    # stabilizer in this quotient contains an element of order two or three.
    groups={generate(*H,u) for u in UNITS}
    supersets=[a for a in groups if len(a) in (2*len(H),3*len(H))]
    count=0
    for pattern in range(1<<len(supersets)):
        J=H
        for i,a in enumerate(supersets):
            if pattern>>i&1:
                J=generate(*J,*a)
        count+=(-1)**pattern.bit_count()*prod(invariant(J,260,d) for d in ORDERS)
    total,r=divmod(count,len(UNITS)//len(H))
    assert r==0
    return total


@lru_cache(None)
def inventory(g):
    assert g in range(8)
    H = group(g)
    if g>=5:
        assert len(H)==6 and all(invariant(H,260,d)==1 for d in (3,9,37))
        hi=invariant(H,260,333)
        low=invariant(H,260,111)
        assert (hi,low)==(274625 if g==5 else 262145,65)
        return [g,dimension(H,ORDERS),hi,low,hi,regular(H)]
    if g==4:
        assert len(H)==12 and all(j%37 in (1,36) for j in H)
        assert dimension(H,ORDERS)==56
        assert [pow(2,j,37) for j in (9,18)]==[31,36]
        n=2**9+1
        fixed=[gcd(n,2**j-1) for j in range(18)]
        assert fixed[0]==n and set(fixed[1:])=={1,3,9}
        assert all(fixed[6]%v==0 for v in fixed[1:])
        necklaces,rem=divmod(sum(fixed),18)
        full,rem2=divmod(n**3-fixed[6]**3,18)
        assert not (rem or rem2)
        return [g,56,n*n,n,necklaces*n,full]
    upper = (333,37) if g==3 else (333,)
    lower = [d for d in ORDERS if d not in upper]
    assert dimension(H,upper)==18
    return [g,dimension(H,ORDERS),size(H,upper),size(H,lower),
            orbits(H,upper),orbits(H,ORDERS)]


def intervals(g):
    end,step = inventory(g)[4], (4,4,4,8,16,1024,1024,1024)[g]
    return [(a,min(a+step,end)) for a in range(0,end,step)]


def common(g,row):
    # Keep the counts and mask checksums common to the two methods.
    assert len(row)==17 and all(type(v)==int and v>=0 for v in row)
    assert row[12]==row[2] and not row[10] and not row[11]
    assert row[0]>=row[1]>=row[2] and row[9]<2**64 and row[8]<2**64
    assert row[13]<28 and row[2]<=row[14]<=row[2]*(2**row[13])
    assert row[14]>=row[15]>=row[16]==0
    if g>=3:
        assert not any(row[3:8])
    return row[:3]+row[8:10]+row[13:16]


def totals(g,rows,complete=True):
    assert set(rows)<=set(intervals(g))
    counts=[0]*8
    for key,w in rows.items():
        assert len(w)==8
        a,b=key
        assert w[0] <= (b-a)*inventory(g)[3]
        assert w==common(g,w[:3]+[0]*5+w[3:5]+[0,0,w[2]]+w[5:]+[0])
        for i,v in enumerate(w):
            counts[i]=max(counts[i],v) if i==5 else counts[i]+v
    if complete:
        assert sorted(rows)==intervals(g) and counts[0]==inventory(g)[5]
    return counts


def digest(s):
    return sha256(s).hexdigest()


RECORDS=Path(__file__).resolve().parents[1]/'evidence'/'mask-lifts.json'
BOOK_SHA='5d2b10cd384ce43fc76f0dafc4ede057a3f84cf4bdd85aad485c875e0fddc985'


EXPECTED=(
    (192992923,3505599,14,54599254,3142633),
    (28917076,921920,14,10963052,424152),
    (28917076,922188,14,11008701,422784),
    (44029440,2495983,14,46548302,2523193),
    (7500276,9066,17,3852784,266184),
    (495700,32246,10,170576,5928),
    (473200,21352,8,126258,3903),
    (473200,21657,9,132922,4122)
)


def union_size():
    # The first four stabilizer requirements have the same pairwise join.
    H=generate(112,10,260,-1)
    assert len(H)==36
    for i in range(4):
        for j in range(i):
            assert generate(*group(i),*group(j))==H
    assert len({group(g) for g in (4,5,6,7)})==4
    assert orbits(H,ORDERS)==20936
    assert sum(inventory(g)[-1] for g in range(8))-3*20936==303736083
    assert sum(len(intervals(g)) for g in range(8))==8550


@lru_cache(None)
def checks():
    raw=RECORDS.read_bytes()
    assert digest(raw)==BOOK_SHA
    data=json.loads(raw)
    assert set(data)==set(map(str,range(8)))
    ans={}
    for g in range(8):
        rows=data[str(g)]
        assert all(len(x)==10 and all(type(t) is int and t>=0 for t in x) for x in rows)
        assert [(x[0],x[1]) for x in rows]==intervals(g)
        table={(a,b):v for a,b,*v in rows}
        assert len(table)==len(rows)
        ans[g]=table
    return ans


def verify(chosen=range(8)):
    union_size()
    records=checks()
    for g in chosen:
        rows=records[g]
        count=totals(g,rows)
        assert count[3]<len(rows)*2**64 and count[4]<len(rows)*2**64
        assert count[1]==count[0] and tuple([count[0],count[2],*count[5:]])==EXPECTED[g]
        print('Disagreements',g,'intervals',len(rows),'masks',count[0],
              'consistent',count[2],'max dimension',count[5],
              'assignments',count[6],'balanced',count[7],flush=True)


def replay(cache):
    verify()
    for g in range(8):
        run(cache,g)


def trial(cache,g,todo,name):
    exe = cache.compile(name)
    stamp = digest(exe.read_bytes())
    folder = cache.folder/f'{name}-{g}-{stamp[:20]}'
    folder.mkdir(exist_ok=True)
    path = lambda a,b: folder/f'{a}-{b}.json'
    results={}
    def record(s):
        fields=s.split()
        assert fields[0]=='interval' and int(fields[1])==g
        a,b=map(int,fields[2:4])
        assert (a,b) not in results
        results[a,b]=common(g,list(map(int,fields[4:])))
        assert results[a,b]==checks()[g][a,b], (name,g,a,b)
        return a,b
    for a,b in todo:
        f=path(a,b)
        if f.exists():
            h,y,s=json.loads(f.read_bytes())
            assert h==stamp and digest(s.encode())==y and record(s)==(a,b)
    missing = [(a,b)for a,b in todo if (a,b)not in results]
    if missing:
        with (folder/'timing.log').open('ab') as err, subprocess.Popen(
                [exe,str(g)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=err,text=True) as p:
            label,*nums = p.stdout.readline().split()
            assert label=='catalogue' and list(map(int,nums))==inventory(g)[:-1]
            for a,b in missing:
                p.stdin.write(f'{a} {b}\n')
                p.stdin.flush()
                s = p.stdout.readline()
                if s.startswith('solution'):
                    x,y = p.stdout.readline().strip(), p.stdout.readline().strip()
                    assert set(x+y)==set('+-')
                    pair = [[1 if j=='+' else -1 for j in v]for v in (x,y)]
                    report = check_pair.check(pair)
                    out = folder/f'pair-{a}-{b}.json'
                    out.write_text(json.dumps(pair)+'\n')
                    out.with_suffix('.lags').write_text(json.dumps(report)+'\n')
                    assert report['accepted']
                    raise SystemExit(f'Verified solution saved in {out}')
                assert record(s)==(a,b)
                f=path(a,b)
                t=f.with_suffix('.part')
                t.write_text(json.dumps([stamp,digest(s.encode()),s])+'\n')
                t.replace(f)
                if len(results)%64==0:print(name,g,len(results),len(todo),flush=True)
            p.stdin.close()
            assert not p.stdout.read() and p.wait()==0
    assert sorted(results)==sorted(todo)
    return results


def run(cache,g,example=False):
    todo = intervals(g)
    if example:todo = [k for k in todo if k[0] in (0,102400 if g>=5 else 1008 if g==4 else 1000)]
    x,y=[trial(cache,g,todo,name)for name in PROGRAMS]
    for key in todo:
        assert x[key]==y[key], (g,key,x[key],y[key])
    print('Samples' if example else 'Complete',g,len(todo),totals(g,x,not example),flush=True)
    return x


if __name__=='__main__':
    from replay import Replay
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--group',type=int,choices=range(8),action='append')
    parser.add_argument('--sample',action='store_true',help='take two intervals per selected group')
    parser.add_argument('--cache',type=Path,help='recompute the selected sign searches')
    options = parser.parse_args()
    chosen = options.group or list(range(8))
    assert len(chosen)==len(set(chosen))
    verify(chosen)
    if options.cache is not None:
        state = Replay(options.cache)
        for g in chosen:
            print('Inventory',inventory(g),flush=True)
            run(state,g,options.sample)
    else:
        assert not options.sample
