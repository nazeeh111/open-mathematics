"""Independent checks of the compact length-164 transcript, using ordinary lags.

This program verifies interval accounting, output, all regular counts and every
nonregular output fiber. Reproduce absence from the other fibers by replaying
the three native scans. No native search code is called or imported here.
"""

if not __debug__:
    raise RuntimeError('verification requires Python assertions, run without -O')

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
from split_verify import N,J,sites,mul,div,exact,gcd,reverse
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from fold_signs import character_solve,sign_equations

F,G=0x17ce7d,0x1b4e5b
REG={r:exact(J,1|(1<<r)) for r in (1,2,41,82)}
HALF=(1<<82)-1

def digest(raw):
    return sha256(raw).hexdigest()

@lru_cache(None)
def factor(a,b,u):
    p=1
    for f in [3]*u+[F]*a+[G]*b:
        p=mul(p,f)
    return p

def matrix(equations):
    """RHS in bit zero, variables starting at bit one."""
    basis={}
    for v in equations:
        while v>1:
            j=v.bit_length()-1
            if j not in basis:
                basis[j]=v
                break
            v^=basis[j]
        if v==1:
            return None
    return basis

def constrained(r,p):
    """Count W on T=J/(1+z^r), S=(1+z^r)W, S reflected and divisible by p."""
    cols=[(1<<i)|(1<<(i+r)) for i in sites(REG[r])]
    assert len(cols)==82 and cols[0]&1
    eq=[3]  # S_0=1
    for masks,c,n in [([s^reverse(s) for s in cols],J,82),
                      ([div(s,p)[1] for s in cols],0,p.bit_length()-1)]:
        for j in range(n):
            eq.append((c>>j)&1 | sum(2<<i for i,x in enumerate(masks) if x>>j&1))
    piv=matrix(eq)
    return 0 if piv is None else 1<<(82-len(piv))

def regular_count(a,b,u,r):
    # Exact gcd with J by inclusion-exclusion, including the scalar condition.
    p=factor(a,b,u)
    missing=[3]+[f for f,v in [(F,a),(G,b)] if v<4]
    total=0
    for subset in range(1<<len(missing)):
        q=p
        for i in sites(subset):
            q=mul(q,missing[i])
        total+=(-1)**subset.bit_count()*constrained(r,q)
    for s in REG.values():
        if gcd(s,J)==p and mul(s,REG[r])==mul(J,s&REG[r]):
            total-=1
    assert total>=0
    return total

def partners(s):
    # The equations for a two-coloring of S are independently assembled
    # from the incidences of all edges at each ordinary (non-cyclic) lag.
    equations=[3]
    for d in range(1,N):
        e=s&(s>>d)
        equations.append(((e^(e<<d))<<1) | (e.bit_count()&1))
    basis=matrix(equations)
    assert basis is not None
    free=[i for i in sites(s) if i+1 not in basis]
    assert len(free)<20
    order=sorted(basis)
    for label in range(1<<len(free)):
        cs=1|sum(2<<free[i] for i in sites(label))
        for j in order:
            cs|=((cs&basis[j]).bit_count()%2)<<j
        v=cs>>1
        yield v|reverse(s^v)

def sign_check(s,t):
    u,v=s&~t,s&t
    assert u.bit_count()%2==v.bit_count()%2==1
    eq=[]
    for d in range(1,N):
        e=(u&(u>>d))|(v&(v>>d))
        assert e.bit_count()%2==0
        eq.append(((e^(e<<d))<<1)|((e.bit_count()//2)%2))
    if matrix(eq) is None:
        return 'parity'
    assert character_solve(sign_equations(N,u,v)) is None
    return 'character'

def regular_fourth(sw):
    """Generate h with support in residues 0,1 (mod 4) by varying A(z^4)."""
    f,g=(G,F) if sw else (F,G)
    # h=A(z^4)+z B(z^4), A+B* = g (width 21), A_0=1.
    k=sum(1<<(4*i) for i in sites(f))
    q=mul(3,sum(1<<(4*i) for i in sites(g)))
    assert mul(k,q)==REG[2]
    h=1 | sum(1<<(81-4*i) for i in sites(g^1))
    step=[(1<<(4*i))|(1<<(81-4*i)) for i in range(1,21)]
    rem=div(h,g)[1]
    delta=[div(v,g)[1] for v in step]
    buckets=defaultdict(list)
    for j in range(1<<20):
        if j:
            i=(j&-j).bit_length()-1
            h^=step[i]
            rem^=delta[i]
        if rem:
            index=(h>>1)&((1<<40)-1)
            assert (index&0x6666666666).bit_count()%2==0
            buckets[(index>>24)&255].append((index,h,k))
    assert sum(map(len,buckets.values()))==(1<<20)-(1<<10)
    return buckets

def expand_k(p,bits):
    d=p.bit_length()-1
    assert 0<=bits<1<<((d-1)//2)
    k=1+2*bits
    for j in range((d+1)//2):
        k|=(((k^p)>>j)&1)<<(d-j)
    if d%2==0 and k.bit_count()%2==0:
        k|=1<<(d//2)
    assert k.bit_count()%2==1
    return k

def verify(root):
    assert mul(F,G)==(1<<41)-1
    report=json.loads((root/'counts.json').read_bytes())
    raw=gzip.decompress((root/'cover.jsonl.gz').read_bytes())
    table=(root/'signs.tsv').read_bytes()
    assert report['complete'] is True and report['shards']==1674
    assert digest(raw)==report['transcript_sha256']
    assert digest(table)==report['table_sha256']
    assert set(report['binaries'])=={'mixed','fourth','unbalanced'}
    assert all(len(h)==1 and len(bytes.fromhex(h[0]))==32 for h in report['binaries'].values())
    verdict={}
    for line in table.decode('ascii').splitlines():
        tag,s,t,kind=line.split('\t')
        pair=int(s,16),int(t,16)
        assert pair not in verdict and kind in ('parity','mod8','exact')
        assert s==hex(pair[0]) and t==hex(pair[1])
        verdict[pair]=(tag,kind)
    assert Counter(k for tag,k in verdict.values())==report['sign_counts']
    totals=defaultdict(Counter)
    regs=Counter()
    first=defaultdict(set)
    signed=Counter()
    products=defaultdict(list)
    def accept(a,b,u,h,k):
        p=factor(a,b,u)
        q=exact(J,p)
        s,t=mul(h,p),mul(k,q)
        tag=f'{a}{b}{u}'
        assert h&k&1 and s^reverse(s)==t^reverse(t)==J
        assert gcd(s,J)==p and s not in REG.values()
        assert mul(s,t)==mul(J,s&t) and t not in first[s]
        assert t!=REG[82]
        first[s].add(t)
        if t in REG.values():
            regs[tag,t]+=1
            totals[tag]['regular']+=1
        else:
            recorded,kind=verdict.pop((s,t))
            assert recorded==tag
            checked=sign_check(s,t)
            assert (checked=='parity')==(kind=='parity')
            signed[checked]+=1
            totals[tag][kind]+=1
            if gcd(t,J)!=q:
                totals[tag]['also_excess']+=1
        if {a,b}=={4,1}:
            i=0
            gray=(h>>1)&((1<<(32-u))-1)
            while gray:
                i^=gray
                gray>>=1
            products[a==1,u].append((i,h,k))

    jobs=[json.loads(v) for v in raw.splitlines()]
    assert len(jobs)==1674
    extent=defaultdict(list)
    balanced=defaultdict(dict)
    for job in jobs:
        label=job['job']
        values=job['stats']
        if label!='high':
            sw,a,top,lo,hi=values[:5]
            assert label in ('mixed','fourth') and sw in (0,1)
            assert (a,top)==((3,34) if label=='mixed' else (4,32))
            assert lo not in balanced[a,sw]
            balanced[a,sw][lo]=job
            continue
        a,b,u,lo,hi,primitive,skipped,expanded,num=values
        assert (a,b,u) in expected_high()
        assert lo<hi and num==len(job['rows']) and 0<=expanded<=primitive
        assert skipped==int((a,b,u)==(3,3,2))
        assert len({line.split()[0] for line in job['rows']})<=expanded
        extent[a,b,u].append((lo,hi))
        totals[f'{a}{b}{u}']['inputs']+=primitive
        for line in job['rows']:
            h,ks=[int(v,16) for v in line.split()]
            assert lo<=((h>>1)&((1<<width(a,b))-1))<hi
            accept(a,b,u,h,expand_k(factor(a,b,u),ks))

    assert set(extent)==expected_high()
    for a,b,u in sorted(extent):
        cursor=0
        for lo,hi in sorted(extent[a,b,u]):
            assert cursor==lo
            cursor=hi
        assert cursor==1<<width(a,b)
        missing=(a<4)+(b<4)
        expected=(1023**missing)<<(10*(8-a-b-missing))
        assert totals[f'{a}{b}{u}']['inputs']==expected
    assert sum(t['inputs'] for t in totals.values())==8583643134
    for row in json.loads(Path(__file__).with_name('split.json').read_text()):
        def body():
            for i,h,k in sorted(products[row['swap'],row['u']]):
                yield f'{i} {h:x} {k:x}\n'.encode()
        assert digest(b''.join(body()))==row['sha256']
    assert set(balanced)=={(3,0),(3,1),(4,0),(4,1)}
    for (a,sw),blocks in sorted(balanced.items()):
        x,y=(4-a,a) if sw else (a,4-a)
        tag=f'{x}{y}2'
        regular=regular_fourth(sw) if a==4 else {}
        shift=28-a
        cursor=0
        for lo,job in sorted(blocks.items()):
            _,_,top,_,hi,passed,primitive,*histogram=job['stats']
            assert lo==cursor and hi-lo==1<<shift
            cursor=hi
            assert len(histogram)==top+1 and min(histogram)>=0 and sum(histogram)==hi-lo
            assert 0<=primitive<=passed<=1<<31
            # For an all-zero S prefix h is the series inverse of p.
            # For an all-one S prefix h agrees with q through degree top.
            p=factor(x,y,2)
            q=exact(J,p)
            inv=1
            for i in range(1,top+1):
                if (mul(p,inv)>>i)&1:
                    inv^=1<<i
            assert histogram[0]==int(lo<=(inv>>1)<hi)
            assert histogram[-1]==int(lo<=((q>>1)%(1<<top))<hi)
            totals[tag]['inputs']+=1<<31
            rows=regular.get(lo>>shift,[])
            nr=len(rows)
            assert job['regular']==nr
            regs[tag,REG[2]]+=nr
            totals[tag]['regular']+=nr
            for line in job['rows']:
                i,h,k=line.split()
                i,h,k=int(i),int(h,16),int(k,16)
                assert i==((h>>1)&((1<<40)-1)) and lo<=i%(1<<top)<hi
                assert a==3 or (i&0x6666666666).bit_count()%2==0
                accept(x,y,2,h,k)
                rows.append((i,h,k))
            assert len({ix for ix,h,k in rows})<=primitive
            check=sha256()
            for i,h,k in sorted(rows):
                check.update(f'{i} {h:x} {k:x}\n'.encode())
            assert check.hexdigest()==job['sha256']
        assert cursor==1<<top and totals[tag]['inputs']==1<<(43-a)
        del regular
    assert not verdict
    assert {tag:dict(row) for tag,row in totals.items()}==report['counts']
    print('ordinary identities and digests verified',dict(signed),flush=True)
    assert sum(c['inputs'] for c in totals.values())==8583643134+(3<<40)
    for tag in sorted(totals):
        a,b,u=map(int,tag)
        for r in REG:
            count=regular_count(a,b,u,r)
            if r==82:
                default=totals[tag]['inputs']-int(tag=='332') if min(a,b)>=2 and u==2 else 0
                assert count==default,(tag,r,count,default)
            else:
                assert count==regs[tag,REG[r]],(tag,r,count,regs[tag,REG[r]])
    print('all regular counts verified independently',flush=True)
    for s,ts in first.items():
        # The two compact encodings leave out the repeating default and
        # the large T=J/5 families. Reinsert either when present.
        for r in (2,82):
            w=s&REG[r]
            if s==(w^(w<<r)):
                ts.add(REG[r])
        assert set(partners(s))==ts
    print('ordinary edge reconstruction verified for',len(first),'distinct explicit first masks')

def expected_high():
    return {(a,b,u) for a in range(5) for b in range(5)
            for u in (1,2) if 5<=a+b<=7}

def width(a,b):
    return {5:24,6:14,7:10}[a+b]

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('root',type=Path,nargs='?',default=Path(__file__).with_name('certified'))
    verify(p.parse_args().root)
