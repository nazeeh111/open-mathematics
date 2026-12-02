"""Audit the complete CRT table and sample both fold fibers against ordinary GF(2) arithmetic."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
from random import Random
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from folded_lift import lift, parity_pairs

P = 73
K = (1 << P) + 1
H = (1 << P) - 1
J = (1 << (2 * P)) - 1
K3 = (1 << (3 * P)) | (1 << (2 * P)) | (1 << P) | 1
TOP = 1 << (2 * P - 1)
RADIX = 511
LAST = (RADIX**4 - 1) // 2


def mul(a, b):
    ans = 0
    while b:
        low = b & -b
        ans ^= a << (low.bit_length() - 1)
        b ^= low
    return ans


def divide(a, b):
    q = 0
    while a.bit_length() >= b.bit_length():
        j = a.bit_length() - b.bit_length()
        a ^= b << j
        q |= 1 << j
    return q, a


def mod(a, b):
    return divide(a, b)[1]


def inverse(a, m):
    r, s = m, a
    u, v = 0, 1
    while s:
        q,t = divide(r,s)
        r,s = s,t
        u,v = v,u ^ mul(q,v)
    return mod(u,m) if r == 1 else None


def reverse(a, width):
    return int(f"{a:0{width}b}"[::-1],2)


def rotate(a, j):
    return mod(a << (j%P), K)


def read_table(path):
    data=[]
    for line in path.read_text().splitlines():
        words=[int(x,16) for x in line.split()]
        assert len(words)==4
        a,b,c,d=words
        assert 0<=a<512 and 0<=c<512 and 0<=b<1<<64 and 0<=d<1<<64
        data.append((a<<64|b,c<<64|d))
    assert len(data)==4*RADIX
    return [data[j:j+RADIX] for j in range(0,len(data),RADIX)]


def crt_inverse_maps(rows):
    # Factor by direct trial division, separately from the producer's Berlekamp routine.
    factors=[f for f in range(0x201,0x400,2) if mod(K,f)==0]
    assert len(factors)==8
    factored=3
    for f in factors:
        assert all(mod(f,d) for d in range(3,32,2))
        factored=mul(factored,f)
    assert factored==K
    seen=set()
    coordinates=[]
    for row in rows:
        block=rotate(row[0][0],-36)
        pair={f for f in factors if mod(block,f)}
        assert len(pair)==2
        f=min(pair)
        assert pair=={f,reverse(f,10)} and not pair.intersection(seen)
        seen.update(pair)
        index={}
        for a,(d,iv) in enumerate(row):
            x,y=rotate(d,-36),rotate(iv,36)
            assert x.bit_count()%2==y.bit_count()%2==0
            assert reverse(d,73)==d and reverse(rotate(iv,72),73)==rotate(iv,72)
            assert rotate(iv,72)==row[-a % RADIX][0]
            for g in factors:
                rx,ry=mod(x,g),mod(y,g)
                if g in pair:
                    assert mod(mul(rx,ry),g)==1
                else:
                    assert rx==ry==0
            k=mod(x,f)
            assert k not in index
            index[k]=a if a<=255 else a-511
        assert set(index)==set(range(1,512))
        coordinates.append((f,index))
    assert seen==set(factors)
    return coordinates


def decode(index,rows):
    d,iv=H,H
    for row in rows:
        value=(index+255)%511-255
        index=(index-value)//511
        delta,inv=row[value%511]
        d^=delta
        iv^=inv
    assert index==0 and d.bit_count()%2 and reverse(d,73)==d
    assert mod(mul(d,iv),K)==1
    return d,iv


def encode(d,maps):
    x=rotate(d,-36)
    return sum(RADIX**i * idx[mod(x,f)] for i,(f,idx) in enumerate(maps))


def pair_from_selector(s):
    u=inverse(s,J)
    assert u is not None
    t=mod(u<<145,J)
    return t if t&1 else t^J


def whole(s,t):
    return mul(s,t)^mul(J,s&t)^TOP


def compressed(s,t):
    f=whole(s,t)
    q,zero=divide(f,K)
    assert not zero and mod(f,J)==0 and reverse(f,291)==f and reverse(q,218)==q
    r=mod(f,K3)
    c=r & H
    assert r==c^(c<<146) and (c&((1<<72)-1))==reverse(c&((1<<72)-1),72)
    assert c>>72==0
    return c&((1<<36)-1),r


def reference_fiber(d, rng):
    # Use direct inversion on every basis variation; derive no partner variation by the native shortcut.
    low=1
    for i in range(36):
        if (1^(d>>i)^(low>>i))&1:
            low |= 1<<(72-i)
    s0=low|((low^d)<<73)
    t0=pair_from_selector(s0)
    a0,r0=compressed(s0,t0)
    deltas=[]
    piv={}
    for i in range(1,37):
        h=1<<i|1<<(72-i)
        a=h|(h<<73)
        s=s0^a
        t=pair_from_selector(s)
        c,r=compressed(s,t)
        v=c^a0
        while v and v.bit_length() in piv:
            v^=piv[v.bit_length()]
        if v:
            piv[v.bit_length()]=v
        deltas.append((a,t^t0,r^r0))
    z=a0
    while z and z.bit_length() in piv:
        z^=piv[z.bit_length()]
    for _ in range(3):
        selector,peer,expected=s0,t0,r0
        variation=rng.getrandbits(36)
        for i,(ds,dt,rf) in enumerate(deltas):
            if variation>>i&1:
                selector^=ds
                peer^=dt
                expected^=rf
        assert peer==pair_from_selector(selector) and compressed(selector,peer)[1]==expected
    truth=lift(P,d)
    assert truth is not None and truth[:2]==(z==0,36-len(piv))
    return (z==0,36-len(piv)), {(d%2**36,s,t) for s,t in parity_pairs(P,d)}


def native_check(binary,table,lo,hi,expected,include_trace):
    cmd=[str(binary),str(table),str(lo),str(hi),'--emit']
    if include_trace:
        cmd.append('--trace')
    lines=subprocess.check_output(cmd,text=True).splitlines()
    fields={}
    hist={}
    sols=[]
    folds=[]
    for line in lines:
        s=line.split()
        if s[0]=='range': assert tuple(map(int,s[1:]))==(lo,hi)
        elif s[0]=='dimension': hist[int(s[1])]=int(s[2])
        elif s[0]=='solution':sols.append((int(s[1]),int(s[2],16),int(s[3],16)))
        elif s[0]=='fold': folds.append((int(s[1]),s[2]=='affine',int(s[3])))
        else:
            assert s[0] not in fields and len(s)==2
            fields[s[0]]=int(s[1])
    counts,dims,hits,traces=expected
    assert fields==dict(counts) and hist==dict(dims)
    assert len(sols)==len(set(sols)) and set(sols)==hits
    assert folds==(traces if include_trace else [])


def audit(table,binaries,random_count):
    if not __debug__:
        raise ValueError("use Python with assertions enabled")
    rows=read_table(table)
    maps=crt_inverse_maps(rows)
    rng=Random(0x6f726269743733)
    points={0,1,LAST,13193539758}
    for q in range(4):
        for pivot in (RADIX**q, (RADIX**(q+1)-1)//2):
            points.update(j for j in range(pivot-2,pivot+3) if 0<=j<=LAST)
    nonunit=0
    for _ in range(random_count):
        b=rng.getrandbits(36)
        d=b|(1<<36)|(reverse(b,36)<<37)
        if inverse(d,K) is None:
            nonunit+=1
            continue
        j=encode(d,maps)
        assert decode(j,rows)[0]==d
        points.add(abs(j))
    # Small contiguous ranges also exercise interval aggregation and the final half-open endpoint.
    groups=[]
    for j in sorted(points):
        if groups and groups[-1][1]==j: groups[-1]=(groups[-1][0],j+1)
        else: groups.append((j,j+1))
    totals=Counter()
    for lo,hi in groups:
        counts=Counter({k:0 for k in ('affine','inconsistent','hits','expanded','lifted')})
        dims=Counter()
        hits=set()
        traces=[]
        for j in range(lo,hi):
            d,iv=decode(j,rows)
            e=rotate(iv,72)
            assert encode(d,maps)==j and encode(e,maps)==-j and (d==e)==(j==0)
            c,q=rotate(d,-36),rotate(e,-36)
            origin=(c&q).bit_count()
            assert (c.bit_count()*q.bit_count()-origin)%4==0
            assert (((d^H)&(e^H))%2**36).bit_count()%2==0
            r,sols=reference_fiber(d,rng)
            q,peer=reference_fiber(e,rng) if j else (r,sols)
            assert r==q and {(e%2**36,t,s) for _,s,t in sols}==peer
            ok,dim=r
            counts['affine' if ok else 'inconsistent']+=1
            if ok:
                dims[dim]+=1
                counts['lifted']+=1<<dim
            counts['hits']+=len(sols)
            counts['expanded']+=len(peer) if j else 0
            hits.update(sols|peer)
            traces.append((d%2**36,ok,dim))
        for i,binpath in enumerate(binaries):
            native_check(binpath,table,lo,hi,(counts,dims,hits,traces),i==0)
        totals.update(counts)
    for b in binaries:
        native_check(b,table,LAST+1,LAST+1,
                     (Counter({k:0 for k in ('affine','inconsistent','hits','expanded','lifted')}),{},set(),[]),False)
    return dict(target_length=146,all_CRT_table_rows=4*511,representative_folds=len(points),
                ranges=len(groups),raw_random_palindromes=random_count,random_nonunits=nonunit,
                full_fibers_including_reciprocals=2*len(points)-1,counts=dict(totals),
                table_sha256=hashlib.sha256(table.read_bytes()).hexdigest(),
                source_sha256=hashlib.sha256((HERE/'folded73.cpp').read_bytes()).hexdigest(),
                reviewer_source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                binary_sha256=[hashlib.sha256(p.read_bytes()).hexdigest() for p in binaries])


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('table',type=Path)
    cli.add_argument('binary',nargs='+',type=Path)
    cli.add_argument('--random',type=int,default=256)
    arg=cli.parse_args()
    print(json.dumps(audit(arg.table.resolve(),[b.resolve() for b in arg.binary],arg.random),sort_keys=True))
