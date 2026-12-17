#!/usr/bin/env python3
"""Small independent checks for the length-170 packet. Only stdlib, no imports
from the search. Usage: python3 verify.py path/to/directory/with/the/three/tables
Pass --native DIRECTORY for compiled programs rows16, rowsPair columns and pivots.
Pass --logs to audit all three row summaries in the table directory.
"""
from argparse import ArgumentParser
from collections import Counter
from math import gcd, prod
from pathlib import Path
from random import Random
import subprocess

if not __debug__:
    raise RuntimeError('Assertions must be enabled')

def mul(a,b):
    out=0
    while a:
        out ^= b << ((a & -a).bit_length()-1)
        a &= a-1
    return out

def rem(a,b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def inverse(a,b):
    # Solve a*x=1 mod b by accumulating a row basis of the multiples z^i*a.
    piv={}
    v=rem(a,b)
    for i in range(b.bit_length()-1):
        r,w=v,1<<i
        while r and r.bit_length() in piv:
            y,z=piv[r.bit_length()]
            r,w=r^y,w^z
        if r==1: return w
        if r: piv[r.bit_length()]=r,w
        v=rem(v<<1,b)
    return None

def perm(x,m,u,b=0):
    return sum(((x>>i)&1) << ((u*i+b)%m) for i in range(m))

def cycles(m,u):
    """Choose successive representatives j, u*j, ..., until the orbit closes."""
    left=set(range(1,m))
    while left:
        j=min(left)
        orbit={}
        i=j
        while i not in orbit:
            orbit[i]=orbit[-i%m]=len(orbit)//2
            i=2*i%m
        k=j
        size=0
        while k in left:
            left.difference_update((s*pow(u,size,m))%m for s in orbit)
            k=k*u%m
            size+=1
        yield len(orbit)//2, size, orbit[k]

def formula(m,u):
    ans=1
    for a,b,h in cycles(m,u):
        f=gcd(a,h)
        ans *= 1+(1<<b)*((1<<(f-(a//f)%2))-1)
    return ans

def factors85(u):
    # The 85th roots live in GF(256). Power table over the binary polynomial
    # x^8+x^4+x^3+x^2+1. Check that x cycles through every nonzero element.
    ex=[1]
    for _ in range(254): ex.append(rem(ex[-1]<<1,0x11d))
    assert len(set(ex))==255 and 0 not in ex and rem(ex[-1]<<1,0x11d)==1
    log={v:i for i,v in enumerate(ex)}
    for a,b,h in cycles(85,u):
        choices=Counter(ex[i]^ex[-i] for i in range(255) if i*((1<<a)-1)%255==0)
        yield sum(n**b for w,n in choices.items() if not w or log[w]*((1<<h)-1)%255==0)

def table(path,u):
    m=85
    H=(1<<m)-1
    K=(1<<m)+1
    lengths=sorted(factors85(u),reverse=True)
    assert prod(lengths)==formula(m,u)
    def cyclic(x,y): return rem(mul(x,y),K)
    entries=[]
    for line in path.read_text().splitlines():
        a,b,c,d=(int(x,16) for x in line.split())
        assert 0<=a<1<<21 and 0<=b<1<<64 and 0<=c<1<<21 and 0<=d<1<<64
        entries.append((a<<64|b,c<<64|d))
    assert len(entries)==sum(lengths)
    components=[H]
    rows=[]
    for n in lengths:
        row,entries=entries[:n],entries[n:]
        assert row==[(b,a) for a,b in row[::-1]]
        assert len(set(a for a,b in row))==n
        idem=row[n//2][0]
        assert idem and cyclic(idem,idem)==idem and all(not cyclic(idem,t) for t in components)
        components.append(idem)
        for a,b in row:
            # Reversal order also checks each b in the first coordinate.
            assert a==perm(a,m,-1) and a==cyclic(idem,a)
            assert cyclic(a,b)==idem and a^b==perm(a^b,m,u)
        rows.append(row)
    whole=0
    for t in components: whole ^= t
    assert whole==1
    # Multiplication by each idempotent recovers its chosen digit. The map
    # to d is therefore injective, and equality with the count proves coverage.
    return rows

def unrank(rows,x):
    d=e=(1<<85)-1
    for row in rows:
        x,i=divmod(x,len(row))
        a,b=row[i]
        d,e=d^a,e^b
    assert not x
    return d,e

def solve(cols,target):
    # Reduced row echelon form. Each equation has its constant as the high bit.
    n=len(cols)
    equations=[sum((w>>i&1)<<k for k,w in enumerate(cols+[target])) for i in range(n)]
    piv=[]
    for i in range(n):
        p=next((r for r in equations[len(piv):] if (r>>i)&1),None)
        if p is None: continue
        equations.remove(p)
        equations=[r^p if r>>i&1 else r for r in equations]
        equations.insert(len(piv),p)
        piv.append(i)
    free=[i for i in range(n) if i not in piv]
    if (1<<n) in equations: return len(free),[]
    assert len(free)<12, 'Sample nullity exceeds bounded check'
    xs=[]
    for y in range(1<<len(free)):
        x=(1<<n)|sum(((y>>i)&1)<<j for i,j in enumerate(free))
        for j,r in zip(piv,equations):
            x |= ((x&r).bit_count()%2)<<j
        xs.append(x^(1<<n))
    return len(free),xs

def sample(d,e):
    m=85
    J=(1<<170)-1
    K=(1<<85)+1
    top=1<<169
    c=42
    D,E=rem(d<<c,K),rem(e<<c,K)
    assert rem(mul(d,e),K)==1
    def defect(bits):
        # Direct normalized S and polynomial division T=t/S modulo J, with
        # no section, infinitesimal variations or native product code.
        s=1|(bits<<1)
        for j in range(c): s |= ((1^((s^D)>>j))&1)<<(m-1-j)
        s |= (s^D)<<m
        t=rem(inverse(s,J)<<169,J)
        if not t&1: t ^= J
        assert rem(s,K)==D and rem(t,K)==E
        for w in (s,t): assert w^perm(w,170,-1,-1)==J
        f=mul(s,t)^mul(s&t,J)^top
        assert not rem(f,J)
        return f
    def project(f):
        return (rem(f,mul(K,mul(K,K)))>>170)&((1<<c)-1)
    rhs=project(defect(0))
    cols=[rhs^project(defect(1<<i)) for i in range(c)]
    y=0
    for v in cols: y ^= v
    assert project(defect((1<<c)-1))==rhs^y
    dim,xs=solve(cols,rhs)
    for x in xs:
        f=defect(x)
        assert not rem(f,mul(K,mul(K,K)))
        assert f&((1<<c)-1), 'low-42 survivor on this sample'
    return dim,len(xs)

def audit_logs(root,u,total):
    lines=(root/f'axis{u}.log').read_text().splitlines()
    end,prev=total//2,0
    for line in lines[:-3]:
        tag,a,b,l,h=line.split()
        assert tag=='part' and int(a)==end<int(b)<=total and int(l)>=prev and int(h)==0
        end,prev=int(b),int(l)
    assert end==total
    assert lines[-3]==f'total {total//2} {total} {total-total//2} {prev} 0'
    a,b=([int(x) for x in t.split()[1:]] for t in lines[-2:])
    assert len(a)==len(b)==43 and sum(a+b)==total-total//2
    assert sum(x<<k for k,x in enumerate(a))==prev
    print('  contiguous log and histograms',end-total//2,prev)

def native(root,u,path,start,expected):
    end=start+len(expected)
    counts=Counter((int(l==0),d) for d,l in expected)
    lines=[f'total {start} {end} {end-start} {sum(l for d,l in expected)} 0']
    for flag,label in enumerate(('consistent','inconsistent')):
        lines.append(label+' '+' '.join(str(counts[flag,i]) for i in range(43)))
    def check(args):
        res=subprocess.run(list(map(str,args)),capture_output=True,text=True,check=True)
        out=res.stdout.splitlines()
        assert out[-3:]==lines, (args,out,lines)
        return out
    out=check([root/('rows16' if u==16 else 'rowsPair'),path,start,end,'trace'])
    assert out[:-4]==[f'lift {start+i} {int(l==0)} {d}' for i,(d,l) in enumerate(expected)]
    for extra in [[],['--slow']]:
        assert check([root/'columns',path,u,start,end,*extra])==lines
    assert check([root/'pivots',path,u,start,end,'check'])==lines

def small():
    tests=0
    for m in range(3,20,2):
        c=m//2
        K=(1<<m)+1
        deltas=[]
        for i in range(1<<c):
            d=1^(i<<1)^perm(i<<1,m,-1)
            e=inverse(d,K)
            if e: deltas.append(d^e)
        units=[u for u in range(m) if gcd(u,m)==1]
        for u in units:
            assert sum(x==perm(x,m,u) for x in deltas)==formula(m,u)
            tests+=1
        if m>=5:
            for x in set(deltas):
                extra=any(x==perm(x,m,u) for u in units if u not in (1,m-1))
                assert extra or all(x!=perm(x,m,1,j) for j in range(1,m))
    assert {u for u in range(2,84) if u*u%85 in (1,84)}=={13,16,38,47,69,72}
    print('small fixed-count tests',tests)

def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('root',type=Path)
    ap.add_argument('--native',type=Path)
    ap.add_argument('--logs',action='store_true')
    args=ap.parse_args()
    small()
    for u in (16,13,38):
        path=args.root/f'table{u}'
        rows=table(path,u)
        total=prod(map(len,rows))
        start=total//2
        assert unrank(rows,start)==(1,1)
        print('axis',u,'digits',list(map(len,rows)),'ordered',total,'unordered',start+1,flush=True)
        if args.logs: audit_logs(args.root,u,total)
        rng=Random(u)
        batch=[]
        for x in list(range(start,start+8))+[0,total-1]+[rng.randrange(start,total) for _ in range(4)]:
            d,e=unrank(rows,x)
            assert unrank(rows,total-1-x)==(e,d)
            batch.append(sample(d,e))
        print('  samples',len(batch),'lifts',sum(k for _,k in batch),'nullity/number',batch,flush=True)
        if args.native:
            native(args.native.resolve(),u,path,start,batch[:8])
            print('  row trace, both column variants and pivots agree',flush=True)

if __name__=='__main__': main()
