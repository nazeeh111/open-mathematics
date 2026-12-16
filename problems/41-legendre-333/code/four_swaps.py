"""Classification of 37-margins with four sign switches in a single word."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json
from four import corr, determinant
from separation import primality
from lift import check

if not __debug__:
    raise SystemExit('Run without Python optimization.')

E=Path(__file__).resolve().parents[1]/'evidence'
DIGEST='cf6e8db77d9e9dbf46a6ba927220edda95c4135dd9d0299aff89698ee02a4159'
D=[1,1,-1,0,-1]+[0]*32


def read():
    raw=(E/'four-swaps.json').read_bytes()
    assert sha256(raw).hexdigest()==DIGEST
    return json.loads(raw)


def norm(t):
    # Multiplication by t in 1, z+1/z, ..., z^17+1/z^17.
    def value(i,j):
        return t[(i-j)%37]+(t[(i+j)%37] if j else 0)
    return determinant([[value(i,j)-value(18,j)for j in range(18)]for i in range(18)])


def valuation(x,p):
    assert x!=0
    c=0
    while x%p==0:
        x//=p
        c+=1
    return c


def apply(t,r,m):
    a=0
    for b in reversed(t):
        a=(a*r+b)%m
    return a


@cache
def symbol(p,r):
    assert r!=1 and pow(r,37,p)==1
    a=1
    for j in range(1,37):
        w=(1-pow(r,j,p))*pow(1-r,-1,p)%p
        a=a*pow(w,pow(j,4,37),p)%p
    y=pow(a,(p-1)//37,p)
    return next(k for k in range(37)if pow(r,k,p)==y)


def places(t,f):
    # Pair the reductions r, r^(-1). A self-conjugate prime, if present,
    # contributes zero to the Kummer test. We need no local parity test.
    rows=[]
    for p,e in f:
        if p%37==36:
            assert e==2
            continue
        assert p%37==1
        for j in range(2,p):
            r=pow(j,(p-1)//37,p)
            if r!=1:break
        n=p**e
        r=pow(r,p**(e-1),n)
        assert pow(r,37,n)==1 and r%p!=1
        total=0
        for j in range(1,19):
            z=pow(r,j,n)
            a=apply(t,z,n)
            assert a==apply(t,pow(z,-1,n),n)
            d=valuation(a,p) if a else e
            if d:
                rows.append((p,z,d,symbol(p,z%p)))
                total+=d
        assert total==e
    return rows


def owners(t,f):
    pts=places(t,f)
    keep=set()
    for y in product(*(range(d+1) for p,z,d,k in pts)):
        if not sum((2*j-d)*k for j,(p,z,d,k) in zip(y,pts))%37:
            keep.add(y)
    return pts,keep


def identify(v,pts):
    w=[(1-x)//2 for x in v]
    assert sum(w)==18
    out=[]
    for p,z,d,k in pts:
        m=p**d
        a=apply(w,z,m)
        out.append(valuation(a,p) if a else d)
    return tuple(out)


def normalized_shape():
    # Affine maps fixing the signed difference up to sign.
    good=[]
    for a in range(1,37):
        for b in range(37):
            for q in (1,-1):
                if all(D[(a*i+b)%37]==q*x for i,x in enumerate(D)):
                    good.append((a,b,q))
    assert good==[(1,0,1)]


def run_check(k,partners,info,prove):
    assert len(k)==37 and sum(k)==1 and sum(x*x for x in k)<=289
    assert all((x==0 if d else x%2 and abs(x)<=9)for d,x in zip(D,k))
    y,z=([x+q*d for x,d in zip(k,D)]for q in (9,-9))
    assert corr(y)==corr(z)
    t=[167*(i==0)-v for i,v in enumerate(corr([(1-x)//2 for x in y]))]
    q=norm(t)
    assert q>0 and q%37
    if type(info) is int:
        p=info
        prove(p)
        d=next(j for j in range(1,37)if pow(p,j,37)==1)
        assert d%2==0 and valuation(q,p)%d!=0 and not partners
        return q,'inert'
    assert prod(p**e for p,e in info)==q and len(set(p for p,e in info))==len(info)
    for p,e in info:
        assert e>=1
        prove(p)
    pts,cases=owners(t,info)
    seen=set()
    for x in partners:
        assert all(p%37==1 and d==1 for p,d in info)
        for r in (y,z):check(x,r)
        both={identify(x,pts),identify(x[:1]+x[:0:-1],pts)}
        assert len(both)==2 and not seen&both
        seen.update(both)
        # Lifting any columns preserves the equality of the correlations.
        # Check one sign realization directly, separately from the argument.
        lift=lambda w:[1 if i%9<(w[i%37]+9)//2 else -1 for i in range(333)]
        a,b=lift(y),lift(z)
        assert sum(a)==sum(b)==1 and corr(a)==corr(b)
        assert sum(u!=v for u,v in zip(a,b))==36
    assert cases==seen
    return q,'retained' if partners else 'symbol'


def verify():
    normalized_shape()
    data=read()
    prove=primality({str(p):[a,fac]for p,a,fac in data['lucas']})
    rows=defaultdict(list)
    for i,v in data['words']:
        rows[i].append(v)
    assert len(data['K'])==269 and len(data['words'])==6
    assert sorted(rows)==[2,33,78,239,258]
    stats=Counter()
    norms=set()
    for i,(k,t)in enumerate(data['K']):
        assert k[3]==1
        q,h=run_check(k,rows[i],t,prove)
        norms.add(q)
        stats[h]+=1
    assert len(norms)==269 and stats==dict(inert=157,symbol=107,retained=5)
    print('single-word four switches',dict(stats),'partners',len(data['words']))


def replay(cache):
    data=read()
    for t in range(-9,10,2):
        rows=['K '+' '.join(map(str,k)) for k,f in data['K'] if k[3]==t]
        n=5885598 if t==1 else 0
        rows.append(f'done {t} {n} {len(rows)}')
        cache.job(f'four-swaps-{t}',[cache.compile('four_swaps'),t],
                  stdin=E/'cosines.txt',out=('\n'.join(rows)+'\n').encode())


if __name__=='__main__':verify()
