"""Fixed projected margins and integer-valued quadratic tests on graph errors.

The certificate consists of sign pairs, full-rank ternary subsystems, and
integer relations on Hermitian products. No external solver or large search
is needed to check it.
"""
import json
from collections import Counter
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
from graphs import canonical, census, power, rotate
from lift import project, check
from residuals import mod3_rank, determinant

if not __debug__:
    raise SystemExit('Run with assertions enabled.')
E=Path(__file__).resolve().parents[1]/'evidence'
DIGEST='164faa09119be127822f1e17186c166e6d54d00560a188d9dea60d616ef1b319'
ACTIONS=(121,211)
POWERS=(64,172)
INDICES=[(37*i+297*pow(2,j,37))%333 for i in (1,4)for j in range(12)]


def read():
    b=(E/'profile-quadratics.json').read_bytes()
    assert sha256(b).hexdigest()==DIGEST
    return json.loads(b)


def bits(a):
    assert len(a)==333 and sum(a)==1 and set(a)=={-1,1}
    return sum(1<<i for i,x in enumerate(a)if x<0)


def lags(a):
    b=bits(a)
    return [(b&((b|b<<333)>>i)).bit_count()for i in range(333)]


def codes(pair):
    assert type(pair)is list and len(pair)==2
    assert all(type(s)is str and set(s)=={'+','-'}for s in pair)
    return [[1 if c=='+'else -1 for c in s]for s in pair]


def seeds(pair,h,short,long):
    # Literal graph action. Verify the two margins and the fixed lag tests.
    sides=codes(pair)
    bags=[]
    for i,w in enumerate(sides):
        assert all(w[j*h%333]==w[j]for j in range(333))
        assert project(w,9)==short[i]and project(w,111)==long[i]
        a=lags(w)
        bag=[]
        for j,k in product(range(3),repeat=2):
            v=rotate(w,j,k)
            assert all(v[t*h%333]==v[t]for t in range(333))
            assert project(v,9)==short[i]and project(v,111)==long[i]
            b=lags(v)
            assert a[::3]==b[::3]
            bag.append(b)
        bags.append(bag)
    d=[x+y-165 for x,y in zip(bags[0][0],bags[1][0])]
    assert d[0]==167 and all(d[i]==0 for i in range(1,333)if not i%3 or not i%37)
    for r,s in product(*bags):
        assert all(r[j]+s[j]==165 for j in range(37,333,37))
        e=tuple(r[j]+s[j]-165 for j in INDICES)
        assert any(e),'Check these signs for a solution'
        yield e


def quad(z):
    return (1,*z,*(x*(x-1)//2 for x in z),
            *(z[i]*z[j]for i in range(24)for j in range(i)))


def herm(z):
    out=[1]
    for i in range(12):
        a,b=z[i],z[i+12]
        for j in range(i+1):
            c,d=z[j],z[j+12]
            out.append(a*(c+d)+b*d)
            if j<i:out.append(a*d-b*c)
    return out


def moment(x):
    a,b=x[:12],x[12:]
    return b+tuple(-p-q for p,q in zip(a,b))


def linear(pts,ids):
    assert len(ids)==len(set(ids))==13 and all(type(j)is int and 0<=j<72 for j in ids)
    bases=[pts[81*j]for j in ids]
    minors=[]
    for k in range(13):
        rows=[v for t,w in enumerate(bases)if k!=t for v in [w,moment(w)]]
        minors.append(determinant(rows))
    assert gcd(*minors)==1


def equations(pts,m):
    linear(pts,m['linear'])
    def select(ids,n):
        assert type(ids)is list and len(ids)==n and len(set(ids))==n
        assert all(type(i)is int and 0<=i<len(pts)for i in ids)
        return [pts[i]for i in ids]
    assert mod3_rank(map(quad,select(m['mod3'],325)))==325
    a=0
    for ids,k,weights in m['relations']:
        assert type(k)is int and k>0
        assert len(weights)==145 and all(type(j)is int for j in weights)
        rows=[herm(w)for w in select(ids,145)]
        assert [sum(x*t for x,t in zip(c,weights))for c in zip(*rows)]==[k]+144*[0]
        a=gcd(a,k)
    assert a>0
    while a%3==0:a//=3
    assert a==1


def header(p,short,long):
    for x,y in (short,long):
        check(x,y)
        assert power(x)==p
    squares={j*j%37 for j in range(1,37)}
    for j,w in enumerate(long):
        assert project(w,3)==project(short[j],3)
        assert project(w,37)==[1]+[(-1)**j*(3 if k in squares else -3)for k in range(1,37)]
        assert all(w[10*i%111]==w[i]for i in range(111))
        # A multiplier fixing the projection acts after centering.
        c=sum(i*x for i,x in enumerate(w))%111
        z=w[c:]+w[:c]
        assert [u for u in range(1,111)if gcd(u,111)==1 and
                all(z[u*t%111]==z[t]for t in range(111))]==[1,10,100]


def verify():
    jobs=read()
    assert len(jobs)==48
    required=census()
    count=Counter()
    longproj={};profiles={h:set()for h in ACTIONS}
    orders={h:set()for h in ACTIONS}
    total=relations=0
    for rec in jobs:
        h,p=rec['action'],rec['power']
        assert h in ACTIONS and p in POWERS
        count[p,h]+=1
        assert len(rec['inputs'])==72
        seed=codes(rec['inputs'][0])
        short,long=([project(w,k)for w in seed]for k in (9,111))
        header(p,short,long)
        assert longproj.setdefault(p,long)==long
        profiles[h].add(tuple(canonical(w)for w in short))
        orders[h].add(tuple(tuple(w)for w in short))
        pts=[e for pair in rec['inputs'] for e in seeds(pair,h,short,long)]
        assert len(pts)==5832
        equations(pts,rec)
        total+=len(pts);relations+=len(rec['relations'])
    assert count==Counter({q:12 for q in product(POWERS,ACTIONS)})
    assert orders[121]==orders[211] and len(orders[121])==24
    assert profiles[121]==profiles[211]==required
    print('fixed projections',len(jobs),'profiles',len(required),'error arrays',total,
          'ternary ranks 325, integer relations checked',relations)


if __name__=='__main__':verify()
