"""Verify the single-word exclusion for the multipliers -1 and 10.

For --inverted, replay all 61 inputs with both sign searches. This
module also solves the final projected partner problem from scratch.
"""
from collections import Counter,defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json

from circle import realnorm
from four_swaps import symbol,valuation
from inversion import corr, ODD, COLS
from lift import project,check
from r6partners import control,partner,expand
from separation import primality

if not __debug__:
    raise SystemExit("Run without Python optimization.")

E=Path(__file__).resolve().parents[1]/'evidence'
COS=(E/'cosines.txt').read_bytes().rstrip()+b'\n'
C=list(map(int,COS.split()[1:]))
BOOK='3132c1365d6c789b4f1b8bd07e1875998e2864b08c05579d6609b508c398c526'
TERMINAL='234666'
LUCAS={'8137733': [2,[2,2,2034433]], '2034433': [5,[2]*8+[3,3,883]],
       '31280010117829937683': [2,[2,3,31,37,2519947,1803685483]],
       '2519947': [2,[2,3,3,11,11,13,89]], '1803685483': [3,[2,3,3,3,3,3,17,43,5077]]}


def read():
    src=(E/'inverted.json').read_bytes()
    assert sha256(src).hexdigest()==BOOK
    return json.loads(src)


def center(a):
    assert a%6 in (1,5)
    return 1 if a%6==1 else -1


def triple(s):
    for x,y in product(range(-21,22,2),repeat=2):
        z=s-x-y
        if abs(z)<=21:yield x,y,z


def energy(x):
    return sum(v*v for v in x)


def profiles():
    out=Counter()
    for s in (-13,-5,3,11):
        u=(1-s)//2
        t=446-s*s-2*u*u
        T=[v for v in triple(1) if tuple(sorted(v))==v and energy(v)==t]
        assert len(T)==1
        rows=defaultdict(list)
        for a in (-11,1,13):
            b=(s-a)//2
            if b not in ODD:continue
            for p,q,r in triple(u):
                if not {p,q,r}.issubset(ODD) or min((q,r,p),(r,p,q))<(p,q,r):continue
                x=(a,p,q,b,r,r,b,q,p)
                if energy(x)>585 or sum(map(center,x))!=1:continue
                c,*d=corr(x)
                rows[594-c].append((tuple(-74-v for v in d),x))
        if not rows:continue
        h,k,l=T[0]
        cols=defaultdict(list)
        for c in triple(l):cols[energy(c)].append(c)
        for a in triple(h):
            m=energy(a)
            for b in triple(k):
                t=m+energy(b)
                for e,items in rows.items():
                    for c in cols.get(e-t,()):
                        y=sum(zip(a,b,c),())
                        ys=corr(y)[1:]
                        for z,x in items:
                            if z==ys:
                                check(list(x),list(y))
                                out[x[:5]]+=1
    assert len(out)==21 and sum(out.values())==168
    assert Counter(x[0]+2*x[3] for x in out)=={3:9,11:5,-13:7}
    return out


@cache
def volume(x):
    # Sum of the first six 0-class entries and total count of |3|.
    q=Counter({(0,0):1})
    for b in x:
        d=Counter()
        for u in COLS:
            if sum(u)!=2*int(b)-9:continue
            n=sum(abs(a)==3 for a in u)
            for (s,k),v in q.items():
                if k+n<=9:d[s+u[0],k+n]+=v
        q=d
    return sum(v for (s,k),v in q.items() if s in (0,2,-2))


def canonical(w):
    return min(tuple(w),tuple(w[i*73%333]for i in range(333)))


def inspect(row,idx,x,shapes):
    assert len(row)==333 and set(row)=={-1,1} and sum(row)==1
    assert all(row[i]==row[-i]==row[10*i%333] for i in range(333))
    d=shapes[idx];assert project(row,9)==d+d[:0:-1]
    m=project(row,37)
    assert m[0]==1 and all(m[pow(2,i,37)]==2*int(x[i%6])-9 for i in range(36))
    assert max(abs(sum(t*C[i*j%333]for j,t in enumerate(row)))for i in range(1,167))<=25851000
    return canonical(row)


def decode(line,x,shapes):
    tag,k,id,w,h,m=line.split()
    assert (tag,k)==('hit',x) and len(w)==18 and set(w)<=set('0123')
    id,h,m=map(int,(id,h,m))
    assert 0<=id<21 and 0<=h<4**6 and 0<=m<4**12
    d=shapes[id]
    X=d+d[:0:-1]
    v={(r,0):center(X[r])for r in range(9)}
    for i in range(6):
        for t in range(3):
            a=2*int(w[3*i+t])-3
            j=pow(2,i,37)
            l=(h>>(2*i) if t==0 else m>>(2*(i+6*(t-1))))&3
            assert l<3 and (abs(a)==1 or l==0)
            for z in range(3):
                b=a//3 if abs(a)==3 else a*(-1 if z==l else 1)
                for u in (1,10,26):
                    for e in (1,-1):
                        pos=(e*(int(t!=0)+3*z)%9,e*j*u*(-1 if t==2 else 1)%37)
                        assert pos not in v
                        v[pos]=b
    row=[v[i%9,i%37]for i in range(333)]
    return inspect(row,id,x,shapes)


def unpack(s,x,alt,shapes):
    *rows,summary=s.strip().splitlines()
    u,k,*v=summary.split()
    assert (u,k)==('done',x)
    data=list(map(int,v))
    assert len(data)==8-alt and len(rows)==data[-1] and all(w>=0 for w in data)
    assert data[0]==volume(''.join(sorted(x))) and data[0]>=data[1]
    hits=[]
    if not alt:
        assert data[4]<=data[2]<=2*data[4]
        hits=[decode(z,x,shapes)for z in rows]
    else:
        for r in rows:
            code,i,word=r.split()
            assert code=='row' and set(word)=={'+','-'}and 0<=int(i)<21
            hits.append(inspect([1 if u=='+'else -1 for u in word],int(i),x,shapes))
    return data,sorted(hits)


def source(book,x):
    p='\n'.join(' '.join(map(str,r)) for r in book['profiles'])
    return COS+('21\n'+p+'\n'+x+'\n').encode()


def last_test(w):
    # The two orientations by reversal cover all rotations of the
    # second margin that preserve the first. Testing both also covers
    # any action on y used in arranging the three-class totals.
    m='5543258554544'
    assert [b for a,b in pairs()if a==TERMINAL]==[m]
    results=[]
    for k in (0,6):
        y=expand([2*int(m[1+(i+k)%12])-9 for i in range(12)]+[1])
        check(project(w,37),y)
        result=list(partner(project(w,111),y,(-11,-5,17),(1,1,-1)))
        assert len(result)==1
        results+=result
    assert sorted(results)==[[243,59049,11664,194059,18862,0],
                             [243,59049,11664,195677,18970,0]]


def eliminate(x,w):
    n=realnorm(w,111)
    H={1,10,100,110,101,11}
    prove=primality(LUCAS)
    if x==TERMINAL:
        p=31280010117829937683
        for r in (3319,p):prove(r)
        assert n==3319*p and 3319%111==100 and p%111==1
        g=next(z for b in range(2,p)if (z:=pow(b,(p-1)//37,p))!=1)
        assert symbol(p,g)==11
        assert project(w,3)==[3,-1,-1]
        last_test(w)
        return
    p={'164565':17417,'364365':8137733}[x]
    prove(p)
    assert n=={'164565':2557537609576030478653,'364365':248824542449349298741}[x]
    assert n%p==0 and n%(p*p) and p%111==101 and gcd(p,111)==1
    assert 110 in {pow(p,j,111)for j in range(1,37)}
    f=next(j for j in range(1,37)if pow(p,j,111)in H)
    assert valuation(n,p)%(2*f)!=0


def pairs():
    return [s.split()for s in (E/'six-three.pairs').read_text().splitlines()]


def verify():
    b=read()
    assert sorted(map(tuple,b['profiles']))==sorted(profiles())
    assert {x for x,y in pairs()}==set(b['records']) and len(b['records'])==61
    total=Counter();other=Counter();final={}
    for x,(f,g)in b['records'].items():
        a,u=unpack(f,x,0,b['profiles']);c,v=unpack(g,x,1,b['profiles'])
        assert a[:2]+a[3:6]==c[:5] and u==v
        total.update(dict(enumerate(a)));other.update(dict(enumerate(c)))
        if u:assert len(u)==1;final[x]=u[0]
    assert set(final)=={'164565','234666','364365'}
    assert list(total.values())==[32735109,71734,602369696018,35940,302525055043,2501825893,30,3]
    assert list(other.values())==[32735109,71734,35940,302525055043,2501825893,214,3]
    assert control()==[243,59049,20601,196857,17910,1]
    for x,w in final.items():eliminate(x,w)
    print('reflection with 10',list(total.values()),list(other.values()))


def replay(cache):
    b=read()
    for x,rec in b['records'].items():
        f=cache.folder/('inverted-'+x+'.in')
        f.write_bytes(source(b,x))
        for prog,s in zip(('inverted','check_inverted'),rec):
            cache.job(prog+'-'+x,[cache.compile(prog)],stdin=f,out=s.encode())


if __name__=='__main__':verify()
