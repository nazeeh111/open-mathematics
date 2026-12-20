"""Interfaces for the projection and sign tables with one prescribed action."""
from collections import defaultdict,Counter
from functools import cache
from hashlib import sha256
from itertools import product
from math import factorial
from pathlib import Path
import json
import lag_reflections as refl
import orthogonal as o
from orthogonal_extra import COS

if not __debug__:
    raise SystemExit('Run with assertions enabled.')
E=o.E
TOTAL=(3,-5,11,-13)
OTHER=((-11,-5,17),(-15,3,13),(-13,5,9),(-7,-3,11))
TAGS=((3,1),(3,-5),(-5,-5),(-5,7),(11,1),(-13,1))
BASE=(0,0,1,1,2,3)
UNITS=(1,10,26)
BOOK='5faea891eedec9571563c499df6b403ad3366e9142a540893c3088d0b7f2c79c'
NAMES=tuple(c+str(i) for c in 'fm' for i in range(6))


def mass(a):
    return a[12]+3*sum(a[:12])


def encode(a,b):
    return ''.join(str((x+3)//2)for x in a+b)


def decode(s):
    assert len(s)==26 and set(s)<={'0','1','2','3'}
    t=tuple(2*int(i)-3 for i in s)
    return t[:13],t[13:]


def shape(a,b):
    x=tuple(u+2*v for u,v in zip(a,b))
    r=min(range(12),key=lambda i:o.rot(x,i))
    a,b=o.rot(a,r),o.rot(b,r)
    return min((a,b),(o.rot(a,6),o.rot(b,6)))


def short(text):
    # Read the exact X, one Y witness and the number of Y labels.
    rows=set()
    for line in text.splitlines():
        q,h,count,*t=map(int,line.split())
        x,y=tuple(t[:9]),tuple(t[9:])
        assert 0<=q<4 and h in (-5,1,7)and count>0
        assert len(y)==9 and all(u%2 and abs(u)<=21 for u in x+y)
        assert x[1:]==x[:0:-1] and all(s%3 for s in x)
        assert sum(map(o.sign,x))==h
        assert o.sum3(x)==(TOTAL[q],)+((1-TOTAL[q])//2,)*2
        assert o.sum3(y)==OTHER[q] and o.pair(x,y)
        v=x[1],x[2],x[4]
        assert v==min(v,v[1:]+v[:1],v[2:]+v[:2])
        assert (q,x)not in rows
        rows.add((q,x))
    assert Counter(q for q,x in rows)=={0:13,1:4,2:5,3:7}
    out=defaultdict(set)
    for q,x in rows:
        u=o.sign(x[0])+2*o.sign(x[3])
        v=sum(o.sign(x[i]) for i in (1,4,7))
        out[q,x[0],u,v].add((0,x))
        if x[1]==x[2]==x[4]:
            assert q==1 and x==(-7,1,1,1,1,1,1,1,1)
            for g,t in product((1,2),(-3,3)):
                out[q,x[0],u,t].add((g,x))
    return out


def weight0(a):
    return mass(tuple(1 if x%4==3 else -1 for x in a))


def aligned():
    table=refl.book()
    fixed=[set()for _ in TAGS]
    for q,i,side in [(0,0,0),(1,1,0),(2,5,0),(3,6,1)]:
        for p in refl.read(i,table['parts'][i]):
            r=refl.parse(p[side])
            for t in range(3):
                a,b,c=r[t],r[(t+1)%3],r[(t+2)%3]
                if b==c:
                    assert mass(a)==TOTAL[q]
                    k=TAGS.index((TOTAL[q],a[12]+2*b[12]))
                    fixed[k].add(shape(a,b))
    return fixed


def parse_terms(v):
    out=tuple(tuple(a)for a in v)
    for p,k,h,i,j in out:
        assert p%37==1 and 1<=k<37 and h+i+j==0
    return out


def cases(data):
    # A variable-ideal branch may meet a fixed one. Preserve all
    # alternatives on the common projection, including the zero pair.
    options=short(data['short'])
    fixed=aligned()
    assert len(data['moving'])==6
    for k,records in enumerate(data['moving']):
        m={}
        for s,v in records:
            a,b=decode(s)
            assert (a,b)not in m and mass(a)==TAGS[k][0]
            assert mass(a)+2*mass(b)==1 and a[12]+2*b[12]==TAGS[k][1]
            assert (a,b)==min((a,b),(o.rot(a,6),o.rot(b,6)))
            m[a,b]={(parse_terms(y),parse_terms(p))for y,p in v}
            assert m[a,b] and len(v)==len(m[a,b])
        for a,b in fixed[k]:
            m.setdefault((a,b),set()).add(((),()))
        for branch in 'fm':
            pool=fixed[k] if branch=='f'else set(m)-fixed[k]
            words=sorted((a,b,g,x) for a,b in pool
                         for g,x in options[BASE[k],weight0(a),a[12],b[12]])
            yield branch+str(k),words,m


def sign_bytes(words,start,stop):
    return COS+b''.join((' '.join(map(str,[i,*a,*b,g,*x]))+'\n').encode()
              for i,(a,b,g,x) in enumerate(words[start:stop],start))


def read():
    raw=(E/'one-projections.json').read_bytes()
    assert sha256(raw).hexdigest()==BOOK
    return json.loads(raw)


@cache
def multinomial(a):
    if min(a)<0:return 0
    z=factorial(sum(a))
    for t in a:z//=factorial(t)
    return z


@cache
def visits(first,second,g,x):
    # A separate count before the Fourier cut, without a sign search.
    assert weight0(first)==x[0]and mass(first)==x[0]+2*x[3]
    plus=second[:12].count(1)
    minus=second[:12].count(-1)
    if g:
        assert second[12] in (-3,3)
        assert all(x[r]*3==mass(second)for r in (1,4,7))
        return 3**max(0,plus+minus-1)
    u=tuple(o.sign(x[r])for r in (1,4,7))
    assert sum(u)==second[12]
    common=3*sum(1 if v>0 else -1 for v in second[:12])
    d=[common+t-x[r]for r,t in zip((1,4,7),u)]
    assert all(v%6==0 for v in d)
    d=[v//6 for v in d]
    assert sum(d)==plus-minus
    count=0
    for i in range(plus+1):
        for j in range(plus+1-i):
            a=(i,j,plus-i-j)
            count+=multinomial(a)*multinomial(tuple(t-v for t,v in zip(a,d)))
    return count


def blocks(words,summary):
    size,total,count,full,marks=summary
    assert len(words)==size and len(full)==64
    assert len(marks)==(size+127)//128
    before=after=0
    for j,(n,r,h)in enumerate(marks):
        start,stop=j*128,min(size,(j+1)*128)
        assert n==sum(visits(*s)for s in words[start:stop])
        assert 0<=r<=n and len(h)==64
        before+=n
        after+=r
        yield start,stop,n,r,h
    assert (before,after)==(total,count)


def spectra(state,name,words,summary):
    # Count labelled assignments. Different labels can yield one spectrum.
    h=sha256()
    for start,stop,n,r,expected in blocks(words,summary):
        key=f'one-sign-{name}-{start}'
        f=state.folder/(key+'.in')
        f.write_bytes(sign_bytes(words,start,stop))
        out=state.job(key,[state.compile('one_sign')],stdin=f)
        raw=out.read_bytes()
        assert sha256(raw).hexdigest()==expected
        tail=f'done {stop-start} {n} {r}\n'.encode()
        assert raw.endswith(tail) and raw.count(b'\n')==r+1
        body=raw[:-len(tail)]
        h.update(body)
        # A second solver constructs two half-lists and joins the row sums.
        short=b''.join(b' '.join(line.split(b' ',3)[:3])+b'\n'for line in body.splitlines())+tail
        state.job('check-'+key,[state.compile('check_one_sign')],stdin=f,out=short)
        yield from body.splitlines()
    assert h.hexdigest()==summary[3]


def verify(state=None):
    data=read()
    if state is not None:
        state.job('one-short',[state.compile('one_short')],out=data['short'].encode())
    sizes=Counter()
    for name,words,m in cases(data):
        summary=data['sign'][name]
        sizes['projections']+=len(words)
        for _,_,n,r,_ in blocks(words,summary):
            sizes['visits']+=n
            sizes['survivors']+=r
        if state is not None:
            assert sum(1 for _ in spectra(state,name,words,summary))==summary[2]
    assert sizes==dict(projections=25094,visits=320060607,survivors=762109)
    print('One prescribed action, supplied lower alternatives',dict(sizes),flush=True)


if __name__=='__main__':verify()
