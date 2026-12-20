"""Places and cubic residue coefficients in the primitive projection test."""
from pathlib import Path
from functools import cache,lru_cache
from hashlib import sha256
from itertools import product
import one_quad as quad
import one_symbols as sym
import one_factors as factors
import one_cases as cases
import quartic
import json
from math import prod

if not __debug__:
    raise SystemExit('Enable assertions.')

E=cases.E
CL={pow(2,i,37):i for i in range(36)}
LOG3=CL[3]
H=(1,10,26)
SPECIAL={47,149,211,223}


def expand(a):
    return [a[0]]+[a[1+CL[i]%6]for i in range(1,37)]


@cache
def target(a,b):
    d=[(u-v)//2 for u,v in zip(a,b)]
    r=cases.o.corr([d[12]]+[d[CL[i]%12]for i in range(1,37)])
    assert all(r[i]==r[i*10%37] for i in range(37))
    return (167-r[0],)+tuple(-r[1<<i]for i in range(6))


def lower_table(data):
    """Certify the rational prime support of all possible moving V."""
    rows=sorted({target(*cases.decode(x))for records in data['moving']for x,z in records})
    lines=(E/'one-lower.txt').read_text().splitlines()
    values={}
    for w,line in zip(rows,lines,strict=True):
        ps=tuple(map(int,line.split()))
        n=factors.norm(w)
        assert n>0 and prod(ps)==n and tuple(sorted(ps))==ps
        for p in ps:quartic.prime(p)
        values[w]=ps
    return values


def stage(tag,data):
    return {cases.decode(s)for s,u in data['moving'][int(tag[1])]}


def shifts(w,q):
    # Project onto the two residue fields. Test for divisibility
    # up to q=3 using the cube of a lift of an idempotent.
    z=expand(w)
    out=[]
    for t in (0,1):
        v=z
        for _ in range(q):
            c=[-sum(v[j-i]for i in CL if CL[i]%2==t)for j in range(37)]
            v=c
        out.append(next((j for j in range(q) if any((a-v[0])%(3**(j+1))for a in v)),q))
    return tuple(out)


def inactive(w):
    return tuple(i for i,d in enumerate(shifts(w,1))if d)


def quadratic_log(p,z):
    # a+b*w = (1-w^2 z)/(1-w z). Its norm over F_p is one.
    inv=pow(1+z+z*z,-1,p)
    a=(1+2*z)*inv%p
    b=(2*z+z*z)*inv%p
    n=(p+1)//3
    x,y=1,0
    for bit in bin(n)[2:]:
        x,y=(x*x-y*y)%p,(2*x*y-y*y)%p
        if bit=='1':
            x,y=(x*a-y*b)%p,(y*a+(x-y)*b)%p
    assert (x*x+y*y-x*y)%p==1
    return ((1,0),(0,1),(p-1,p-1)).index((x,y))


@lru_cache(maxsize=12000)
def table(p):
    if p%37 in (6,31):
        return (),(),quad.cubic(p)[1]
    assert p%37 in (1,36)
    s=sym.real_root(p,37)
    t=s
    periods=[0]*6
    a=[];b=[]
    if p%3==1:
        w=sym.root(p,3)
        v=w*w%p
        e=(p-1)//3
        lookup={1:0,w:1,v:2}
    if p%37==1:z=sym.root(p,37)
    for j in range(18):
        periods[j%6]+=t
        if p%3==1:b.append(lookup[pow(t,e,p)])
        if p%37==1:
            if p%3==1:
                num=(1-w*z)*pow(1-v*z,-1,p)%p
                a.append((lookup[pow(num,e,p)]+2*e)%3)
            else:
                a.append((quadratic_log(p,z)+(p*p-1)//3)%3)
            z=z*z%p
        t=(t*t-2)%p
    assert t==s and (1+sum(periods))%p==0
    return tuple(x%p for x in periods),tuple(a),tuple(b)


def offsets(p,w):
    if p%37 in (6,31):return quad.locations(p,w)
    v=table(p)[0]
    return [i for i in range(6) if (w[0]+sum(x*v[(i+j)%6]for j,x in enumerate(w[1:])))%p==0]


@lru_cache(maxsize=18000)
def columns(p,j,m):
    # The input pair is (u_1-u_0,u_2-u_0), or its v counterpart.
    # Taking the next valuation minus the present one gives (a,b-a,-b).
    t=table(p)[m]
    if not t:return ()
    def v(i):
        s=(i+j)%36
        return -t[s-18]if m==1 and s>=18 else t[s%18]
    return tuple(tuple((v(i+h)-v(i+k))%3 for i in range(18))
                 for h,k in [(0,24),(24,12)])


@cache
def bases(mask,m):
    if not mask:return ()
    # Columns dual to the two possible linear conditions at each
    # inactive place. Coordinates are in the augmentation ideal.
    t=[0]*37
    for j in range(37):
        if m==1:
            t[j]-=j
            t[(j+1)%37]-=j
        else:
            for k in (2,4):t[(6*j+k)%37]+=2*(-1)**j
    fields=[]
    for b in mask:
        core=[[sum(t[(k-i)*pow(2,-r,37)%37]for i in CL if CL[i]%2==b)%3
              for r in range(18)]for k in range(37)]
        fields.extend(core)
    return tuple(map(tuple,fields))


def add(a,b,k=1):
    return tuple((x+k*y)%3 for x,y in zip(a,b))


def reduce3(v,basis):
    for i,r in basis:
        if v[i]:v=add(v,r,-v[i])
    return v


def extend(basis,cols):
    h=list(basis)
    for v in cols:
        a=reduce3(v,h)
        if not any(a):continue
        i=next(j for j,x in enumerate(a)if x)
        h.append((i,a if a[i]==1 else tuple(-x%3 for x in a)))
    return tuple(h)


@cache
def restricted(mask,m):
    return extend((),bases(mask,m))


@lru_cache(maxsize=4000)
def neighbor(w,ps):
    # The logarithmic derivative of the lower V may be unknown.
    # Include independent columns for every possible lower divisor.
    out=[]
    for p in sorted(set(ps)):
        if not (p%37 in (6,31)or (p%3==1 and p%37 in (1,36))):continue
        js=offsets(p,w)
        assert js
        for j in js:out.extend(columns(p,(j-LOG3)%36,2))
    return extend((),out)


@cache
def bridge(c):
    h=[0]*18
    for p,r,a,b,d in c:
        assert a+b+d==0
        j=CL[r]
        # The pair of valuation differences is (a,-d).
        for l,k in [(j,1),((j-LOG3)%36,-1)]:
            x,y=columns(p,l,1)
            h=add(add(h,x,k*a),y,-k*d)
    return tuple(h)


def signs(word,k):
    a,b,g,x=word
    assert 0<=k<3**12
    u=k
    c=[int((u//3**i)%3)for i in range(12)]
    assert all(t==0 or abs(v)==1 for t,v in zip(c,b[:12]))
    if g:
        i=next((i for i,z in enumerate(b[:12])if abs(z)==1),None)
        assert i is None or not c[i]
    cols=[]
    for j in range(37):
        l=CL[j]%12 if j else 12
        r=[0]*9
        r[0]=1 if a[l]%4==3 else -1
        r[3]=r[6]=(a[l]-r[0])//2
        for i in (1,4,7):
            if not j:
                y=b[l]//3 if g else cases.o.sign(x[i])
            elif abs(b[l])==3:y=b[l]//3
            else:
                slot=(-(CL[j]//12))%3
                y=(-1 if (c[l]+g*slot)%3==i//3 else 1)*b[l]
            r[i]=r[-i]=y
        assert sum(r[1::3])==b[l]
        cols.append(r)
    assert tuple(map(sum,zip(*cols)))==x
    assert all(cols[j][r]==cols[10*j%37][r*(1+3*g)%9]for j in range(37)for r in range(9))
    return cols


def lifts(p,e,word,code,js):
    """Evaluate the sign complement at trace roots over p^e without a field database."""
    g=word[2]
    col=signs(word,code)
    M=p**e
    def lift(n):
        u=sym.real_root(p,n)
        # Raise the two reciprocal roots to a p-power. Check the
        # lifted trace directly by the relevant period polynomial.
        r=sym.trace(u,M,M)
        assert r%p==u and sym.trace(r,n,M)==2
        if n==37:assert not (1+sum(sym.trace(r,i,M)for i in range(1,19)))%M
        else:assert (r*r*r-3*r+1)%M==0
        return r
    z,y=lift(37),lift(9)
    def value(x,j):
        d=[1]+[sym.trace(y,(i*pow(4,x,9))%9,M)for i in range(1,5)]
        a=[sum(v for v,t in zip(d,r)if t<0)%M for r in col]
        v=167-sum(q*q for q in a)
        b=sym.trace(z,pow(2,j,37),M)
        for l in range(1,19):
            v-=sym.trace(b,l,M)*sum(q*t for q,t in zip(a,a[l:]+a[:l]))
        return v%M
    out=[]
    for j in js:
        for i in range(3):
            k=value(i,j)
            if k%p:continue
            assert k==value(i+g,j+24)==value(i+2*g,j+12)
            m=sum(k%p**r==0 for r in range(1,e+1))
            out.append((p,j,i,m))
    assert sum(m for _,_,_,m in out)==e
    return out


def places(w,weak,word,code,force=False):
    ans=[]
    for p,e,f in weak:
        if p in SPECIAL:
            assert e==f==3
            continue
        assert (p%333 in (1,73,260) and f==1)or (p%333 in (80,154,179,253) and e==f==2)
        js=offsets(p,w)
        assert 0<len(js)<=e//f
        if f==2 or not force and len(js)==e:
            ans.extend((p,j,-1,1)for j in js)
        else:
            ans.extend(lifts(p,e,word,code,js))
    return ans


@lru_cache(maxsize=8000)
def lower_u(opt):
    return tuple(sorted({add(bridge(y),bridge(p))for y,p in opt}))


def prepare(w,n,labels,word,choices,moving,low):
    mask=inactive(w)if n%3==0 else ()
    g=word[2]
    assert all(v[0]not in SPECIAL for v in labels)
    opts=tuple(sorted(choices))
    assert opts
    nu=restricted(mask,1)
    nv=restricted(mask,2)
    low_u=lower_u(opts)
    if moving:
        d=target(*word[:2])
        assert inactive(d)==mask
        nv=extend(nv,(r for i,r in neighbor(d,low[d])))
    else:
        assert opts==(((),()),)
    return mask,nu,low_u,nv


def positions(labels,m):
    if m==1:return [t for t in labels if t[0]%37==1]
    return [t for t in labels if t[0]%3==1 or t[0]%37 in (6,31)]


def rank_pass(labels,m,restrict):
    pos=positions(labels,m)
    if not pos:return True
    # When both signs of eta split, range [-2,2] may give a
    # nonzero multiple of three. Never drop those possibilities.
    if any(e>=(2 if p%333==1 else 3)for p,j,i,e in pos):return False
    a=[v for p,j,i,e in pos for v in columns(p,j,m)]
    assert len(a)==2*len(pos)
    return len(extend(restrict,a))==len(a)+len(restrict)


def initial(word,code,w,n,weak,choices,moving,low):
    labeled=places(w,weak,word,code)
    extra=[p for p,e,f in weak if p in SPECIAL]
    assert len(extra)<=1
    mask,nu,lu,nv=prepare(w,n,labeled,word,choices,moving,low)
    u=not rank_pass(labeled,1,extend(nu,lu))
    v=not rank_pass(labeled,2,nv)
    if extra:
        assert not u and (not v or extra[0]==47)
    return ('u'if u else '')+('v'if v else ''),labeled,extra
