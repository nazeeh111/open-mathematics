"""Residue character at 3 using short witnesses for the Jacobi sums."""
from functools import cache
from math import isqrt

if not __debug__:
    raise SystemExit("Run without Python optimization.")

# Cyclic convolution before reduction has coefficients at most 36*4.
# Thus the packed base-256 multiplication has no carries.
def put(a):
    return int.from_bytes(bytes(((x-(a[36] if len(a)>36 else 0))%3 for x in a[:36])),'little')
def mul(a,b):
    r=(a*b).to_bytes(74,'little')
    return put([r[i]+r[i+37]for i in range(37)])
def power(a,e):
    x=1
    while e:
        if e%2:x=mul(x,a)
        a=mul(a,a);e//=2
    return x
def sub(a,d):
    w=[0]*37
    for i,x in enumerate(a):w[i*d%37]+=x
    return put(w)
def e(i):return pow(2,i,37)
qr={e(2*i)for i in range(18)}
idempotent=put([-int(i in qr)for i in range(37)])
assert mul(idempotent,idempotent)==idempotent and idempotent not in (0,1)
L=(3**18-1)//19
for i in range(2,36):
    g=mul(idempotent,power(1+256+256**i,L))
    if g not in (0,idempotent):break
p19={mul(idempotent,power(g,j)):j for j in range(19)}
assert len(p19)==19 and power(g,19)==idempotent
def logs(x):
    return tuple(p19[mul(idempotent,power(sub(x,d),L))] for d in [1,2])
@cache
def active(k):
    a=[k[-1]]*37
    for i in range(36):a[e(i)]=k[i%6]
    return tuple(mul(idempotent,sub(a,d))!=0 for d in (1,2))
act={d*pow(3,r,37)%37:(u,pow(3,r,19))for u,d in enumerate((1,2))for r in range(18)}
assert len(act)==36
C=[23603,8259,2537,57267,13211,26066,51738,18006,61458,52658,43997,34288,39536,40039,16969,37343,9096,-11781]
for i in range(1,37):
    assert sum((1 if (i*j)%37<=18 else -1)*c for j,c in enumerate(C,1))==524290*((i==1)-(i==36))
def conj(v,j):
    u,w=act[j%37]
    return v[u]*w%19
def transform(v):
    return tuple(sum(c*conj(v,d*j)for j,c in enumerate(C,1))%19 for d in (1,2))
def certificate(p,d,v):
    assert p%37==1 and p>37
    assert len(v)==37 and sum(v)==0 and 0<d<37
    r=1
    for a in range(2,p):
        r=pow(a,(p-1)//37,p)
        if r!=1:break
    assert r!=1 and pow(r,37,p)==1
    assert all(sum(x*y for x,y in zip(v,v[j:]+v[:j]))==p*(2*(j==0)-(j==d)-(j==37-d))for j in range(37))
    assert all(sum(x*pow(r,i*j,p)for i,x in enumerate(v))%p==0 for j in range(1,19))
    w=logs(v);h=transform(w)
    for j in (1,2,10,19,36):
        assert logs([(v[(i*pow(j,-1,37))%37])for i in range(37)])==tuple(conj(w,k*j)for k in (1,2))
    return h
def value(v,h,a,b,c):
    assert a+b+c==0
    return tuple(sum(s*conj(v,t*pow(h*k,-1,37)) for k,s in zip((1,10,26),(a,b,c)))%19 for t in (1,2))
def item(s):
    y=s.split();assert y[0]=='y' and len(y[6])==13
    d,x=[tuple(map(int,y[i:i+7]))for i in (7,14)]
    p=iter(map(int,y[21:]))
    d0,x0=next(p),next(p)
    def read():
        return [tuple(tuple(next(p)for j in range(5))for i in range(next(p)))for _ in range(next(p))]
    left=read();right=read()
    assert not list(p)
    return (int(y[1]),int(y[2]),int(y[3]),y[6]),d,x,d0,x0,left,right
def primal(lines):
    h=set()
    for s in lines:
        if not s.startswith('y '):continue
        *_,u,v=item(s)
        h.update(p for z in (u,v)for b in z for p,*a in b)
    return sorted(h)
def bind(table):
    # Check primality independently by trial division on a sieve of small primes.
    high=isqrt(max(p for p,_,_ in table))
    good=bytearray(b'\x01')*(high+1)
    good[:2]=b'\0\0'
    for j in range(2,isqrt(high)+1):
        if good[j]:
            good[j*j::j]=b'\0'*((high-j*j)//j+1)
    primes=[i for i,b in enumerate(good)if b]
    marks={}
    for p,d,v in table:
        assert p not in marks and p%37==1
        for a in primes:
            if a*a>p:break
            assert p%a
        marks[p]=certificate(p,d,v)
    return marks
def keys(l,yes,w,marks):
    k={None} if yes else set()
    for row in l:
        vs=[value(marks[p],h,a,b,c)for p,h,a,b,c in row]
        k.add(tuple(sum(x)%19 if t else 0 for t,x in zip(w,zip(*vs))))
    return k
def pass0(t,marks):
    label,d,x,d0,x0,left,right=t
    w=active(d)
    assert w==active(x)
    u,v=keys(left,d0,w,marks),keys(right,x0,w,marks)
    z=(0,0)
    ok=bool((u&v)-{None})or (None in u and z in v)or(None in v and z in u)
    return w,ok
