"""Optional corroboration of the distance certificate by an exhaustive
closest-vector test. Unlike separation.py, this does not use the supplied
short vectors. Exact integer Gram determinants suffice throughout.
"""
from itertools import product
from math import prod, isqrt
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit('requires Python assertions')

def dot(a,b):
    return sum(u*v for u,v in zip(a,b))

def add(a,x,b):
    return [t+x*u for t,u in zip(a,b)]


def determinant(m):
    z=1
    a=[row[:] for row in m]
    for k in range(len(m)-1):
        pivot=a[k][k]
        if not pivot:
            raise ValueError('zero pivot')
        for i in range(k+1,len(m)):
            for j in range(k+1,len(m)):
                a[i][j]=(pivot*a[i][j]-a[i][k]*a[k][j])//z
        z=pivot
    return a[-1][-1]


def correlation(v):
    n=len(v)
    return [dot(v,v[j:]+v[:j]) for j in range(n)]


def target(x):
    t=[-z for z in correlation(x)]
    t[0]+=334
    return t


def real_norm(t):
    n=len(t)
    k=n//2
    def prod(i,j):
        return t[(i-j)%n]+(t[(i+j)%n] if j else 0)
    return determinant([[prod(i,j)-prod(k,j) for j in range(k)]for i in range(k)])


def gram(rows):
    # D[i] is the Gram determinant of the first i rows.
    # L[i][j] = D[j+1] times the Gram-Schmidt coefficient.
    d=[1]
    l=[]
    for i,a in enumerate(rows):
        b=[]
        for j in range(i+1):
            s=dot(a,rows[j])
            c=l[j] if j<i else b
            for k in range(j):
                s=(s*d[k+1]-b[k]*c[k])//d[k]
            b.append(s)
        l.append(b[:-1])
        d.append(b[-1])
    return d,l


def lll(rows):
    d,l=gram(rows)
    n=len(rows)
    k=1
    def reduce(i,j):
        m=(2*l[i][j]+d[j+1])//(2*d[j+1])
        if m:
            rows[i]=add(rows[i],-m,rows[j])
            l[i][j]-=m*d[j+1]
            for h in range(j):
                l[i][h]-=m*l[j][h]
    while k<n:
        reduce(k,k-1)
        a=l[k][k-1]
        b=d[k]
        c=(d[k-1]*d[k+1]+a*a)//b
        if 4*c>=3*b:
            for j in range(k-2,-1,-1):
                reduce(k,j)
            k+=1
            continue
        rows[k-1],rows[k]=rows[k],rows[k-1]
        l[k-1],l[k]=l[k][:-1],l[k-1]+[a]
        for i in range(k+1,n):
            u,v=l[i][k-1],l[i][k]
            l[i][k-1]=(u*a+v*d[k-1])//b
            l[i][k]=(u*d[k+1]-v*a)//b
        d[k]=c
        k=max(1,k-1)
    if gram(rows)!=(d,l):
        raise ValueError('Gram reduction')
    return d,l


def parity(rows,x,offset):
    # Solve c B = 1-x-offset over F2 with the last column removed.
    n=len(rows)
    a=[sum((rows[i][j]%2)<<i for i in range(n))+
       ((1-x[j]-offset[j])%2<<n) for j in range(n)]
    for j in range(n):
        k=next(i for i in range(j,n) if a[i]>>j&1)
        a[k],a[j]=a[j],a[k]
        for i in range(n):
            if i!=j and a[i]>>j&1:
                a[i]^=a[j]
    return [v>>n for v in a]


def search(rows,x,offset):
    n=len(rows)
    limit=325-dot(x,x)
    d,l=gram(rows+[offset])
    c=parity(rows,x,offset)
    # The first n rows span sum zero, offset has the required sum.
    assert d[-1]*(n+1)==d[n]*sum(offset)**2
    def visit(j,remaining):
        if j<0:
            z=offset
            for k,y in enumerate(c):
                z=add(z,y,rows[k])
            assert dot(z,z)<=limit and all((u+v)%2 for u,v in zip(z,x))
            yield z
            return
        u=l[n][j]+sum(c[i]*l[i][j] for i in range(j+1,n))
        bound=remaining*d[j]
        w=isqrt(bound)
        a=c[j]%2
        m=d[j+1]
        lo=-((u+w+a*m)//(2*m))
        hi=(w-u-a*m)//(2*m)
        for k in range(lo,hi+1):
            c[j]=a+2*k
            y=u+c[j]*m
            yield from visit(j-1,(bound-y*y)//m)
    yield from visit(n-1,limit*d[n]-d[-1])


def lattice(conditions, total):
    # Each entry is (prime, power already imposed, coefficient vector).
    base=[[int(i==j) for j in range(36)]+[-1] for i in range(36)]
    off=[0]*36+[total]
    index=1
    for p,m,v in conditions:
        def val(x):
            r=dot(x,v)
            if r%m: raise ValueError('previous power')
            return (r//m)%p
        w=[val(x) for x in base]
        j=next(k for k,y in enumerate(w) if y)
        b=base[j]
        inv=pow(w[j],-1,p)
        for i,r in enumerate(w):
            if i!=j and r:
                base[i]=add(base[i],(-r*inv)%p,b)
        off=add(off,(-val(off)*inv)%p,b)
        base[j]=[t*p for t in b]
        index*=p
    d,l=lll(base)
    if d[-1]!=37*index*index or any(sum(b) for b in base):
        raise ValueError('index')
    for p,m,v in conditions:
        if any(dot(b,v)%(p*m) for b in base+[off]):
            raise ValueError('divisibility')
    return base,off

def power_rows(p,e,t):
    assert p%37==1
    # Calculate all roots at p and their Hensel lifts.
    for g in range(2,p):
        r=pow(g,(p-1)//37,p)
        if r!=1:
            break
    for _ in range(1,e):
        h=p**(_+1)
        r=(r-(pow(r,37,h)-1)*pow(37*pow(r,36,h),-1,h))%h
    assert pow(r,37,p**e)==1 and r%p!=1
    n=p**e
    count=0
    for i in range(1,19):
        v=[pow(r,i*j,n) for j in range(37)]
        w=v[:1]+v[:0:-1]
        assert (dot(t,v)-dot(t,w))%n==0
        f=sum(dot(t,v)%p**j==0 for j in range(1,e+1))
        count+=f
        if not f:continue
        yield [[(p,p**j,v) for j in range(k)]+[(p,p**j,w) for j in range(f-k)] for k in range(f+1)]
    assert count==e,(p,e,count)


def conjugate(p,e,t):
    assert p%37==36 and e==2 and p<=10000
    # x^2-a*x+1, x^37=1, x!=1
    for a in range(p):
        if a==2:continue
        v,w=[1],[0]
        for i in range(37):
            v.append(-w[-1]%p)
            w.append((v[-2]+a*w[-1])%p)
        if (v.pop(),w.pop())==(1,0) and dot(t,v)%p==dot(t,w)%p==0:
            return [[(p,1,v),(p,1,w)]]
    raise ValueError('prime pair')


def check(c,d,f):
    x=[0]*37
    for i in [0,1]:x[i]+=1
    for i in [c,d]:x[i]-=1
    t=target(x)
    assert real_norm(t)==prod(p**e for p,e in f)
    for p,e in f:
        assert p%37!=36 or e%2==0
    opts=[]
    for p,e in f:
        if p%37==1:opts.extend(power_rows(p,e,t))
        elif p%37==36:opts.append(conjugate(p,e,t))
        else:raise ValueError('unexpected prime '+str(p))
    trials=0
    # Conjugating W alone preserves its power but may change the required
    # parity, so keep both orientations even in a conjugate pair.
    for g in product(*opts):
        cons=sum(g,[])
        rows,offset=lattice(cons,1)
        trials+=1
        for w in search(rows,x,offset):
            raise RuntimeError(('unexpected vector',c,d,w))
    return trials


def run(path):
    cases=json.loads(path.read_text())["cases"]
    checks=0
    for shape,fac,_ in cases:
        if type(fac) is int:
            continue
        assert shape[:2]==[0,1]
        n=check(*shape[2:],fac)
        print(*shape,n,flush=True)
        checks+=n
    assert checks==288
    print('orientations',checks,'vectors within bound',0)


if __name__=="__main__":
    run(Path(sys.argv[1]) if len(sys.argv)>1 else
        Path(__file__).resolve().parents[1]/'evidence'/'separation.json')
