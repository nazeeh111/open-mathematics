"""Independent check of the projected symmetric parts on 37 columns.
Enumerate signs by their multiplicities in pairs of opposite columns.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd,prod,comb
if not __debug__:raise RuntimeError("Enable assertions.")

def mass(x):
    p=sum(t>0 for t in x)
    return max(2*(len(x)-p),2*p-1)

def valid(x):
    assert tuple(sorted(x))==x
    assert all(type(t) is int and 1<=abs(t)<=18 and -t not in x for t in x)

def positive(total,k):
    if not total:return int(not k)
    return comb(total-1,k-1) if k else 0

def labelled(limit):
    # Numbers of possible vectors before using any symmetries.
    out=Counter()
    for p in range((limit+1)//2+1):
        for m in range(limit//2+1):
            for i,j in product(range(p+1),range(m+1)):
                out[max(2*m,2*p-1)]+=comb(18,i)*comb(18-i,j)*positive(p,i)*positive(m,j)
    return [sum(out[i]*out[k-i]for i in range(k+1))for k in range(limit+1)]

def turn(x):
    def entry(t):
        j=2*abs(t)
        return (1 if t>0 else -1)*min(j,37-j)
    return tuple(sorted(map(entry,x)))

def check_orbits(records,limit):
    assert len({min(pow(2,j,37),37-pow(2,j,37))for j in range(18)})==18
    covered=[0]*(limit+1)
    reps=set();subset=Counter()
    for key in records:
        a,b=map(tuple,key)
        valid(a);valid(b)
        k=mass(a)+mass(b)
        assert 0<=k<=limit
        orbit=set()
        for j in range(18):
            orbit.add((a,b));orbit.add((b,a))
            a=turn(a);b=turn(b)
        h=min(orbit)
        assert h not in reps
        reps.add(h);subset[k]+=1
        covered[k]+=len(orbit)
    assert covered==labelled(limit),(covered,labelled(limit))
    print('Independent support census',covered,'representatives',sorted(subset.items()),flush=True)

def unpack(x):
    y=[0]*37
    for t in x:
        h=1 if t>0 else -1
        y[t]+=h;y[-t]+=h
    y[0]=1-sum(y)
    assert y==[y[-i] for i in range(37)]
    assert sum(map(abs,y))==2*mass(x)+1
    return y

def target(x,y):
    v=[668]+[0]*36
    for a in x,y:
        u=[(j,k)for j,k in enumerate(a)if k]
        for (r,s),(i,t) in product(u,repeat=2):v[(r+i)%37]-=s*t
    return v

def matrix(t):
    return [[t[(j-k)%37]-t[(j+k)%37] for k in range(1,19)]for j in range(1,19)]

def exact(x,y):
    a,b=divmod(x,y)
    assert not b
    return a

def det(M):
    # Positive definite for the targets tested.
    a=[v[:] for v in M];d=1
    for j in range(len(a)-1):
        e=a[j][j]
        assert e>0
        for i in range(j+1,len(a)):
            for k in range(i,len(a)):
                a[i][k]=exact(e*a[i][k]-a[j][k]*a[j][i],d)
        d=e
    return a[-1][-1]

def times(A,x):return [sum(v*w for v,w in zip(r,x,strict=True))for r in A]
def solve(A,x):
    # Integral solution of a nonsingular system, if one exists.
    a=[r+[u]for r,u in zip(A,x,strict=True)]
    n=len(A)
    for j in range(n):
        y=a[j][j];assert y
        for i in range(j+1,n):
            if a[i][j]:
                h=a[i][j]
                w=[v*y-u*h for u,v in zip(a[j],a[i])]
                d=gcd(*w)
                a[i]=[v//d for v in w]
    z=[0]*n
    for i in reversed(range(n)):
        z[i]=exact(a[i][-1]-sum(k*v for k,v in zip(z,a[i][:n])),a[i][i])
    assert times(A,z)==x
    return z

def in_image(matrix,b,p,e):
    M=[row+[v] for row,v in zip(matrix,b,strict=True)]
    while M and e:
        z=next(((i,j) for j in range(len(M[0])-1) for i in range(len(M)) if M[i][j]%p),None)
        if z is None:
            if any(r[-1]%p for r in M):return False
            M=[[v//p for v in r]for r in M]
            e-=1
        else:
            i,j=z
            r=M.pop(i)
            n=p**e
            v=pow(r.pop(j),-1,n)
            for k,row in enumerate(M):
                u=row.pop(j)*v%n
                M[k]=[(a-b*u)%n for a,b in zip(row,r)]
    return True

def mul(a,b):
    x,y=a;u,v=b
    return x*u-y*v,x*v+y*u

def powi(a,k):
    x=(1,0)
    for j in range(k):x=mul(x,a)
    return x

def norm(a):return sum(t*t for t in a)

@cache
def gaussian(p):
    # Find a Gaussian integer of norm p. Only the final norm is used.
    assert p%4==1
    t=next(pow(j,(p-1)//4,p) for j in range(2,p) if pow(j,(p-1)//2,p)==p-1)
    u,v=(p,0),(t,1)
    while norm(v):
        x,y=mul(u,(v[0],-v[1]))
        n=norm(v)
        w=min(product((x//n,x//n+1),(y//n,y//n+1)),
              key=lambda r:(x-n*r[0])**2+(y-n*r[1])**2)
        a,b=mul(v,w)
        u,v=v,(u[0]-a,u[1]-b)
    assert norm(u)==p
    return u

def binary_product(a,b):
    # In F_2[z]/Phi_37, using bits for z^0,...,z^35.
    u=0
    while b:
        if b&1:u^=a
        b>>=1
        a<<=1
        if a>>36:a^=(1<<37)-1
    return u

def encode(row):
    assert len(row)==37
    return sum(((x-row[36])%2)<<j for j,x in enumerate(row[:36]))

def shift_norm(x,y):
    # Multiply the eighteen conjugates of x + i*y directly modulo two.
    u,v=1,0
    for h in range(1,19):
        a=encode([x[(h*j)%37]for j in range(37)])
        b=encode([y[(h*j)%37]for j in range(37)])
        u,v=binary_product(u,a)^binary_product(v,b),binary_product(u,b)^binary_product(v,a)
    assert u in (0,1) and v in (0,1)
    return u,v

def options(x,y,scaled,n,f):
    xs=[(0,1),(1,0),(0,-1),(-1,0)]
    for p,e in f:
        if p%4==3:
            assert e%2==0
            z=[(p**(e//2),0)]
        else:
            d=1 if p==37 else next(i for i in range(1,19)if pow(p,i,37)in (1,36))
            assert e%d==0
            u,v=gaussian(p)
            z=[mul(powi((u,v),j),powi((u,-v),e-j)) for j in range(0,e+1,d)]
        xs=[mul(a,b) for a,b in product(xs,z)]
    bits=None if scaled else shift_norm(x,y)
    out=set()
    for a,b in xs:
        assert a*a+b*b==n
        if bits and (a%2,b%2)!=bits:continue
        if any((a+r*b)%37 not in (0,1,36) for r in (6,-6)):continue
        out.add(tuple(sorted((abs(a),abs(b)))))
    return sorted(out)

G=matrix([2,0,-1]+[0]*32+[-1,0])

def multiply_real(B,t):
    return [[sum(u*v for u,v in zip(row,col))for col in zip(*t)]for row in B]

@cache
def invg():
    z=[]
    for j in range(18):
        v=solve(G,[37*int(j==k)for k in range(18)])
        z.append(v)
    return list(map(list,zip(*z)))

def check_membership(A,f,r,s,u,v,skip=1):
    # beta = sum (u_j + i v_j) eta_j. A represents T/(g*scale).
    solve(A,[r*x+s*y for x,y in zip(u,v)])
    solve(A,[r*y-s*x for x,y in zip(u,v)])
    for p,k in f:
        if r%p or s%p or p==skip:continue
        def d(j,c):return [c*int(i==j)for i in range(18)]
        rows=[a+[0]*18+d(j,r)+d(j,-s) for j,a in enumerate(A)]
        rows+=[[0]*18+a+d(j,s)+d(j,r) for j,a in enumerate(A)]
        assert in_image(rows,u+v,p,k)

def support(x,y,scaled,u,v):
    # Solve in the 18-coordinate real space over F_2.
    base=y if scaled else [r+s for r,s in zip(x,y)]
    t=matrix(base)
    rhs=[(a+b)%2 for a,b in zip(u,v)]
    aug=[[(x%2) for x in row]+[z] for row,z in zip(t,rhs,strict=True)]
    for j in range(18):
        k=next(k for k in range(j,18) if aug[k][j])
        aug[j],aug[k]=aug[k],aug[j]
        for i in range(18):
            if i!=j and aug[i][j]:aug[i]=[a^b for a,b in zip(aug[i],aug[j])]
    return sum(r[-1]for r in aug)


def rank(A,p):
    rows=[list(r) for r in A]
    count=0
    for j in range(len(A[0])):
        b=next((i for i in range(count,len(rows)) if rows[i][j]%p),None)
        if b is None:continue
        rows[b],rows[count]=rows[count],rows[b]
        r=rows[count];inv=pow(r[j],-1,p)
        for i in range(count+1,len(rows)):
            v=rows[i][j]*inv%p
            rows[i]=[(x-v*y)%p for x,y in zip(rows[i],r)]
        count+=1
    return count

def fixed(A,p,e):
    d=next(i for i in range(1,19) if pow(p,i,37)in (1,36))
    return p%4==3 and d%2==1 and 2*(18-rank(A,p))>e

def split_bound(x,y,u,v):
    a,b=matrix(x),matrix(y)
    A=[p+q for p,q in zip(a,b)]+[q+p for p,q in zip(a,b)]
    R=[[k%2 for k in row]+[z%2]for row,z in zip(A,u+v,strict=True)]
    for j in range(36):
        k=next(i for i in range(j,36)if R[i][j])
        R[j],R[k]=R[k],R[j]
        for i in range(36):
            if i!=j and R[i][j]:R[i]=[d^e for d,e in zip(R[i],R[j])]
    return sum(t*(37-2*t)for t in (sum(r[-1] for r in R[:18]),sum(r[-1]for r in R[18:])))


def split_rows(A,h,p):
    # A prime 1 modulo 4 occurring once in each conjugate of the Gaussian norm.
    # The real quotient must be two simple field factors, both of degree one.
    # h consists of the images of z + z^{-1} and an image of i.
    u,v,r=h
    assert p not in (2,37) and p%4==1 and r*r%p==p-1
    assert u%p!=v%p
    def one(t):
        a=[1,t%p]
        while len(a)<19:a.append((t*a[-1]-a[-2])%p)
        assert (a[17]+a[18])%p==0
        q=a[:18]
        assert all(z%p==0 for z in times(A,q))
        return q
    assert rank(A,p)==16
    x,y=one(u),one(v)
    return [(sign, [x+[sign*r*t%p for t in x],y+[-sign*r*t%p for t in y]])for sign in (1,-1)]

def quadratic_rows(A,h,p):
    # Real residue field with t^2+B*t+C=0 and i=c*(2*t+B).
    B,C,c=h
    assert p%4==3 and p!=37 and rank(A,p)==16
    d=(B*B-4*C)%p
    assert pow(d,(p-1)//2,p)==p-1 and c*c*d%p==p-1
    r=[1,0];s=[0,1]
    for k in range(2,19):
        r.append((-C*s[k-1]-r[k-2])%p)
        s.append((r[k-1]-B*s[k-1]-s[k-2])%p)
    assert (r[17]+r[18])%p==0 and (s[17]+s[18])%p==0
    r.pop();s.pop()
    assert all(z%p==0 for z in times(A,r)+times(A,s))
    u=[c*(B*x-2*C*y)%p for x,y in zip(r,s)]
    v=[c*(2*x-B*y)%p for x,y in zip(r,s)]
    return [(e,[r+[e*x for x in u],s+[e*y for y in v]]) for e in (1,-1)]


def branches(A,f,r,s,witness):
    if not isinstance(witness,dict):
        yield f,[],witness
        return
    if 'prime' in witness:
        primes=[(witness['prime'],witness['roots'])]
    else:primes=witness['places']
    h={p for p,v in primes}
    assert len(h)==len(primes)>0
    tests=[]
    for p,params in primes:
        assert dict(f)[p]==2 and r%p==s%p==0
        alts=(split_rows if p%4==1 else quadratic_rows)(A,params,p)
        tests.append([(p,rows)for sign,rows in alts])
    keep=[(p,k)for p,k in f if p not in h]
    for checks,vec in zip(product(*tests),witness['sides'],strict=True):
        yield keep,checks,vec

def proof(x,y,M,n,f,wits):
    assert f and all(p>1 and e>0 for p,e in f)
    assert len(f)==len(dict(f)) and n==prod(p**e for p,e in f)
    j=dict(f).get(2,0)
    assert j in (0,18)
    scale=2 if j else 1
    n//=scale**18
    f=[(p,e) for p,e in f if p!=2]
    groups=options(x,y,j,n,f)
    assert groups==[tuple(a)for a,b in wits]
    if not groups:return []
    A=[[exact(v,37*scale) for v in r]for r in multiply_real(invg(),M)]
    assert det(A)==n
    bound=668-sum(sum(map(abs,z))**2 for z in (x,y))
    gaps=[]
    for (r,s),witness in wits:
        for keep,tests,vec in branches(A,f,r,s,witness):
            assert len(vec)==36 and all(type(t)is int for t in vec)
            u,v=vec[:18],vec[18:]
            check_membership(A,keep,r,s,u,v)
            for p,rows in tests:
                assert all(k%p==0 for k in times(rows,vec))
            k=support(x,y,j,u,v)
            lb=k*(37-2*k)
            if not j:
                strong=split_bound(x,y,u,v)
                assert strong>=lb
                lb=strong
            gap=bound*lb-37*scale*norm(vec)
            assert gap>0
            gaps.append(gap)
    return gaps

def check(key,row,primes):
    a,b=key
    x,y=unpack(a),unpack(b)
    M=matrix(target(x,y))
    n=exact(det(M),37)
    if type(row)is int:
        assert n%row==0 and row>0 and row%4==3 and gcd(row,n//row)==1
        return 'divisor',[]
    if len(row)==3 and row[0]=='fixed':
        _,p,k=row
        assert p in primes and n%p**k==0 and n%p**(k+1) and fixed(M,p,k)
        return 'inert',[]
    f,wits=row
    assert all(p in primes for p,e in f)
    gaps=proof(x,y,M,n,f,wits)
    return ('multiple' if gaps else 'residue'),gaps
