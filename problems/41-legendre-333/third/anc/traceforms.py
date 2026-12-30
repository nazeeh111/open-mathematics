"""Period coordinates and trace-form checks, with integer arithmetic only."""
from math import gcd,prod,isqrt
from functools import cache
from fractions import Fraction
from periods import Z,det,matrix

C=(1,10,100)
FULL=(1,)
def inner(x,y):return sum(a*b for a,b in zip(x,y))
def mv(A,x):return [inner(r,x)for r in A]
def mm(A,B):
    b=list(zip(*B))
    return [[inner(r,c)for c in b]for r in A]
def trans(A):return [list(r) for r in zip(*A)]
def exact(a,b):
    z,t=divmod(a,b)
    assert not t
    return z
def quo(A,b):return [[exact(x,b)for x in r]for r in A]
def identity(n):return [[int(i==j)for i in range(n)]for j in range(n)]
def det_abs(U):
    # Check the claimed basis is square before computing its index.
    assert all(len(r)==len(U) for r in U)
    return abs(det(U))
def modular_rank(rows,p):
    # Sparse row reduction also works for tall rectangular matrices.
    basis={}
    for r in rows:
        w=[x%p for x in r]
        for k in range(len(w)):
            h=w[k]
            if not h:continue
            if k not in basis:
                b=pow(h,-1,p)
                basis[k]=[x*b%p for x in w]
                break
            w=[(x-h*y)%p for x,y in zip(w,basis[k])]
    return len(basis)

def image(A,b,p,e):
    # Decide whether b belongs to the column span of A over Z/(p^e).
    # If there is no unit left, divide the remaining system by p.
    a=[r+[x] for r,x in zip(A,b)]
    while a and e:
        pivot=next(((i,j)for i,r in enumerate(a)for j,x in enumerate(r[:-1])if x%p),None)
        if not pivot:
            if any(row[-1]%p for row in a):return False
            a=[[x//p for x in v]for v in a]
            e-=1
        else:
            i,j=pivot
            y=a.pop(i);q=p**e
            u=pow(y.pop(j),-1,q)
            for k,row in enumerate(a):
                t=row.pop(j)*u%q
                a[k]=[(v-t*w)%q for v,w in zip(row,y)]
    return True

def real_inverse(t,n):
    # Coordinates of n/T on the twelve real period sums. All ones
    # represent 1. Eliminate in the augmented multiplication matrix.
    M=matrix(t)
    a=[row+[n]for row in M]
    for j in range(12):
        k=next(k for k in range(j,12)if a[k][j])
        a[j],a[k]=a[k],a[j]
        for i in range(j+1,12):
            x=a[i][j]
            if not x:continue
            v=[u*a[j][j]-x*w for u,w in zip(a[i],a[j])]
            d=gcd(*v)
            a[i]=[z//d for z in v]
    r=[0]*12
    for j in reversed(range(12)):r[j]=exact(a[j][-1]-inner(a[j],r),a[j][j])
    assert mv(M,r)==[n]*12
    b=[0]*111
    for i,j in enumerate(Z[:12]):
        for k in C:
            z=(37+75*j*k)%111
            b[z]=b[-z]=r[i]
    return b

@cache
def exponents(full):
    return [(37*t+75*j)%111 for t in (1,2) for j in (range(1,37)if full else Z[:12])]

@cache
def indices(full):
    # Eliminate w^0 and z^0 using the two cyclotomic polynomials.
    E=exponents(full)
    ans=[]
    for i in E:
        a=37*(i%3);b=75*(i%37)
        ans.append([[( (i-g*j)%111,(a-g*j)%111,(b-g*j)%111,(-g*j)%111 )
                     for g in (FULL if full else C)]for j in E])
    return ans
def multiplication(t,full=False):
    return [[sum(t[i]+t[l]-t[j]-t[k] for i,j,k,l in a)for a in row]for row in indices(full)]

@cache
def gram(full):
    size=36 if full else 12
    d=36//size
    return [[(37*(i%size==j%size)-d)*(3*(i//size==j//size)-1)
             for i in range(2*size)]for j in range(2*size)]

def times(a,v):
    # Multiplication by a[0]+a[1]*w in coordinates w,w^2.
    u,b=a
    x=v[:len(v)//2];y=v[len(v)//2:]
    return [u*r-b*s for r,s in zip(x,y)]+[b*r+(u-b)*s for r,s in zip(x,y)]
def bar(a):return (a[0]-a[1],-a[1])

def check_multiple(n,f,T,S,a,b):
    # Under a solution hypothesis V divides both T and alpha (up to
    # a unit). Verify V divides b before applying the trace obstruction.
    assert len(b)==24 and any(b)
    v=mv(S,b)
    assert all(x%n==0 for x in times(bar(a),v))
    for p,e in f:
        if p!=3 and (a[0]%p or a[1]%p):continue
        A=trans([times(a,u) for u in identity(24)])
        assert image([x+y for x,y in zip(T,A)],b,p,e)
    e=exact(inner(v,mv(gram(False),b)),n)
    assert e in (24,48,84)
    return e

def gram_of(U,S,full):
    n=len(U)
    assert n==(72 if full else 24) and all(len(v)==n for v in U)
    V=mm(S,U)
    F=mm(trans(U),mm(gram(full),V))
    assert F==trans(F)
    return V,F

def dual_basis(n,f,S,a,U):
    # Verify that all integral solutions of T | bar(alpha) X are included.
    V,F=gram_of(U,S,False)
    W=trans(quo([times(bar(a),b)for b in trans(V)],n))
    ind=det_abs(U)
    assert ind and (n*n)%ind==0
    for p,e in f:
        if ind%p==0:assert modular_rank(U+W,p)==24
    return F

def kernel(U,index,conditions):
    assert det_abs(U)==index==prod(p for p,r in conditions)
    for p in {p for p,r in conditions}:
        rows=[r for q,r in conditions if p==q]
        assert all(len(r)==len(U)for r in rows)
        assert modular_rank(rows,p)==len(rows)
        assert all(v%p==0 for r in mm(rows,U) for v in r)

def diagonal(F):
    # Sylvester determinant identity, leading minors positive.
    a=[r[:]for r in F]
    d=1;out=[]
    for i in range(len(a)):
        b=a[i][i]
        assert b>0
        out.append((d,b,a[i][i+1:]))
        for j in range(i+1,len(a)):
            for k in range(j,len(a)):
                a[j][k]=exact(a[j][k]*b-a[i][j]*a[i][k],d)
        d=b
    return out

def enumerate_norm(U,F,n,orbit=False):
    # F is n times the trace form. Include the entire boundary.
    h=gcd(n,*(x for row in F for x in row))
    parts=diagonal(quo(F,h))
    scale=n//h
    d=len(U)
    bound=scale*d
    x=[0]*d
    leaves=[];visits=0
    if orbit:
        assert d==72
        B=10000000
        cap=int(sum(Fraction(B*scale*a,b)for a,b,w in parts))
    else:cap=0
    def rec(i,left,other):
        nonlocal visits
        visits+=1
        if i<0:
            if not left:
                assert inner(x,mv(F,x))==d*n
                leaves.append(mv(U,x))
            return
        a,b,w=parts[i]
        off=inner(w,x[i+1:])
        # The unspent trace equals left/b. The next term is
        # (b*x[i]+off)^2/(a*b).
        mx=left*a
        if orbit:mx=min(mx,((other+1)*b*b-1)//B)
        r=isqrt(mx)
        for y in range(-((r+off)//b),(r-off)//b+1):
            x[i]=y
            t=(b*y+off)**2
            rec(i-1,exact(a*left-t,b),other-B*t//(b*b)if orbit else 0)
        x[i]=0
    rec(d-1,bound*parts[-1][1],cap)
    return leaves,visits
