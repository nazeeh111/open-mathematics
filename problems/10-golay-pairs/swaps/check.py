"""Reproduce the finite portions of the single-move proofs.

Standard library only. Site zero is the leftmost character in a word.
The two colors u,v are written 0,1 in the paper. In a packed equation
bit zero is the right side and bit i+1 is the coefficient of sign i.
"""

from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("this verifier requires assertions")

W3="uuuuvuuvuvvv"
Z3="uuu.v.v"
W11="uuuuuuvvuvvvuuuvvuvuvuuvuvuvvuuuvuuvuuvvvvvv"
Z11="uuuuuuvvuvvvuuuvvuv.vuuvu.....v"

def gen(a):
    while a:
        b=a&-a
        yield b.bit_length()-1
        a-=b

def normalize(eq,omit=0):
    # Echelon with low numbered variables first
    piv={}
    for e in eq:
        while e>1:
            i=(e&~1)&-(e&~1)
            if i in piv:e^=piv[i]
            else:piv[i]=e;break
        if e==1:return (1,)
    order=sorted(piv,reverse=True)
    for a in order:
        for b in order:
            if b<a and piv[b]&a:piv[b]^=piv[a]
    keep=1<<omit
    return tuple((((piv[b]>>1)>>omit)<<1)|(piv[b]&1) for b in order if b>keep)

def par(word):
    n=len(word)
    u,v=[sum(1<<i for i,c in enumerate(word) if c==s) for s in 'uv']
    rows=[0]
    for d in range(1,n):
        t=(u&u>>d)|(v&v>>d)
        assert t.bit_count()%2==0,(n,d,t)
        rows.append((t^(t<<d))<<1|(t.bit_count()//2%2))
    return rows

def remap(row,where,w):
    out=row&1
    for x in gen(row>>1):
        i,j=divmod(x,w)
        out^=2<<(w*where[i]+j)
    return out


def compare(W,Z,k,cond):
    w=len(W)
    c=0 if w==12 else 6
    ix=[i for i in range(len(Z)-c) if W[i]==Z[i+c]]
    assert ix==([0,1,2,4] if w==12 else [2,8,9,10])
    a,b=ix[0],ix[cond]
    return 1^(2<<a)^(2<<b)^(2<<(k*w+a+c))^(2<<(k*w+b+c))

def form(W,Z,k,v,cond):
    w=len(W)
    assert k>=6 and 1<=v and 2*v+3<k
    t=len(Z)
    assert t<w
    P=par(W*k+Z)+[0]*(2*w)
    def group(j):
        return [P[j*w+r]^P[(j+1)*w+r] for r in range(1,w+1)]
    eq=group(0)+P[(k-1)*w+1:(k+1)*w+1]
    init={k:0,0:1,k-1:2,1:3,k-2:4}
    eq.append(compare(W,Z,k,cond))
    start=normalize((remap(r,init,w) for r in eq),w)
    where={x:j*2+q for j in range(3) for q,x in enumerate([v-1+j,k-v-j])}
    trans=tuple(remap(r,where,w) for r in group(v)+group(k-1-v))
    return start,trans

def cycle(W,Z,cond):
    w=len(W)
    start,trans=form(W,Z,8,2,cond)
    for k,j in [(6,1),(7,1),(8,2),(10,3),(11,3),(12,2)]:
        other=form(W,Z,k,j,cond)
        assert other==(start,trans),(k,j)
    seen={}
    step=0;s=start
    while s not in seen:
        seen[s]=step
        even=normalize(list(s)+[(2<<(2*w+i))^(2<<(w+i)) for i in range(w)]+[(2<<(3*w+i))^(2<<i) for i in range(w)])
        odd=normalize(list(s)+list(trans)+[(2<<(2*w+i))^(2<<(3*w+i)) for i in range(w)]+[(2<<(4*w+i))^(2<<(w+i)) for i in range(w)]+[(2<<(5*w+i))^(2<<i) for i in range(w)])
        assert even==odd==(1,)
        assert len(s)==(88 if w==44 else (22 if not step else 21))
        step+=1
        s=normalize(list(s)+list(trans),2*w)
        assert step<=26
    assert (seen[s],step)==((1,2) if w==12 else (2,26))
    print('width',w,'comparison',cond+1,'cycle',seen[s],step)

def G(r,u,h):
    d=2*r+1
    a=(d-h*u)%(2*d)
    j=((r+1-h)*u)%d
    if j%2==0:j+=d
    t=(u-1)//2
    return ((a<u)+(j<2*u)+(j+2*d<2*u)+t)&1
def test(r,u):
    return not any(G(r,u,h) for h in range(1,r)) and sum(G(r,u,h) for h in range(r,2*r+1))%2==0

def partition(W,Z,d,p):
    # The product with the reciprocal of a second polynomial.
    def mul(P,Q):
        return [i-j for i in P for j in Q]
    def mask(word,a):
        return {i for i,c in enumerate(word) if c==a}
    w=len(W)
    assert w==4*d and '.' not in W
    r=(d-1)//2
    assert mask(Z,'u')|mask(Z,'v')==(set(range(p))-{p-r-1})|{p+r}
    cross,center=[],[]
    for a in 'uv':
        X,Y=mask(W,a),mask(Z,a)
        B=X^Y^{i+w for i in Y}
        cross.extend(mul(B,X))
        center.extend(mul(X,X)+mul(B,B))
    assert not any(cross.count(i)%2 for i in set(cross))
    assert {i for i in set(center) if center.count(i)%2}=={-w,w}
    assert (normalize(par(Z))==(1,))==(w==44)
    for cond in range(1,4):
        for k in range(1,6):
            assert normalize(par(W*k+Z)+[compare(W,Z,k,cond)])==(1,)
        cycle(W,Z,cond)


# Independent ordinary-lag and formula checks from the audit.
def ordinary(x, y):
    return tuple(sum(a*b+c*d for a,b,c,d in zip(x,x[k:],y,y[k:]))
                 for k in range(1,len(x)))

def posted(r, x0, x1, x3):
    # Expand the three sparse blocks exactly as written in Morfismos 7 (2003), Theorem 3.2.5.
    p=8*r+5
    u,v=[0]*(2*p),[0]*(2*p)
    for i in range(r):
        for j,sign in enumerate([x0,x1,x0]):
            u[4*i+j]=sign*(-1)**i
        for j,sign in enumerate([x0,-x1,x0]):
            u[4*i+4*r+4+j]=sign*(-1)**(i+r)
    for j,sign in enumerate([x0,-x1,-x0]):
        u[4*r+j]=sign*(-1)**r
    for i in range(2*r+1):
        v[4*i+3]=x3*(-1)**i
    v[8*r+5]=x3
    return u,v

def proposed(r,x0,x1,x3):
    # Independently use the four sign rows from the proof of the converse.
    p=8*r+5
    u,v=[0]*(2*p),[0]*(2*p)
    q=2*r+1
    a=[(-1)**i*(1 if i<=r else -1) for i in range(q)]
    b=[(-1)**i*(1 if i!=r else -1) for i in range(q)]
    c=[-t for t in a[::-1]]
    for i in range(q):
        u[4*i:4*i+3]=[x0*a[i],x1*b[i],x0*c[i]]
        v[4*i+3]=x3*(-1)**i
    v[p]=x3
    return u,v

def lift(u,v):
    p=[a+b for a,b in zip(u,v)]
    q=[a-b for a,b in zip(u,v)][::-1]
    x=tuple(a+b for a,b in zip(p,q))
    y=tuple(a-b for a,b in zip(p,q))
    return x,y

def test_formulas(r):
    p=8*r+5
    expect=tuple(32*(-1)**(k//4)*(r-k//4) if k%4==0 and 0<k//4<r else 0 for k in range(1,2*p))
    seen=set()
    for signs in product([-1,1],repeat=3):
        u,v=posted(r,*signs)
        assert (u,v)==proposed(r,*signs)
        x,y=lift(u,v)
        assert set(x+y)<={-1,1}
        assert {(i) for i in range(2*p) if x[i]==y[i]}==set(range(p-1))|{p}
        assert lift(v,u)==(y,x)
        for pair in [(x,y),(y,x)]:
            corr=ordinary(*pair)
            assert corr==expect
            assert all(c%32==0 for c in corr)
            assert all(c%64==0 for c in corr)==(r<2)
            seen.add(pair)
    assert len(seen)==16

def decode(s):
    return [1 if c=='+' else -1 for c in s]

def swapped(p,a):
    return (set(range(0,2*p,2))-{2*a})|{2*p-1-2*a}

def test_exception(p,a,xs,ys):
    x,y=decode(xs),decode(ys)
    S=swapped(p,a)
    assert len(x)==len(y)==2*p
    assert {i for i in range(2*p) if x[i]==y[i]}==S
    assert ordinary(x,y)==(0,)*(2*p-1)


def ordinary_counts(p,S):
    """No sparse reduction. Y is forced by X. Enumerate ordered pairs."""
    n=2*p
    agree=sum(1<<i for i in S)
    other=((1<<n)-1)^agree
    valid=[(i, (agree&(agree>>i)) | (other&(other>>i)))
           for i in range(1,n)]
    sums=[0]*4
    for x in range(1<<n):
        maximum=3
        for i,b in valid:
            raw=2*b.bit_count()-4*(b&(x^(x>>i))).bit_count()
            if raw%8:
                maximum=-1
                break
            if raw%16:
                maximum=0
            if raw%32:
                maximum=min(maximum,1)
            if raw:
                maximum=min(maximum,2)
        for j in range(maximum+1):
            sums[j]+=1
    return sums


def control():
    test_exception(2,0,'+++-','--+-')
    test_exception(2,1,'+++-','++-+')
    test_exception(5,2,'+-+-++++--','++++-++--+')
    test_exception(5,4,'--+++++-++','--+-+-++--')
    for r in [*range(13),17,23,31]:
        test_formulas(r)
    for p in range(2,8):
        for a in range(p):
            N=ordinary_counts(p,swapped(p,a))
            assert (N[2]>0)==(p==2 or p==5 and a in [2,4])
            assert N[2]==N[3]
            if p%2:
                s=(set(range(p))-{p-1-a})|{p+a}
                N=ordinary_counts(p,s)
                assert (N[2]>0)==(p==5 and a in [0,1])
                assert N[2]==N[3]
    assert ordinary_counts(9,swapped(9,4))==[1024,64,0,0]
    print('Direct small ordinary counts, witnesses and lag formulas passed.')


if __name__=="__main__":
    pairs=[(2*r+1,u) for r in range(1,13) for u in range(1,4*r+2,2)
           if gcd(u,2*r+1)==1 and test(r,u)]
    assert pairs==[(3,5),(11,15)]
    print("Displacements and inverses",pairs)
    partition(W3,Z3,3,5)
    partition(W11,Z11,11,25)
    control()
