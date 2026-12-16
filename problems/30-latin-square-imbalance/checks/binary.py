"""Tests for binary rank descriptions at orders one less than a power of two."""
from random import Random
from fractions import Fraction as F
from math import isqrt


def walsh(xs):
    row=list(xs)
    h=1
    while h<len(row):
        for i in range(0,len(row),2*h):
            for j in range(i,i+h):
                row[j],row[j+h]=row[j]+row[j+h],row[j]-row[j+h]
        h*=2
    return row


def matrix(columns):
    rows=list(zip(*columns))
    return [[sum(abs(x-y) for x,y in zip(a,b)) for a in rows] for b in rows]


def coefficients(D):
    # Return q^2 T, with both arguments transformed.
    along=[walsh(row) for row in D]
    return [walsh([-x for x in col]) for col in zip(*along)]


def bit(s,j,d):
    return sum(((s[1 << k] >> j) & 1) << k for k in range(d))


def tables(d,polynomial,perturb):
    q=1<<d
    n=q-1
    m=1<<max(0,d-4)
    elems=[]
    x=1
    for _ in range(n):
        elems.append(x)
        x*=2
        if x>=q:
            x^=polynomial
    assert x==1 and sorted(elems)==list(range(1,q))
    # Multiplication by a nonzero field element is a binary linear map.
    index=[0]*q
    for j,x in enumerate(elems):
        index[x]=j
    columns=[[0]+[elems[(i+index[j])%n] for j in range(1,q)] for i in range(n)]
    if perturb:
        perm=list(range(q))
        rng=Random(3030+d)
        for j in range(0,q,m):
            start=j if j else 1
            values=perm[start:j+m]
            rng.shuffle(values)
            perm[start:j+m]=values
        columns=[[perm[x] for x in s] for s in columns]
    return columns


def check(d,polynomial,perturb):
    cols=tables(d,polynomial,perturb)
    q,n=1<<d,(1<<d)-1
    m=max(1,q//16)
    assert all(sorted(col)==list(range(q)) for col in cols)
    assert all(sorted(row)==list(range(1,q)) for row in list(zip(*cols))[1:])
    D=matrix(cols)
    triple=sum(abs(3*D[i][j]-n*q) for i in range(1,q) for j in range(1,i))
    T=coefficients(D)
    pairs=[(bit(s,d-1,d),bit(s,d-2,d)) for s in cols]
    for vals in ([a for a,b in pairs], [b for a,b in pairs], [a^b for a,b in pairs]):
        assert sorted(vals)==list(range(1,q))
    for u,v in pairs:
        assert abs(3*T[u][v]-n*q)<=2*triple

    if not perturb:
        for z in range(1,q):
            f=walsh([D[x][x^z] for x in range(q)])
            assert f[0]*3==q*(q*q-1)
            assert all(v>=0 and v%q==0 for v in f)
            assert all(v==0 for u,v in enumerate(f) if (u&z).bit_count()%2)
            if d%2:
                assert sum((3*D[x][x^z]-n*q)**2 for x in range(q)
                           if x not in (0,z))>=q*(q-2)
    if d>=4:
        avg=F(sum(T[u][v] for u,v in pairs),n*q*q)
        assert avg-F(n,3*q)>=F(m,15)
        if d==5:
            assert avg-F(n,3*q)>F(1,4)
        assert 480*triple>=3*q**3
    if d%2 and d>=5:
        assert 3*triple>4*n*(n-1)
    if d==3 and polynomial==13:
        assert 3*triple==4*n*(n-1)
    print(f"n={n:3d}  polynomial={polynomial}  within-block permutation={perturb}  3I={triple}")



CASES = [(15,(1,4,12,28)), (12,(0,3,11,26)), (11,(0,2,9,24))]


def round_sqrt(x):
    # Upper bound with step 1/100000, by integer comparisons.
    w = 100000
    a = isqrt(x.numerator*w*w//x.denominator)
    return F(a+(a*a*x.denominator < w*w*x.numerator), w)


def four_bounds():
    ntests = 0
    for (A,limits),minimum in zip(CASES, (1690,930,668)):
        for j in range(limits[-1]+1):
            g = sum(F(min(j,cap))*(3*F(1,4**i)-F(1,2**(i+3)))
                    for i,cap in enumerate(limits,1))
            c = F(A,16)-F(1,3)-round_sqrt(g/12)-round_sqrt(F(j,180*256))
            b = F(17,48)+F(j,32)
            assert c-1/(36*b)>F(minimum,10000)>F(1,15)
            if j==16:
                assert 2*c+b/2-F(1,3)>F(1,4)
            ntests += 1
    assert ntests == 81
    print("All",ntests,"bounds passed with rational rounding.")


def prefix(u):
    """Partial sums of this character in rank order."""
    b=0
    for x in range(16):
        b+=(-1)**((x&u).bit_count())
        yield b


def inside():
    # Bits of block 0,...,15 are read from most significant to least.
    W = [list(prefix(u)) for u in range(16)]
    for u in range(1,16):
        r = u & -u
        signs = [(-1)**((u&x).bit_count()) for x in range(16)]
        coeff = walsh([2*s-f for s,f in zip(W[u],signs)])
        expect = [0]*16
        expect[u^r] = 16*r
        while r>1:
            r//=2
            expect[u^r] = -16*r
        assert coeff==expect
    T = [[2*sum(a*b for a,b in zip(v,w)) for v in W] for w in W]
    assert T[8][4]==256
    negative = {}
    for i in (4,2,1):
        for j in (4,2,1):
            if j>=i:
                continue
            for x in range(2*i,16,2*i):
                negative[x,x^i^j]=-8*i*j
    assert negative=={(a,b):T[a][b] for a in range(1,16)
                      for b in range(a+1,16) if T[a][b]<0}
    print("All four-bit slopes and negative internal edges passed.")


def column_tests():
    # A linear permutation of the nonzero characters with no fixed
    # points has distinct edge labels. Choose the first and second forms
    # on one edge and arbitrary other independent forms in the column.
    rng=Random(30262)
    patterns=set()
    tests=0
    for d,poly in [(4,19),(5,37),(6,67),(7,131)]:
        q=1<<d
        m=q//16
        def image(i):
            return (i<<1) ^ (poly if i >= q//2 else 0)
        E=[(i,image(i)) for i in range(1,q)]
        assert sorted(u^v for u,v in E)==list(range(1,q))
        for r in range(8):
            a,b=E[r]
            while True:
                c=rng.randrange(1,q)
                e=rng.randrange(1,q)
                if r<4:
                    # Force type 23 if possible, then try type 34 too.
                    t=next(v for v,y in E if y==a)
                    c=t^a^b
                    if r%2==0:
                        e=b^c^image(b)
                W=[0]
                for i in (e,c,b,a):
                    W += [y^i for y in W]
                if len(set(W))==16:
                    break
                if r<4:
                    r=4
            h={y:i for i,y in enumerate(W)}
            col=[None]*q
            for i in range(16):
                block=[x for x in range(q) if sum(((x&y).bit_count()%2)<<j
                        for j,y in enumerate((e,c,b,a)))==i]
                assert len(block)==m
                rng.shuffle(block)
                for j,x in enumerate(block):
                    col[x]=i*m+j
            T=coefficients([[abs(x-y) for y in col] for x in col])
            neg={h[u]^h[v] for u,v in E if u in h and v in h and T[u][v]<0}
            assert neg<={6,5,3} and not {6,5}<=neg
            kind=2 if {6,3}<=neg else int(5 in neg or 6 in neg)
            patterns.add(kind)
            A,limits=CASES[kind]
            internal=sum(T[u][v] for u,v in E if u in h and v in h)
            assert 16*internal>=q*q*A*m
            mixed=[(u,v) if u in h else (v,u) for u,v in E if (u in h)!=(v in h)]
            J=len(mixed)
            if d==5:
                assert J==16
            counts=[sum(h[u]%k==0 for u,v in mixed) for k in (8,4,2,1)]
            assert all(i<=k for i,k in zip(counts,limits))
            outside=sum(T[u][v] for u,v in E if u not in h and v not in h)
            assert F(outside,q*q)>=-F(m*m-1,3*m)+F(J,2*q)
            total=sum(T[u][v] for u,v in E)
            assert F(total,q*q)-F(q-1,3*q)>=F(m,15)
            tests+=1
    assert len(patterns)==3
    print("One-column tests with arbitrary low digits passed in all three cases,",tests,"samples.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    four_bounds()
    inside()
    column_tests()
    for d,p in [(3,11),(3,13),(4,19),(5,37),(6,67),(7,131),(8,285)]:
        check(d,p,False)
        if d>=5:
            check(d,p,True)
