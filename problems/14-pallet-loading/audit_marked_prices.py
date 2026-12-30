"""Independent finite checks for the two-product method. Standard Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd
from random import Random
from itertools import product

import marked_prices as mp


def maxsum(x,a,b,z):
    return max((x-j*b)//a+j*z for j in range(x//b+1))


def raw(p,z,v):
    # Direct two-variable support, using the formula before clipping v.
    x,y = (maxsum(p.W,p.a,p.b,r) for r in (z,v))
    m,f,s = p.m,p.f,p.s
    a,b = divmod(f,s+1)
    K = (a+1)*s+max(0,b-1)
    q = K*z*y-((K-s)*v+s*z)*x
    return (f+s*z)*x/z+(z-1)*q/(z*max(z,s*(z-v)))


def piece_test(p,stats):
    # Independently build the list of *all* possible positive crossings.
    W,a,b = p.W,p.a,p.b
    line = [(j,(W-b*j)//a) for j in range(1+W//b)]
    steps = {Q(i-l,k-j) for j,i in line for k,l in line if k>j and i>l}
    x = mp._Envelope(W,a,b)
    cuts = tuple(mp._pieces(p,x))
    assert 0<len(cuts)<=1+3*len(x.lines)
    assert cuts[0][0]==1 and cuts[-1][1]==p.Z
    assert all(e[1]==f[0] for e,f in zip(cuts,cuts[1:]))
    for lo,hi,(ratio,fixed) in cuts:
        for z in {lo,(2*lo+hi)/3,(lo+hi)/2,hi}:
            v = fixed if ratio is None else ratio*z
            assert p.permitted(z,v)
            actual = mp._bound(p,z,v)
            all_v = {Q(),z,p.rho*z}|{y for y in steps if y<z}
            assert actual==min(raw(p,z,y) for y in all_v),(p,z,v,actual)
            stats["checked minimizing choices"]+=1
    stats["hull pieces"]+=len(cuts)


def literal(args,record,stats):
    A,B,u,v,n = args
    assert mp.verify(*args,record)
    table = [[Q(0)]*(A+1) for _ in range(B+1)]
    for j in range(B):
        for i in range(A):
            z = mp.box(A,B,u,v,record,i,j,i+1,j+1)
            assert z>=0
            table[j+1][i+1] = table[j][i+1]+table[j+1][i]-table[j][i]+z
    assert table[-1][-1]==mp.limit(A,B,u,v,record)<n
    for w,h in [(u,v),(v,u)]:
        for i,j in product(range(A-w+1),range(B-h+1)):
            total=table[j+h][i+w]+table[j][i]-table[j+h][i]-table[j][i+w]
            assert total>=1
            if (23*i+7*j)%89==0:
                assert total==mp.box(A,B,u,v,record,i,j,i+w,j+h)
            stats["literal placements"]+=1
    stats["literal boards"]+=1


def prefixes(p,z,v,stats):
    # Direct height and width arrays, no hull or change-of-height oracle.
    m,f,s = p.m,p.f,p.s
    c,e = divmod(f,s+1)
    marks = [min(i*(s+1),f-1)*m+j*(m+1)
             for i in range(c+1) for j in range(1,s+1)]
    for j in range(1,s+1):
        if j>s-max(0,e-1):
            marks.append((f-1)*m+j*(m+1))
    assert len(marks)==p.K==len(set(marks))
    lam = (z-1)*(1-v/z)
    prices = []
    best = 0
    for h in range(m*m+s+1):
        # Enumerate all new representations that sum exactly to h.
        for j in range(h//(m+1)+1):
            i,r = divmod(h-j*(m+1),m)
            if not r:
                best = max(best,i+j*z-lam*(min(j,s) if i<=f else 0))
        charge = (z-1)*sum(x<=h for x in marks)
        assert best==mp._potential(p,h,z,lam)
        assert mp._marks(p,h)==sum(x<=h for x in marks)
        prices.append((best-v/z*charge,charge))
        stats["height sums"]+=1
    Y = [prices[max(i*m+j*(m+1) for j in range(y//p.b+1)
                for i in range((y-j*p.b)//p.a+1))] for y in range(p.H+1)]
    X = [tuple(maxsum(x,p.a,p.b,t) for t in (z,v)) for x in range(p.W+1)]
    assert Y==[mp._vertical(p,y,z,v) for y in range(p.H+1)]
    assert X==[mp._horizontal(p,x,z,v) for x in range(p.W+1)]
    for table in X,Y:
        assert table[0]==(0,0)
        assert all(i<=k and j<=l for (i,j),(k,l) in zip(table,table[1:]))
    assert sum(i*j for i,j in zip(X[-1],Y[-1]))==mp._bound(p,z,v)*z
    for w,h in [(p.a,p.b),(p.b,p.a)]:
        if p.W<w or p.H<h:
            continue
        mins = [min(X[x+w][j]-X[x][j] for x in range(p.W+1-w)) for j in (0,1)]
        for y in range(p.H+1-h):
            assert sum(mins[j]*(Y[y+h][j]-Y[y][j]) for j in (0,1))>=z
        stats["placements by prefixes"]+=(p.W-w+1)*(p.H-h+1)


def run():
    stats=Counter()
    examples=[(137,30,7,9,65),(617,134,31,41,65),(56,21,5,6,39)]
    for args in examples:
        proof=mp.find(*args)
        assert proof and mp.verify(*args,proof) and not mp.find(*args[:-1],args[-1]-1)
        for invalid in (False, None, tuple(proof), tuple.__new__(mp.Price,()),
                        proof._replace(flip=0), proof._replace(z_num=True),
                        proof._replace(v_den=0), proof._replace(z_den=-1),
                        proof._replace(v_num=-1), proof._replace(z_num=0)):
            assert not mp.verify(*args,invalid)
        print(args,proof,mp.limit(*args[:4],proof))
    for args in [examples[0],examples[-1],(61,275,18,14,65),(3,5,2,3,3),
                 (17,16,5,6,11),(20,19,3,4,33),(5,17,4,6,7)]:
        proof=mp.find(*args)
        if proof is not None:
            literal(args,proof,stats)
    rng=Random(123)
    for m in range(2,13):
        for s in range(1,m):
            for k in range(3):
                gap=k+1
                a=gap*s+1+rng.randrange(1,4)
                while gcd(a,gap)>1:
                    a+=1
                b=a+gap
                H=m*a+s*gap+rng.randrange(min(gap,a-s*gap))
                W=rng.randrange(1,9*a)
                p=mp._axis(W,H,a,b)
                assert (p.m,p.s)==(m,s)
                piece_test(p,stats)
                z=(1+p.Z)/2
                v=(p.rho+1)*z/2
                prefixes(p,z,v,stats)
                if k==0:
                    for z,v in ((p.Z,p.Z),(p.Z,p.rho*p.Z),(Q(1),p.rho)):
                        prefixes(p,z,v,stats)
                stats["variable boards"]+=1
    for j in (2,17,2**97+1,2**513+11,2**1024+13):
        s,c=2*j+3,j+1
        q=(c-1)*(s+1)+1
        u=(c*(s+1)+1)*j
        a,b=q*u+1,(q+1)*u+1
        H=q*a+s*b
        t=c*u
        W=t*q*b+u-j
        n=t*(q*q+s*(q+1))
        for A,B in ((W,H),(H,W)):
            g=7
            raw=g*A+3,g*B+6,b*g,a*g
            rec=mp.find(*raw,n)
            assert rec and mp.verify(*raw,n,rec)
            assert mp.box(*raw,rec,0,0,*raw[:2])==mp.limit(*raw,rec)<n
            for x,y in ((0,0),(raw[0]-g*b,raw[1]-g*a),(g*A//2,g*B//2)):
                assert mp.box(*raw,rec,x,y,x+g*b,y+g*a)>=1
                stats["large tile queries"]+=1
            stats["largest target in bits"]=max(n.bit_length(),stats["largest target in bits"])
    print(dict(stats))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python assertions.")
    run()
