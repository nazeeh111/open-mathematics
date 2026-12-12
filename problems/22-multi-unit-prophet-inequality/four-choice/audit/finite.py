"""Independent exact and interval replay of witness files from search.cpp."""
from bisect import bisect_right
from math import comb
from pathlib import Path
from fractions import Fraction as Q
from itertools import product

if not __debug__: raise SystemExit('requires assertions')
U = 2**61  # integers for witness probabilities, values, ratio
W = 2**256 # integers for occupancy and counterfactual continuation value

def check(n, lo, hi):
    h, q, t, p, x = [list(map(int,row.split())) for row in Path('w'+str(n)).read_text().splitlines()]
    N, c, L = h
    m = n-4
    assert (n,lo)==(N,L) and 0<c<=U and 0<lo<=hi<=U
    assert all(len(v)==4*m and all(0<=z<=U for z in v) for v in (q,t,p,x))
    assert p==sorted(p)
    # Binomial terms use only the k=0,1,2,3 tails. Compute an enclosing
    # interval of the common power directly for small n, recursively for larger n.
    # Return B_hi, B_lo, B'_hi, B'_lo in units of 1/(W U^4).
    Z = W*U**4
    def layers(u):
        a = U-u
        if n<=77:
            left, rem=divmod(a**m*W,U**m)
            right=left+bool(rem)
        else:
            left=right=W
            for digit in bin(m)[2:]:
                left=left*left//W
                right=-(-right*right//W)
                if digit=='1':
                    left=left*a//U
                    right=-(-right*a//U)
        deficit=sum((4-i)*comb(n,i)*u**i*a**(4-i) for i in range(4))
        slope=n*U*sum(comb(n-1,i)*u**i*a**(3-i) for i in range(4))
        return 4*Z-deficit*left, 4*Z-deficit*right, slope*right, slope*left

    # Advance one observation at a time and index cells by remaining capacity.
    visits=[0,0,0,0,W]
    pieces=[]
    forced=0
    for i in range(n,0,-1):
        nxt=[0]*5
        for j in range(1,min(4,i)+1):
            if i-j>m: continue
            if i==j:
                forced+=visits[j]
                nxt[j-1]+=visits[j]
            else:
                rate=q[(j-1)*m+(i-j-1)]
                pieces.append((rate,visits[j]))
                nxt[j-1]+=visits[j]*rate//U
                nxt[j]+=visits[j]*(U-rate)//U
        visits=nxt
    assert len(pieces)==4*m
    pieces.sort()
    flat=0
    active=sum(v for _,v in pieces)+forced
    assert active*U>=n*lo*W
    margin=None
    for i,(rate,v) in enumerate(pieces):
        active-=v
        flat+=rate*v
        b,_,s_hi,s_lo=layers(t[i])
        for u in (rate,pieces[i+1][0] if i+1<len(pieces) else U):
            tangent=b*U+(u-t[i])*(s_hi if u>=t[i] else s_lo)
            # (flat + u active)/(W U) >= (lo/U) tangent/(Z U).
            gap=(flat+u*active)*U**5-lo*tangent
            assert gap>=0,(n,i,gap)
            margin=gap if margin is None else min(margin,gap)
    assert active==forced
    # Include zero explicitly. Prefix sums give the expectated maximum for
    # each adjacent pair of continuations in units of 1/(W U).
    atoms=sorted([(0,U-p[-1])]+[(v,end-start) for v,start,end in zip(x,[0]+p,p)])
    heights=[]
    mass=[0]
    value=[0]
    for v,f in atoms:
        heights.append(v)
        mass.append(mass[-1]+f)
        value.append(value[-1]+v*f)
    assert mass[-1]==U
    prophet=n*c*Z
    for i in range(1,len(atoms)):
        prophet+=(heights[i]-heights[i-1])*layers(U-mass[i])[1]
    vals=[0]*5
    for _ in range(n):
        nxt=[0]
        for use,skip in zip(vals,vals[1:]):
            k=bisect_right(heights,(skip-use)*U//W)
            total=c*W+skip*mass[k]+use*(U-mass[k])+(value[-1]-value[k])*(W//U)
            nxt.append(-(-total//U))
        vals=nxt
    # prophet/(U Z) lower, vals[-1]/W upper.
    excess=hi*prophet-vals[-1]*U**6
    assert excess>=0
    print('n',n,'pieces',len(pieces),'min lower slack',float(margin/(Z*U**2)),'upper slack',float(excess/(Z*U**2)),flush=True)

def odds():
    # Enumerate full seven-observation paths and solve the ordinary DP directly.
    w,c=Q(2,5),Q(3,5)
    p=w
    q=p/(p+10**9*(1-p))
    options=[(0,1-p),(w/p,p-q),(w/p+c/q,q)]
    prophet=0
    for state in product(options,repeat=7):
        probability=1
        for _,wt in state: probability*=wt
        prophet+=probability*sum(sorted(r for r,_ in state)[-2:])
    v=[0,0,0]
    for _ in range(7):
        v=[0]+[sum(wt*max(skip,use+r) for r,wt in options) for skip,use in zip(v[1:],v)]
    assert v[2]*2000<1847*prophet
    print('7 ordinary',float(v[2]/prophet))
    # Work directly with Bernstein polynomials. For a degree-d coefficient
    # vector z and a scalar affine function with values l,r at the endpoints,
    # express the product in degree d+1.
    def times(z,l,r):
        m=len(z)
        return [(Q(m-i,m)*l*u + Q(i,m)*r*v) for i,(u,v) in enumerate(zip(z+[0],[0]+z))]
    def add(u,v):return [a+b for a,b in zip(u,v)]
    def mid(z):return sum(comb(len(z)-1,i)*x for i,x in enumerate(z))/2**(len(z)-1)
    def cover(a,b,d):
        values=[[Q(0)]]*3
        # Track Pr(exactly j positive draws) for j=0,1. The auxiliary
        # prophet gets c+w Pr(at most one previous positive) at each step.
        z=[Q(1)]
        one=[Q(0)]
        prop=[Q(0)]
        up=lambda t:times(t,1,1)
        take=lambda t:times(t,a,b)
        drop=lambda t:times(t,1-a,1-b)
        for i in range(8):
            prop=up([u+c+w*(v+h) for u,v,h in zip(prop,z,one)])
            z,one=drop(z),add(take(z),drop(one))
            nxt=[up(values[0])]
            for s,r in zip(values[1:],values):
                use=[1+x for x in add(drop(s),take(r))]
                wait=[c+x for x in up(s)]
                nxt.append(max((use,wait),key=mid))
            values=nxt
        g=min(h-Q(2309,2500)*k for h,k in zip(values[2],prop))
        if g>=0:return 1,d,g
        assert d<18
        i,u,x=cover(a,(a+b)/2,d+1)
        j,v,y=cover((a+b)/2,b,d+1)
        return i+j,max(u,v),min(x,y)
    result=cover(Q(0),Q(1),0)
    assert result==(12,6,Q(24941021629,48103633715200000))
    print('8 degree-8 Bernstein',result)
    r=Q(99,100)
    assert Q(2309,2500)-14*r/(r+10**9*(1-r))>Q(92359,100000)
    assert 1-4*w*(1-r)/r>Q(92359,100000)

if __name__=='__main__':
    odds()
    rows=[tuple(map(int,x.split())) for x in Path('sample').read_text().splitlines()]
    assert len(rows)==13
    for row in rows:check(*row)
