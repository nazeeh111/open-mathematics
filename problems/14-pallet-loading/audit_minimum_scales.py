"""Independent direct enumeration to check the shortest lists for pairs of integer counts."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from minimum_scales import minimum as shortest, verify, minimum_scales


def minimum(W,H,a,b,free):
    args = W,H,a,b
    proof = shortest(*args,free_caps=free)
    assert verify(*args,proof,free_caps=free)
    scales = minimum_scales(*args,free_caps=free)
    assert len(scales)==len(proof.rows)
    return tuple((*scale.ratios(),r) for scale,r in zip(scales,proof.rows))


def direct(W,H,a,b,free):
    h=H//(a*b)
    V=[(h*b*j,h*a*((W-b*j)//a)) for j in range(W//b+1)]
    K,L=V[-1][0]+(not free),V[0][1]+(not free)
    Y=list(product(range(K+1),range(L+1)))
    intervals={}
    for k,l in Y:
        lo,hi=Q(0),Q(1)
        for x,y in V:
            d=k-l-x+y
            if d>0:
                lo=max(lo,Q(y-l,d))
            elif d<0:
                hi=min(hi,Q(y-l,d))
            elif l<=y:
                hi=lo
                break
            if lo>=hi:break
        if lo<hi:
            intervals[k,l]=(lo,hi)
    # Exact lower bound from disjoint open intervals.
    r=Q(0)
    cnt=0
    for lo,hi in sorted(intervals.values(),key=lambda x:x[1]):
        if lo>=r:
            cnt+=1
            r=hi
    tests=minimum(W,H,a,b,free)
    assert len(tests)==cnt,(W,H,a,b,free,cnt,tests)
    for z,w,(A,B,C) in tests:
        assert z>0 and w==Q(b,a) and z/w==Q(A,B)
        sx=max((W-b*j)//a+j*z for j in range(W//b+1))
        assert h*b*sx*B==w*C
    assert {y for y in Y if any(A*y[0]+B*y[1]>C for z,w,(A,B,C) in tests)}==intervals.keys()
    return len(Y),cnt


def main():
    stats=Counter()
    for b in range(1,7):
        for a in range(1,b+1):
            for h in (1,2):
                for W in sorted({b,2*b-1,2*b,b+a,a*b+b,a*b-1}):
                    if W<b: continue
                    for free in (True,False):
                        pairs,cnt=direct(W,h*a*b,a,b,free)
                        stats['exhaustive instances']+=1
                        stats['points']+=pairs
                        stats['tests']+=cnt
    print(dict(stats),flush=True)
    for f in (False,True):
        print((9,6,2,3),f,minimum(9,6,2,3,f),flush=True)
    for r in (5,11,47,151):
        a=(1<<r)-1
        b=a+1
        W=(a+1)*b
        for free in (False,True):
            for h in (1,2,3,4):
                tests=minimum(W,h*a*b,a,b,free)
                assert len(tests)==(1 if h==1 else 2)
        print('verified through',r,'power bits',flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
