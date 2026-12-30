"""Compare strict profile tests to direct enumeration, using exact arithmetic.

This finite oracle lists all wall populations and all active crossings.
It checks both the infimum and attainment and every integer split at
the selected totals. The implementation under test never scans a wall.
"""
from fractions import Fraction as Q
from itertools import combinations, product, pairwise
from math import floor, lcm
from random import Random

import equivalent_scales as eq
import scale_bounds as base


def data(D, a, b):
    fits = [(i,j) for j in range(D//b+1) for i in range((D-j*b)//a+1)]
    excluded = [((D-j*b)//a+1,j) for j in range(D//b+1)] + [(0,D//b+1)]
    lower = max(Q(i-h,r-j) for (i,j),(h,r) in product(fits,excluded) if r>j)
    upper = min(Q(i-h,r-j) for (i,j),(h,r) in product(fits,excluded) if r<j)
    assert (lower,upper)==eq.ratios(D,a,b)

    def wall(z):
        return max(i+j*z for i,j in fits)

    active = set()
    end = [(i,j) for i,j in fits if i*a+j*b>D-a]
    for (i,j),(h,r) in combinations(end,2):
        t = Q(i-h,r-j)
        if lower<t<upper and i+j*t==wall(t):
            active.add(t)
    assert len(active)<=1
    return sorted(active|{lower,upper}),wall


def allowed(W,H,dims,s):
    a,b = dims[::-1] if s.reverse else dims
    for D,z in zip((W,H),s.ratios()):
        x = max((D-j*b)//a+j*z for j in range(D//b+1))
        if x>=min([(D-j*b)//a+1+j*z for j in range(D//b+1)]+[(D//b+1)*z]):
            return False
    return True


def rhs(X,Y):
    d = lcm(X.denominator,Y.denominator)
    x,y = int(X*d),int(Y*d)
    return Q(x*y-min(x%d*(y%d),(-x%d)*(-y%d)),d*d)


def unit(W,H,a,b):
    zs,X = data(W,a,b)
    ws,Y = data(H,a,b)
    # Enumerate all vertices of the common-scale subdivision.
    left,right = max(zs[0],ws[0]),min(zs[-1],ws[-1])
    knots = {left,right}|{t for t in zs+ws if left<t<right}
    level = W//a+H//a+1
    for m,n in pairwise(sorted(knots)):
        r,s = X(m)+Y(m),X(n)+Y(n)
        if r<level<s:
            knots.add(m+(n-m)*(level-r)/(s-r))
    tests = knots|{(m+n)/2 for m,n in pairwise(sorted(knots))}
    common = min((rhs(X(t),Y(t))/t, t in (left,right)) for t in tests)
    pairs = set(product(zs,ws))
    for z in zs:
        for w,v in pairwise(ws):
            if Y(w)<level-X(z)<Y(v):
                pairs.add((z,w+(v-w)*(level-X(z)-Y(w))/(Y(v)-Y(w))))
    for w in ws:
        for z,t in pairwise(zs):
            if X(z)<level-Y(w)<X(t):
                pairs.add((z+(t-z)*(level-Y(w)-X(z))/(X(t)-X(z)),w))
    return common,[(z,w,rhs(X(z),Y(w))) for z,w in pairs]


def run():
    rand=Random(55)
    boards={(W,H,a,b) for a in range(1,5) for b in range(a,6)
            for H in range(b,9) for W in range(H,10)}
    for _ in range(240):
        a,b=sorted(rand.choices(range(2,15),k=2))
        boards.add((rand.randint(b,32),rand.randint(b,32),a,b))
    boards.update([(39,15,4,5),(24,22,3,5),(14,13,3,4),(164,135,7,23)])
    points = totals = probes = unattained = 0
    for args in sorted(boards):
        W,H,a,b=args
        c1,p1 = unit(W,H,a,b)
        c2,p2 = unit(W,H,b,a)
        best,missing = min(c1,c2)
        c = eq.common(*args)
        assert (best,not missing)==(c.value,c.attained), (args,c,best,missing)
        unattained+=missing
        n0,s=eq.rounded(*args)
        assert n0==floor(best) and allowed(W,H,(a,b),s)
        rule=base.inequality(*args,s)
        assert rule.h==rule.v and rule.bound//rule.h==n0
        both=p1+[(w,z,r) for z,w,r in p2]
        assert len(both)<=30
        probes+=len(both)
        for n in range(max(1,n0-2),n0+3):
            passed=[k for k in range(n+1)
                    if all(z*k+w*(n-k)<=r for z,w,r in both)]
            interval=(min(passed),max(passed)) if passed else None
            assert eq.orientations(*args,n)==interval,(args,n,interval)
            pair=eq.exclusion(*args,n)
            assert (pair is None)==bool(passed)
            if pair:
                assert all(allowed(W,H,(a,b),x) for x in pair)
                assert eq.verify(*args,n,pair)
            totals+=1
            points+=n+1
    print("boards, unattained infima, limiting tests, totals, splits",
          len(boards),unattained,probes,totals,points)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("run without -O")
    run()
