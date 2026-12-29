"""Direct placement and geometry checks for boundary holes and reduction."""
from collections import Counter
from itertools import product
from math import gcd

from audit_one_hole_splits import bits,exact,locations
from one_hole_splits import hole_classes,pack,spectrum,verify


def edge_cases():
    checks = Counter()
    for a,b in [(1,2),(1,3),(2,3),(2,5),(3,4),(3,5),(4,5)]:
        for W in range(1,12):
            for H in range(1,W+1):
                run = exact(W,H,a,b)
                args = W,H,a,b
                for w,h in product(range(1,W+1),range(1,H+1)):
                    if w==h==1 or W*H==w*h or (W*H-w*h)%(a*b):
                        continue
                    if any(w%m==0 or h%m==0 for m in (a,b) if m>1):
                        continue
                    allpos = locations(args,w,h)
                    for x,y in product(range(W-w+1),range(H-h+1)):
                        if min(x,y,W-w-x,H-h-y):
                            continue
                        gap = x,y,w,h
                        expected = run(gap)
                        actual = spectrum(*args,gap)
                        assert bits(actual)==allpos.get((x,y),0)==expected, (args,gap,expected,actual)
                        checks['positions'] += 1
                        checks['feasible'] += bool(expected)
                        for k in range(expected.bit_length()):
                            if expected>>k&1:
                                plan = pack(*args,k,gap)
                                assert verify(*args,k,plan,gap)
                                checks['plans'] += 1
    print('Exhaustive boundary check',dict(checks),flush=True)


def larger():
    count = plans = 0
    # Touch each edge with the same shape, including full-width examples
    # and margins allowing different fillability on the two axes.
    for a,b in ((2,3),(3,4),(3,5),(4,5),(5,7)):
        p = a*b
        choices = [i for i in range(1,p) if i%a and i%b]
        for w,h in product(choices,repeat=2):
            for X,Y in ((0,2),(2,0),(2,3),(3,2)):
                W,H = w+p*X,h+p*Y
                args = W,H,a,b
                possible = locations(args,w,h)
                def fillable(d):
                    return any((d-i*a)%b==0 for i in range(d//a+1))
                fw,fh = fillable(w),fillable(h)
                for i,j in product(range(X+1),range(Y+1)):
                    x,y = p*i,p*j
                    gap = x,y,w,h
                    ok = (fw and Y>0) or (fh and X>0) or (0<i<X and 0<j<Y)
                    span = spectrum(*args,gap)
                    assert bool(span)==ok==((x,y) in possible), (args,gap,span,ok)
                    count += 1
                    if not ok:
                        continue
                    for k in {span.first, span.last,span.first+p*((span.last-span.first)//(p*2))}:
                        plan = pack(*args,k,gap)
                        assert verify(*args,k,plan,gap)
                        if not min(x,y,W-w-x,H-h-y):
                            assert len(plan.grids)<=8
                        plans += 1
    print('Larger signed frames',count,'positions,',plans,'plans',flush=True)


def scaling():
    covers = 0
    for a,b in ((2,2),(2,4),(2,6),(3,6),(4,6),(4,8)):
        g = gcd(a,b)
        for W in range(2,12):
            for H in range(2,W+1):
                args = W,H,a,b
                run = exact(*args)
                for w,h in product(range(1,W),range(1,H)):
                    if (W*H-w*h)%(a*b):
                        continue
                    if (not any(v%g for v in (W,H,w,h)) and
                            any(w%m==0 or h%m==0 for m in (a,b) if m>g)):
                        continue
                    origins = locations(args,w,h)
                    for x,y in product(range(W-w+1),range(H-h+1)):
                        hole = (x,y,w,h)
                        raw = run(hole)
                        assert origins.get((x,y),0)==raw==bits(spectrum(*args,hole)), (args,hole)
                        covers += 1
    for factor in (2,17,2**1000+7):
        for args,gap in [((46,46,3,5),(15,15,1,1)),((16,8,3,5),(6,3,4,2)),
                         ((11,7,1,2),(0,0,1,1))]:
            scaled = tuple(t*factor for t in args)
            removed = tuple(t*factor for t in gap)
            span = spectrum(*scaled,removed)
            assert span==spectrum(*args,gap)
            assert span is not None
            for k in (span.first,span.last):
                assert verify(*scaled,k,pack(*scaled,k,removed),removed)
            assert spectrum(*scaled,(removed[0]+1,*removed[1:])) is None
    print('Noncoprime direct comparisons',covers,'and scaling through 1001-bit factors',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions')
    assert not hole_classes(13,13,3,5,1,1)
    edge_cases()
    larger()
    scaling()
