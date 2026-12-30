"""Check recovery of a horizontal coordinate from an integer row profile."""
from collections import Counter
from itertools import product
from random import Random

from one_hole_splits import hole_classes,pack,verify
from row_totals import interval


def compare(args,stats):
    W,H,a,b,w,h = args
    classes = hole_classes(*args)
    positions = {}
    for c in classes:
        x,y,_,_ = c.hole
        for i in range(c.rows):
            D = y+i*c.step
            assert D not in positions
            positions[D] = (x,c.counts)
    for D in range(H-h+1):
        runs = [(z,F) for z,F in ((D,W),(h,W-w),(H-D-h,W)) if z]
        profile = interval(a,b,runs)
        stats['lower margins'] += 1
        if profile is None:
            assert D not in positions, (args,D)
            continue
        assert D in positions, (args,D,profile)
        x,counts = positions[D]
        assert (counts.first,counts.last,counts.step)==(
            profile.first,profile.last,profile.step), (args,D)
        stats['feasible'] += 1
        stats['positive left'] += x>0
        stats['multiple counts'] += counts.first!=counts.last
        gap = (x,D,w,h)
        for k in {counts.first,counts.last}:
            plan = pack(W,H,a,b,k,gap)
            assert verify(W,H,a,b,k,plan,gap)
            stats['plans'] += 1


def small():
    stats = Counter()
    for a,b in ((1,2),(1,3),(2,3),(2,5),(3,4),(3,5)):
        for W,H in product(range(1,11),repeat=2):
            for w,h in product(range(1,W+1),range(1,H+1)):
                if W*H==w*h or (W*H-w*h)%(a*b):
                    continue
                if any(w%m==0 or h%m==0 for m in (a,b) if m>1):
                    continue
                compare((W,H,a,b,w,h),stats)
    print('Small horizontal recovery',dict(stats),flush=True)


def special():
    stats = Counter()
    rng = Random(185805)
    for a,b in ((2,3),(3,4),(3,5),(4,5),(4,7)):
        p = a*b
        widths = [q for q in range(1,2*p) if q%a and q%b]
        for e,f in product((1,-1),repeat=2):
            for _ in range(12):
                w,h = rng.choices(widths,k=2)
                def length(z):
                    t = max(0 if (e,f)==(1,1) else 1,rng.randrange(4))
                    return t*p + next(i for i in range(p) if (i-e*z)%a==(i-f*z)%b==0)
                W,H = length(w),length(h)
                if W>=w and H>=h and W*H>w*h:
                    compare((W,H,a,b,w,h),stats)
        # The unfillable pair forces strictly positive margins and
        # two full horizontal periods when both signs are positive.
        for M in (1,2,3):
            W,H = M*p+1,2*p+1
            hit = interval(a,b,((p,W),(1,W-1),(p,W)))
            assert bool(hit)==(M>=2)
            at_level = any(0<=p-c.hole[1]<c.step*c.rows and (p-c.hole[1])%c.step==0
                           for c in hole_classes(W,H,a,b))
            assert at_level==bool(hit)
            assert not interval(a,b,((1,W-1),(2*p,W)))
    print('Signed horizontal recovery',dict(stats),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions')
    small()
    special()
