"""Exercise the residue distinction when a movable hole has two positions."""
from collections import Counter
from math import gcd
from random import Random

from sliding_hole import movable, line


def compare(args,stats):
    W,H,a,b,w,h = args
    g = gcd(a,b)
    p = (a//g)*(b//g)
    answers = movable(*args)
    if len(answers)<2:
        return
    x,y = answers
    r,s = x.counts,y.counts
    assert p%2==0
    assert (r.first-s.first)%p==p//2, (args,x,y)
    assert (r.last-s.last)%p==p//2
    stats['pairs'] += 1
    stats['unequal spans'] += (r.last-r.first)!=(s.last-s.first)
    n = (W*H-w*h)//(a*b)
    for candidate in answers:
        # Test the count residues by the first moment of the forced jumps.
        D = candidate.hole[1]//g
        for m,q,count in ((a//g,b//g,candidate.counts.first),
                          (b//g,a//g,n-candidate.counts.first)):
            if m==1:
                continue
            inv = pow(q,-1,m)
            alpha = W//g*inv%m
            prev = alpha if D%m==0 else 0
            jump = (prev-w//g*inv)%m-prev
            moment = alpha*(H//g)+jump*(h//g)
            assert (moment-m*count)%(m*m)==0
            stats['residue formulas'] += 1
        mirror = line(H,W,b,a,h,w,candidate.hole[0])
        assert mirror is not None
        assert mirror.hole[:2] == candidate.hole[1::-1]
        assert (mirror.counts.first,mirror.counts.last)==(
            n-candidate.counts.last,n-candidate.counts.first)
        for k in {candidate.counts.first,candidate.counts.last}:
            plan = candidate.pack(k)
            assert plan is not None
            stats['plans'] += 1

def main():
    stats = Counter()
    rng = Random(3773548)
    for e,o in ((2,1),(2,3),(4,3),(8,5),(10,7),(12,11),(16,13),(46,81)):
        for _ in range(75):
            p = e*o
            w,h = (e*rng.randrange(0,3*o)+e//2 for _ in range(2))
            if w%o and h%o:
                sign = rng.choice((-1,1))
                r,s = sign*w%o,sign*h%o
            else:
                r,s = 0,rng.randrange(o)
                if rng.randrange(2):
                    r,s = s,r
            def lift(z,t):
                return z+p*rng.randrange(2,7)+e*((t-z)*pow(e,-1,o)%o)
            W,H = lift(w,r),lift(h,s)
            a,b = sorted((e,o))
            g = rng.choice((1,1,2,7,2**80+9))
            args = tuple(g*t for t in (W,H,a,b,w,h))
            compare(args,stats)
    print('Ambiguous signs',dict(stats),flush=True)

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions')
    main()
