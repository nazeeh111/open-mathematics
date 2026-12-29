"""Reproducible finite checks for the one-hole orientation theorem.

The finite oracle searches placements directly by the first uncovered cell.
Each result bit records one attainable count. The oracle uses no congruence
or four-arm construction. Python 3.10 or newer suffices.
"""
import argparse
from collections import Counter
from itertools import product
from math import gcd
from random import Random

from one_hole_splits import Plan,pack,spectrum,hole_classes,verify


class _Oracle:
    """Direct cell recursion with reflection and translated subproblem reuse."""

    def __init__(self,W,H,a,b):
        self.W,self.H = W,H
        self.full = (1<<(W*H))-1
        self.memo = {}
        self.masks = []
        for u,v,delta in ((b,a,1),(a,b,0)):
            if u<=W and v<=H:
                shape = sum(((1<<u)-1) << (W*i) for i in range(v))
                self.masks.append((u,shape,delta))

    def solve(self,free):
        if not free:
            return 1
        # Translate away the empty rows below the first uncovered cell.
        y,x = divmod((free & -free).bit_length()-1,self.W)
        free >>= y*self.W
        cached = self.memo.get(free)
        if cached is not None:
            return cached
        ans = 0
        for u,shape,delta in self.masks:
            box = shape<<x
            if x+u<=self.W and free & box == box:
                ans |= self.solve(free^box)<<delta
        self.memo[free] = ans
        return ans

    def __call__(self,hole):
        x,y,w,h = hole
        # Reflections preserve orientations and put the hole early in row order.
        x,y = min(x,self.W-w-x),min(y,self.H-h-y)
        taken = sum(((1<<w)-1) << (x+self.W*i) for i in range(y,y+h))
        if len(self.memo)>180000:
            self.memo.clear()
        return self.solve(self.full^taken)


def exact(W,H,a,b):
    """Use the shorter board side as row width, preserving the counted label."""
    if W<=H:
        return _Oracle(W,H,a,b)
    transposed = _Oracle(H,W,b,a)
    return lambda hole: transposed((hole[1],hole[0],hole[3],hole[2]))


def bits(counts):
    if counts is None:
        return 0
    return sum(1 << k for k in range(counts.first,counts.last+1,counts.step))


def checked(args,gap,run):
    expected = run(gap)
    got = spectrum(*args,gap)
    assert bits(got)==expected, (args,gap,got,bin(expected))
    plans = 0
    labels = range(expected.bit_length())
    if args[2]==args[3] and labels:
        labels = {0,labels[-1]}
    for k in labels:
        if expected >> k & 1:
            plan = pack(*args,k,gap)
            assert verify(*args,k,plan,gap), (args,k,gap,plan)
            plans += 1
    return expected,plans


def locations(args,w,h):
    actual = {}
    found = hole_classes(*args,w,h)
    assert len(found)<=2
    for c in found:
        x,y,_,_ = c.hole
        for i,j in product(range(c.columns),range(c.rows)):
            pos = (x+i*c.step,y+j*c.step)
            assert pos not in actual
            actual[pos] = bits(c.counts)
    return actual


def small(limit=11):
    stats = Counter()
    for W in range(1,limit+1):
        for H in range(1,W+1):
            for b in range(1,7):
                for a in range(1,b+1):
                    args = W,H,a,b
                    run = exact(*args)
                    if (W*H-1)%(a*b)==0:
                        total = 0
                        placements = {}
                        for x,y in product(range(W),range(H)):
                            expected,plans = checked(args,(x,y,1,1),run)
                            total |= expected
                            if expected:
                                placements[x,y] = expected
                            stats['cells'] += 1
                            stats['cells yes'] += bool(expected)
                            stats['cell plans'] += plans
                        got = 0
                        for c in hole_classes(*args):
                            gap,span = c.hole,c.counts
                            got |= bits(span)
                            assert run(gap)==bits(span)
                        assert got==total, (args,bin(got),bin(total))
                        assert locations(args,1,1) == placements
                        stats['movable'] += 1
                        for k in range(total.bit_length()):
                            if total >> k & 1:
                                assert verify(*args,k,pack(*args,k))
                    if gcd(a,b)!=1:
                        continue
                    for w,h in product(range(1,W-1),range(1,H-1)):
                        if w==h==1 or (W*H-w*h)%(a*b):
                            continue
                        if any(not (w%m and h%m) for m in (a,b) if m>1):
                            continue
                        placements = {}
                        for x,y in product(range(1,W-w),range(1,H-h)):
                            expected,plans = checked(args,(x,y,w,h),run)
                            if expected:
                                placements[x,y] = expected
                            stats['frames'] += 1
                            stats['frames yes'] += bool(expected)
                            stats['frame plans'] += plans
                        interior = {pos:mask for pos,mask in locations(args,w,h).items()
                                    if 0<pos[0]<W-w and 0<pos[1]<H-h}
                        assert interior == placements, (args,w,h)
                    del run
    print('Exhaustive boards through',limit,dict(sorted(stats.items())),flush=True)


def random_frames():
    rng = Random(39116)
    stats = Counter()
    for _ in range(600):
        a,b = sorted(rng.sample(range(1,18),2))
        if gcd(a,b)!=1:
            continue
        A = a*b
        choices = [i for i in range(1,2*A+1)
                   if all(i%m for m in (a,b) if m>1)]
        w,h = rng.choices(choices,k=2)
        e,f = (rng.randrange(2) if a>1 else 1),rng.randrange(2)
        def margin(t):
            # Enumerate the first compatible positive margin in this
            # small experiment, then add a few arbitrary full periods.
            z = next(i for i in range(1,A+1)
                     if (i+e*t)%a==(i+f*t)%b==0)
            return z+A*rng.randrange(4)
        x,r,y,u = margin(w),margin(w),margin(h),margin(h)
        W,H = x+w+r,y+h+u
        args,gap = (W,H,a,b),(x,y,w,h)
        got = spectrum(*args,gap)
        stats['frames'] += 1
        possible = all(any((t-i*a)%b==0 for i in range(t//a+1)) for t in (x,r,y,u))
        assert (got is not None)==possible
        if got:
            assert locations(args,w,h).get((x,y)) == bits(got)
            stats['yes'] += 1
            first,last = got.first,got.last
            n = (W*H-w*h)//A
            flip = spectrum(H,W,b,a,(y,x,h,w))
            assert (n-last,n-first)==(flip.first,flip.last)
            for k in {first,last,rng.randrange(first,last+1,A)}:
                plan = pack(*args,k,gap)
                assert verify(*args,k,plan,gap)
                stats['plans'] += 1
                stats['max grids'] = max(stats['max grids'],len(plan.grids))
                assert not verify(*args,k,Plan(gap,plan.grids[:-1]),gap)
                assert not verify(*args,k+1,plan,gap)
            assert pack(*args,first+1,gap) is None
        else:
            assert pack(*args,0,gap) is None
    print('Random frames',dict(sorted(stats.items())),flush=True)


def large():
    for r in (10,50,300,2000):
        a = 2**r+3
        b,A = a+1,a*(a+1)
        M,N = a+6,2*a+1
        args = A*M+1,A*N+1,a,b
        gap = (A*(M//2),A*(N//2),1,1)
        counts = spectrum(*args,gap)
        assert counts.first==b*N+a*(b-1)*M
        assert counts.last-counts.first==A*(M*N-M-N)
        for k in (counts.first,counts.last,counts.first+A*((M*N-M-N)//3)):
            assert verify(*args,k,pack(*args,k,gap),gap)
            assert verify(*args,k,pack(*args,k))
        assert pack(*args,counts.first-A) is None
        assert pack(*args,counts.last+A) is None
        assert pack(*args,counts.first+1,gap) is None
    print('Large tests through 2001-bit tile sides',flush=True)


def previous():
    import one_vacancy as old
    stats = Counter()
    for b in range(3,12):
        for a in range(2,b):
            if gcd(a,b)!=1:
                continue
            A = a*b
            for W in range(2,5*A+2):
                if gcd(W,A)!=1:
                    continue
                for H in range(pow(W,-1,A),5*A+2,A):
                    args = W,H,a,b
                    earlier = old.find_hole(*args)
                    choices = hole_classes(*args)
                    assert bool(choices) == bool(earlier), (args,choices,earlier)
                    stats['boards'] += 1
                    for c in choices:
                        (x,y,w,h),span = c.hole,c.counts
                        grids = old.one_vacancy_grids(*args,x,y)
                        k = sum((X//s)*(Y//t) for _,_,X,Y,s,t in grids if s==b)
                        assert k in span and verify(*args,k,Plan((x,y,w,h),grids))
                        stats['plans'] += 1
    print('Earlier one-vacancy criterion',dict(stats),flush=True)


def examples():
    assert spectrum(46,46,3,5,(15,15,1,1)).first==48
    assert [k for k in range(142) if pack(46,46,3,5,k)]==[48,63,78,93]
    assert not hole_classes(16,16,3,5)
    assert pack(31,31,3,5,32) is not None
    assert pack(31,31,3,5,17) is None
    assert pack(5,5,1,2,3).hole==(1,1,1,1)
    print('Examples passed',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--previous',action='store_true',help='also check project one_vacancy.py')
    parser.add_argument('--limit',type=int,default=11)
    options = parser.parse_args()
    examples()
    random_frames()
    large()
    if options.previous:
        previous()
    small(options.limit)
