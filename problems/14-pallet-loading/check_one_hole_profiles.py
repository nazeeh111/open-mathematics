"""Direct row-profile reachability, figure checks, and optional sample comparison.

The reachability check keeps the occupied lengths of the next b-1 rows.
For a prescribed row width, try all pairs of horizontal and vertical
starts. No congruence bounds or knowledge of the placement are used.
"""
import argparse
from math import gcd
from pathlib import Path
from random import Random
import re

from one_hole_splits import Plan,pack,spectrum,verify


def reachable(W,H,a,b,hole):
    _,y,w,h = hole
    return profile_counts([W-w if y<=row<y+h else W for row in range(H)],a,b)


def profile_counts(lengths,a,b):
    W = max(lengths)
    empty = (0,)*(b-1)
    states = {empty:1}
    for width in lengths:
        updated = {}
        for future,counts in states.items():
            free = width-(future[0] if future else 0)
            for c in range(free//b+1):
                d,r = divmod(free-c*b,a)
                if r:
                    continue
                before = future+(0,)
                new = tuple(before[i]+c*b*(i<a)+d*a for i in range(1,b))
                if any(z>W for z in new):
                    continue
                updated[new] = updated.get(new,0) | (counts<<c)
        states = updated
    mask = states.get(empty,0)
    return [i for i in range(mask.bit_length()) if mask>>i&1]


def check_profiles():
    rng = Random(6179)
    cases = {(46,46,3,5,15,15,1,1),(31,31,3,5,15,15,1,1),
             (16,8,3,5,6,3,4,2),(26,28,3,5,11,13,4,2)}
    for a,b in ((2,3),(2,5),(3,4),(3,5),(4,5)):
        p = a*b
        for _ in range(75):
            w,h = (rng.choice([t for t in range(1,p) if t%a and t%b])
                   for _ in range(2))
            e,f = rng.randrange(2),rng.randrange(2)
            def margin(z):
                return next(i for i in range(1,p+1) if (i+e*z)%a==(i+f*z)%b==0)
            x,y = margin(w),margin(h)
            W,H = 2*x+w,2*y+h
            if W<=42 and H<=52 and spectrum(W,H,a,b,(x,y,w,h)):
                cases.add((W,H,a,b,x,y,w,h))
    for W,H,a,b,x,y,w,h in sorted(cases):
        gap = x,y,w,h
        got = reachable(W,H,a,b,gap)
        span = spectrum(W,H,a,b,gap)
        assert span and got==list(range(span.first,span.last+1,span.step)), (W,H,a,b,gap,got,span)
    assert reachable(46,46,3,5,(16,15,1,1))==[48,63,78,93]
    assert spectrum(46,46,3,5,(16,15,1,1)) is None
    print("Row-profile comparisons",len(cases),"and one inadmissible shift",flush=True)


def profile_intervals():
    rng = Random(1741)
    wide = tested = 0
    for a,b in ((1,1),(1,2),(2,3),(3,4),(3,5)):
        for _ in range(24):
            H = rng.randint(5,14)
            F = [0]*H
            for _ in range(6):
                u,v = (a,b) if rng.randrange(2) else (b,a)
                y = rng.randrange(H-v+1)
                for t in range(y,y+v):
                    F[t] += u
            got = profile_counts(F,a,b)
            assert got and got==list(range(got[0],got[-1]+1,a*b))
            tested += 1
            wide += len(got)>1
    assert wide
    print('Arbitrary integer profile checks',tested,'including',wide,'with multiple totals',flush=True)


def figures():
    src = Path(__file__).with_name('one-hole-splits.tex').read_text()
    def grids(block):
        return tuple((x,y,u*i,v*j,u,v)
                     for x,y,u,v,i,j in (map(int,m) for m in
                       re.findall(r'\\tilegrid\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}',block)))
    common = grids(src.split(r'\newcommand{\startsquare}')[1].split(r'\newcommand{\markcores}')[0])
    blocks = src.split(r'\startsquare')[2:]
    assert len(common)==8 and len(blocks)==2
    for k,block in zip((48,93),blocks):
        gap = (15,15,1,1)
        plan = Plan(gap,common+grids(block.split(r'\markcores')[0]))
        assert verify(46,46,3,5,k,plan)
        if k==48:
            starts = [0]*46
            for X,Y,C,D,u,v in plan.grids:
                if u>v:
                    for j in range(Y,Y+D,v):
                        starts[j] += C//u
            assert starts == [8 if j in (0,3) else 3 if j in (15,18)
                              else 2 if (j<15 and j%3==0) or (15<j<=43 and j%3==1)
                              else 0 for j in range(46)]
            assert starts[1::5]==[0,2,0,2,0,0,2,0,0]
    arms = src.split(r'\label{dims}')[1].split(r'\label{fig:armsfig}')[0]
    gap = (6,3,4,2)
    assert verify(16,8,3,5,4,Plan(gap,grids(arms)),gap)
    assert spectrum(22,28,3,5,(7,13,8,2)) is None
    corner = src.split(r'\label{touch}')[1].split(r'\label{fig:edge}')[0]
    assert spectrum(17,19,3,5,(0,0,2,4)) is None
    gap = (0,0,2,8)
    assert verify(17,23,3,5,8,Plan(gap,grids(corner)),gap)
    assert [j for j in range(10) if (46-5*j)%3==0]==[2,5,8]
    from row_totals import interval
    net = interval(2,3,[(1,9),(1,15),(4,12),(1,6)])
    assert (net.first,net.last,net.step,net.total)==(1,13,6,13)
    assert [(t,x,y)for t,x,y in net._events if x or y]==[(0,1,0),(2,-1,0)]
    compare = src.split(r'\label{fig:counter}')[0]
    first,middle,last = compare.split(r'\begin{scope}')[-3:]
    for gap,block in [((0,3,3,2),first),((2,0,3,2),last)]:
        assert verify(12,8,2,3,9,Plan(gap,grids(block)),gap)
    assert grids(middle)==((0,0,4,3,2,3),(0,5,4,3,2,3))
    print('Endpoint grids, starts chart, arms, boundary, transport and counterexample verified',flush=True)


def samples():
    import sample_split
    covered = excluded = cases = 0
    for a,b in ((3,4),(3,5),(4,5),(5,7),(7,11)):
        assert gcd(a,b)==1
        p = a*b
        G = 1+max(b*pow(b,-1,a),a*pow(a,-1,b))
        for M in range(2,7):
            D,n = p*M+1,p*M*M+2*M
            bnd = sample_split._board(D,D,a,b,n)
            gap = (p,p,1,1)
            counts = spectrum(D,D,a,b,gap)
            for k in range(n+1):
                accepted = k%p==M%p and min(k,n-k)>=G*M
                possible = k%p==M%p and min(k,n-k)>=(p+1)*M
                assert accepted==bnd.accepts(n,k)
                assert possible==(k in counts)
                if possible:
                    assert verify(D,D,a,b,k,pack(D,D,a,b,k,gap),gap)
                covered += 1
                excluded += accepted and not possible
            cases += 1
    print('Sample comparison',cases,'squares,',covered,'counts,',excluded,'extra splits',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--samples',action='store_true',help='also compare project sample_split.py')
    args = parser.parse_args()
    figures()
    profile_intervals()
    check_profiles()
    if args.samples:
        samples()
