"""Direct checks for a rectangular hole with one or both coordinates free."""
from collections import Counter
from itertools import product
from math import gcd
from random import Random

from audit_one_hole_splits import bits, exact
from one_hole_splits import Plan, verify
from row_totals import interval
from sliding_hole import line, movable, pack


def row_result(args,D):
    W,H,a,b,w,h = args
    return interval(a,b,[(height,width)
                        for height,width in ((D,W),(h,W-w),(H-D-h,W)) if height])


def selected(span):
    return {span.first,span.last,
            span.first+span.step*((span.last-span.first)//(2*span.step))}


def witnesses(layout,ks,stats):
    args = layout.W,layout.H,layout.a,layout.b
    for k in ks:
        plan = layout.pack(k)
        assert verify(*args,k,plan,layout.hole,max_grids=14)
        assert not verify(*args,k,Plan(plan.hole,plan.grids+plan.grids[:1]),
                          layout.hole,max_grids=14) or not plan.grids
        stats['plans'] += 1
        stats['largest'] = max(stats['largest'],len(plan.grids))


def brute(limit=11):
    stats = Counter()
    shapes = ((1,1),(1,2),(1,3),(1,5),(2,2),(2,3),(2,4),(2,5),(3,3),(3,4),(3,5),(4,6))
    for a,b in shapes:
        for W in range(1,limit+1):
            for H in range(1,W+1):
                run = exact(W,H,a,b)
                for w,h in product(range(1,W+1),range(1,H+1)):
                    if (W*H-w*h)%(a*b):
                        continue
                    args = W,H,a,b,w,h
                    total = 0
                    for D in range(H-h+1):
                        direct = 0
                        for x in range(W-w+1):
                            direct |= run((x,D,w,h))
                            stats['origins'] += 1
                        layout = line(*args,D)
                        assert bits(row_result(args,D))==direct, (args,D,direct)
                        assert bits(layout.counts if layout else None)==direct, (args,D,layout,direct)
                        stats['lines'] += 1
                        if layout:
                            assert run(layout.hole)==direct, (args,D,layout)
                            stats['valid lines'] += 1
                            witnesses(layout,selected(layout.counts),stats)
                        total |= direct
                    allpos = movable(*args)
                    assert len(allpos)<=2
                    found = 0
                    for opt in allpos:
                        assert bits(opt.counts)==run(opt.hole)
                        found |= bits(opt.counts)
                        witnesses(opt,selected(opt.counts),stats)
                    assert found==total, (args,found,total)
                    stats['sizes'] += 1
                    stats['valid sizes'] += bool(total)
                    stats['double'] += len(allpos)==2
        print("Completed shape",a,b,stats["origins"],"origins",flush=True)
    print('Direct tilings',dict(stats),flush=True)


def random_positions():
    rng = Random(421494)
    stats = Counter()
    for _ in range(850):
        a,b = sorted(rng.sample(range(1,11),2))
        if gcd(a,b)>1:
            continue
        p = a*b
        w,h = (rng.choice((1,a,b,p))*rng.randrange(1,p+1) for _ in range(2))
        def pair(t):
            if w%t and h%t:
                return rng.choice((-1,1))
            return None
        residues = [[],[]]
        for m in (a,b):
            s = pair(m)
            if s:
                r1,r2 = s*w%m,s*h%m
            else:
                r1,r2 = rng.choice(((0,rng.randrange(m)),(rng.randrange(m),0)))
            residues[0].append(r1)
            residues[1].append(r2)
        def lift(t,z):
            u,v = t
            q = u+a*((v-u)*pow(a,-1,b)%b)
            return q+p*((z-q)//p+rng.randint(1,4))
        W,H = lift(residues[0],w),lift(residues[1],h)
        args = W,H,a,b,w,h
        opts = movable(*args)
        assert len(opts)<=2
        seen = False
        for D in range(H-h+1):
            result = row_result(args,D)
            candidate = line(*args,D)
            stats['lines'] += 1
            assert bool(candidate)==bool(result)
            if result is None:
                continue
            seen = True
            counts = candidate.counts
            assert (counts.first,counts.last,counts.step)==(result.first,result.last,result.step)
            assert any(counts.first in t.counts and counts.last in t.counts for t in opts)
            stats['valid lines'] += 1
            witnesses(candidate,selected(counts),stats)
        assert seen==bool(opts)
        stats['sizes'] += 1
        stats['valid sizes'] += seen
        stats['double'] += len(opts)==2
    print('Exhaustive lower margins on generated sizes',dict(stats),flush=True)


def large():
    stats = Counter()
    for exponent in (53,271,1000):
        u = 2**exponent+1
        a,b = u,u+1
        p,g = a*b,u+9
        for W,H,w,h in [
                (p*6+1,p*3+1,1,1),
                (p*u+b,p*u+a,b,a),
                (p*u+b,p*u+2*b,b,2*b),
                (p*(u+1),p*u+1,p,1),
                (p*6,p*5,p,p),
        ]:
            for factor in (1,g):
                args = tuple(z*factor for z in (W,H,a,b,w,h))
                opts = movable(*args)
                assert opts
                for opt in opts:
                    y = opt.hole[1]
                    row = row_result(args,y)
                    assert row is not None
                    assert (row.first,row.last,row.step)==(
                        opt.counts.first,opt.counts.last,opt.counts.step)
                    witnesses(opt,selected(opt.counts),stats)
                    for k in selected(opt.counts):
                        for D in (None,y):
                            plan = pack(*args,k,D)
                            assert verify(*args[:4],k,plan,plan.hole,max_grids=14)
                    stats['cases'] += 1
    print('Large through',max(t.bit_length() for t in args),'bits',dict(stats),flush=True)


def examples():
    for args,answers in [
            ((5,5,1,2,1,1),{(0,0,2,10),(1,1,3,9)}),
            ((46,46,3,5,1,1),{(15,15,48,93)}),
            ((12,8,2,3,3,2),{(0,0,3,15)}),
            ((16,8,3,5,4,2),{(6,3,4,4)}),
    ]:
        opts = movable(*args)
        assert {(*v.hole[:2],v.counts.first,v.counts.last) for v in opts}==answers
    assert not exact(12,8,2,3)((2,3,3,2))
    assert 9 in line(12,8,2,3,3,2,3).counts
    assert 9 in interval(3,2,[(2,8),(3,6),(7,8)])
    print('Examples passed',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions')
    examples()
    large()
    brute()
    random_positions()
