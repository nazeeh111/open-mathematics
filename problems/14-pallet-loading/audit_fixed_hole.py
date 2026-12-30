"""Cross-check fixed_hole with direct placements and the movable-hole relaxation."""
from collections import Counter
from itertools import product
from math import gcd
from random import Random

import fixed_hole as solver
from audit_one_hole_splits import exact,bits
from one_hole_splits import Plan,verify
from sliding_hole import line


def compare(args,hole,stats,oracle=None,all_counts=False):
    W,H,a,b = args
    L,D,w,h = hole
    total = (W*H-w*h)//(a*b)
    stats['cases'] += 1
    out = solver.spectrum(*args,hole)
    if oracle is not None:
        assert oracle(hole)==bits(out), (args,hole,out,bin(oracle(hole)))
    if not out:
        assert solver.pack(*args,0,hole) is None
        return
    stats['feasible'] += 1
    lo,hi,step = out.first,out.last,out.step
    assert 0<=lo<=hi<=total and (hi-lo)%step==0
    if total:
        assert step == a*b//gcd(a,b)**2
    if oracle is None:
        assert out==solver.spectrum(W,H,b,a,(W-w-L,H-h-D,w,h))
        other = solver.spectrum(H,W,b,a,(D,L,h,w))
        assert other and (lo,hi,step)==(total-other.last,total-other.first,other.step)
        relaxed = line(*args,w,h,D)
        assert relaxed and lo in relaxed.counts and hi in relaxed.counts
        assert solver.spectrum(*args,relaxed.hole)==relaxed.counts
        stats['fixed-height subset'] += 1
        stats['strict subset'] += out!=relaxed.counts
        assert solver.pack(*args,hi+1,hole) is None
        if lo:
            assert solver.pack(*args,lo-1,hole) is None
        if step>1:
            assert solver.pack(*args,lo+1,hole) is None
    n = (hi-lo)//step
    picks = range(n+1) if all_counts else {0,n,n//2}
    for j in picks:
        k = lo+j*step
        plan = solver.pack(*args,k,hole)
        assert verify(*args,k,plan,hole,max_grids=20),(args,hole,k,plan)
        assert solver.verify(*args,k,plan,hole)
        if plan.grids:
            assert not verify(*args,k,Plan(hole,plan.grids[:-1]),hole,max_grids=20)
        stats['plans'] += 1
        stats['largest plan'] = max(stats['largest plan'],len(plan.grids))


def direct():
    stats = Counter()
    for a,b,limit in ((1,1,6),(1,2,8),(1,3,9),(1,4,9),(1,5,9),(2,2,9),
                      (2,3,12),(2,4,10),(2,5,12),(3,4,12),(3,5,12),(4,6,10)):
        for W in range(1,limit+1):
            for H in range(1,W+1):
                args = W,H,a,b
                oracle = exact(*args)
                for w,h in product(range(1,W+1),range(1,H+1)):
                    if (W*H-w*h)%(a*b):
                        continue
                    for L,D in product(range(W-w+1),range(H-h+1)):
                        compare(args,(L,D,w,h),stats,oracle)
        print('Through',a,b,limit,dict(stats),flush=True)


def generated():
    rng = Random(400852)
    for mode in ('period','crossed','exceptional','active','signed'):
        stats = Counter()
        for a,b in ((2,3),(3,2),(3,5),(5,3),(5,7),(4,5),(9,7),
                    (2**500+3,2**500+4)):
            p = a*b
            for _ in range(12 if a.bit_length()>100 else 80):
                def split(mod,res):
                    first = rng.randrange(mod)
                    return first,(res-first)%mod
                def extras(mod):
                    return [rng.randrange(4)*mod for _ in range(4)]

                if mode in ('active','signed'):
                    e = 0 if mode=='active' else rng.randrange(2)
                    f = rng.randrange(2)
                    def choose():
                        z = rng.randrange(1,3*p)
                        while not z%a or not z%b:
                            z = rng.randrange(1,3*p)
                        return z
                    w,h = (a*choose(),choose()) if mode=='active' else (choose(),choose())
                    def margin(z):
                        base = (-e*z+a*((e-f)*z*pow(a,-1,b)%b))%p
                        return base+rng.randrange(4)*p
                    L,R,D,U = margin(w),margin(w),margin(h),margin(h)
                    if mode=='active':
                        L += b*rng.randrange(a)
                        R += b*((-L-R)*pow(b,-1,a)%a)
                        D += b*rng.randrange(a)
                        U += b*rng.randrange(a)
                else:
                    j = rng.randrange(a)
                    s = rng.randrange(b)
                    r = 0 if j else rng.randrange(a)
                    i = 0 if s else rng.randrange(b)
                    l,rgt = split(a,r)
                    dn,up = split(b,i)
                    if mode=='period':
                        w,h = rng.randrange(1,4)*p,rng.randrange(1,4*p)
                        left,right = split(b,s)
                        down,top = split(a,j-h*pow(b,-1,a))
                        dn,up = split(b,i-h*pow(a,-1,b))
                    elif mode=='crossed':
                        c = rng.randrange(1,b)+b*rng.randrange(3)
                        d = rng.randrange(1,a)+a*rng.randrange(3)
                        w,h = c*a,d*b
                        left,right = split(b,s-c)
                        down,top = split(a,j-d)
                    else:
                        s,j = rng.randrange(1,b),rng.randrange(1,a)
                        c,d = rng.randrange(1,s+1),rng.randrange(1,j+1)
                        left = rng.randrange(s-c+1)
                        down = rng.randrange(j-d+1)
                        right,top = s-c-left,j-d-down
                        l,dn = rng.randrange(1,a),rng.randrange(1,b)
                        rgt,up = a-l,b-dn
                        w,h = a*(c+b*rng.randrange(3)),b*(d+a*rng.randrange(3))
                    z = extras(p)
                    L,R,D,U = (a*left+b*l+z[0],a*right+b*rgt+z[1],
                               b*down+a*dn+z[2],b*top+a*up+z[3])

                scale = rng.choice((1,1,1,2,11,2**120+9))
                args = tuple(scale*v for v in (L+w+R,D+h+U,min(a,b),max(a,b)))
                hole = tuple(scale*v for v in (L,D,w,h))
                compare(args,hole,stats,all_counts=rng.randrange(12)==0)
                stats['bits'] = max(stats['bits'],max(t.bit_length() for t in args))
        print(mode,dict(stats),flush=True)


def examples():
    for args,span in [
            ((12,8,2,3,(2,3,3,2)),None),
            ((14,15,2,3,(3,2,2,3)),(18,18,6)),
            ((26,27,2,3,(9,8,8,9)),(30,72,6)),
            ((46,46,3,5,(15,15,1,1)),(48,93,15)),
            ((87,71,3,4,(31,31,21,9)),(39,423,12))]:
        p = solver.spectrum(*args)
        assert (p and (p.first,p.last,p.step))==span
    assert len(solver.pack(87,71,3,4,99,(31,31,21,9)).grids)==16
    args = 48,35,2,3
    hole = 17,17,12,1
    plan = solver.pack(*args,26,hole)
    assert len(plan.grids)==13 and solver.verify(*args,26,plan,hole)
    assert not solver.verify(*args,26,plan,hole,max_grids=10)
    assert not solver.verify(*args,26,plan,None)
    print('Examples verified',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    examples()
    generated()
    direct()
