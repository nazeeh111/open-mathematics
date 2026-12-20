"""Optional independent sweep of complete indexed layouts.

Run from the problem directory with python3 audit_turns.py.
The checker below receives only original dimensions, a requested count
and the list of materialized boxes. It uses neither the phase order
nor the earlier pairwise grid verifier.
"""
from bisect import bisect_left, insort
from collections import Counter
from math import gcd
from random import Random

from arc_schedule import Schedule
from turns import bridge, circle, last_grids


def check(A,B,u,v,n,boxes):
    scale = gcd(u,v)
    area = 0
    events = []
    for g in boxes:
        assert all(type(z) is int for z in (g.x,g.y,g.w,g.h,g.rows,g.columns))
        assert min(g.rows,g.columns)>0
        assert (g.w*scale,g.h*scale) in ((u,v),(v,u))
        x,y = g.x*scale,g.y*scale
        end,top = x+scale*g.columns*g.w,y+scale*g.rows*g.h
        assert 0<=x<end<=A and 0<=y<top<=B
        events.extend(((x,1,y,top),(end,0,y,top)))
        area += (end-x)*(top-y)
    assert area==n*u*v
    active = []
    for _,start,y,top in sorted(events):
        at = bisect_left(active,(y,top))
        if not start:
            assert active.pop(at)==(y,top)
            continue
        assert not at or active[at-1][1]<=y
        assert at==len(active) or top<=active[at][0]
        insort(active,(y,top))
    assert not active


def cases():
    # Start with height classes requiring the extra two-group construction.
    for a,ell,beta in ((7,2,2),(10,3,2),(11,2,4),(13,3,3)):
        b = 4*a**3+ell
        m = beta+2
        h = (m+beta)*b-m*ell%a
        for i,D in enumerate((1,ell,ell+1,2*ell,2*ell+1,a-1,a,a+ell,b-3)):
            yield (800*a**4+a+i)*b-D,h,a,b
    # Use both mixed multiplicities, remainders above a and arbitrary h.
    for a,ell,beta,m,s,F in ((5,2,2,5,-1,5),(7,3,2,6,-1,4),(8,7,2,7,-1,9),
                             (11,7,2,5,-1,2),(11,8,3,7,-1,1),(6,1,2,4,1,2),
                             (8,5,4,7,1,5),(13,8,7,11,1,3)):
        b = 4*a**3+ell
        assert (m*b+s*F)%a==0
        for i,D in enumerate((1,a//2,a-1,a+1,2*a+1,b-F-1)):
            W,H = (800*a**4+a+i)*b+s*D,(m+beta)*b+s*F
            if circle(W,H,a,b) is not None:
                yield W,H,a,b
    # Both orders of k and z, and repeated middle returns.
    for a,ell,beta,m,F in ((5,2,1,3,4),(5,3,2,4,3),(7,2,2,5,4),(7,4,2,6,4),
                           (7,5,2,6,5),(8,5,1,5,7),(9,2,2,6,6),(10,7,3,9,7),
                           (13,4,2,10,12)):
        b = 4*a**3+ell
        assert (m*b+F)%a==0
        for i,D in enumerate((a+1,2*a-1,2*a+3)):
            W,H = (800*a**4+a+1+i)*b+D,(m+beta)*b+F
            assert circle(W,H,a,b).kind=="bridge"
            yield W,H,a,b
    # Vary period, sign, two end remainders, and height representation.
    r = Random(5511)
    produced = 0
    while produced<220:
        a = r.randrange(4,8)
        b = a*(4*a*a+r.randrange(20))+r.randrange(1,a)
        if gcd(a,b)!=1:
            continue
        beta = r.randrange(1,a+3)
        m = r.randrange(0,a+1)
        s = r.choice((-1,1))
        F = (-s*m*b)%a
        if r.randrange(3)==0:
            F += a*r.randrange(1,(b-F)//a+1)
        H = (beta+m)*b+s*F
        if H<beta*b or H>=beta*b+a*b:
            continue
        D = r.choice((0,1,2,a+1,b-F,b-F-1,r.randrange(b)))
        W = (800*a**4+r.randrange(1,a+1))*b+s*D
        c = circle(W,H,a,b)
        if c is None:
            continue
        produced += 1
        yield W,H,a,b


def audit():
    kinds = Counter()
    peak = grids = 0
    for i,(W,H,a,b) in enumerate(cases()):
        args = (W,H,a,b) if i%2 else (11*H+10,11*W+4,11*b,11*a)
        s = Schedule(*args)
        boxes = [g for f in range(s.moves+1) for h in range(s.parts(f))
                 for r in range(s.runs(f,h)) if (g:=s.grid_at(f,h,r)) is not None]
        check(*args,s.count,boxes)
        kinds[s.plan.kind] += 1
        peak = max(peak,len(boxes))
        grids += len(boxes)
    print(sum(kinds.values()),"complete schedules checked,",grids,"boxes, maximum",peak)
    print(sorted(kinds.items()))
    args = 6714179604,20499,8,2049
    for c in (circle(*args),bridge(*args,2,3,2)):
        plan = Schedule(*args,plan=c)
        boxes = [g for i in range(plan.moves+1) for j in range(plan.parts(i))
                 for k in range(plan.runs(i,j)) if (g:=plan.grid_at(i,j,k)) is not None]
        check(*args,c.lower,boxes)
        print("bridge indices",c.index,c.span,c.copies,"count",c.lower,"boxes",len(boxes))
    args = 251003017,3515,5,502
    n = circle(*args).upper
    gs = last_grids(*args)
    check(*args,n,gs)
    print("restored upper count",n,"boxes",len(gs))


if __name__=="__main__":
    audit()
