"""Independent integer, residue and geometric checks for residue_windows.py."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
from random import Random

import central_hits
from gap_return import gap_plan
from gap_schedule import GapSchedule
import residue_windows as rw
from test_residue_windows import board, growing, long_case

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def bare(c,E,k,q,L,tau,P,ell):
    """Literal test. Enumerate u, then inspect the vertices in v."""
    if P <= E-2*tau or c <= k*(q + (E-2*tau)//L):
        return False
    for u in range(q+1):
        hi = Fraction(E-L*u,tau)
        for v in (2,k+1,hi):
            if 2 <= v <= hi:
                left = (Fraction(c,k)-u*v)*(P-E+L*u+tau*v)
                right = ell*(q-u)*P*min(k,v-1)
                if left <= right:
                    return False
    return True


def inequalities(t):
    rng = Random(90431)
    for _ in range(3800):
        k,q,tau = rng.randint(1,13),rng.randint(1,31),rng.randint(1,12)
        w = rng.randint(2,13)
        E = k*w*tau + rng.randrange(tau)
        L = k*tau+rng.randint(1,30)
        P = rng.randint(E-2*tau,E+10*tau)
        c = rng.randint(1,4*k*k*q*(w+1))
        ell = rng.randint(0,w+1)
        args = c,E,k,q,L,tau,P,ell
        sites = list(rw._sites(E,k,q,L,tau,ell))
        assert len(sites)<=6
        assert all(0<=u<=q and 2*r<=v and L*u*r+tau*v<=E*r for u,v,r in sites)
        result = bare(*args)
        assert rw.capacity(*args)==result
        t["direct comparisons"]+=1
        t["accepted"]+=result
        t["six evaluations"]+=len(sites)==6


def offsets(t):
    """Recover offsets by walking the levels, not by the floor formula."""
    for a in range(5,55):
        for k in range(1,min(11,a)):
            for b in range(a+1,2*a):
                if gcd(a,b)>1:
                    continue
                L = k*b%a
                K = k*b//a
                if not L or gcd(k,K)>1:
                    continue
                for lam in range(1,min(6,a//k)):
                    P = a//k-lam
                    visited = set()
                    for i in range(1,k+3):
                        lo = (i*L+k-1)//k
                        actual = {(a+lam-i*b+j)%a for j in range(lo,lo+P)}
                        cut = (lam-(i*K%k)*a//k)%a
                        assert actual == set(range(cut,cut+P))
                        visited |= actual
                        assert len(visited)==P*min(i,k)
                        t["individual windows"]+=1
                    # D = ell*a + lam. The partial last period ends
                    # before every window, including one starting at lam.
                    for ell in (0,1,2,4):
                        assert sum(r%a in visited for r in range(ell*a+lam))==ell*k*P
                        t["lifted windows"]+=1
                    t["window systems"]+=1


def direct(W,H,a,b,tiles):
    """Expand only for the small-board comparisons."""
    points = []
    for x,y,u,v,r,s in tiles:
        assert (u,v) in ((a,b),(b,a))
        for i,j in product(range(r),range(s)):
            X,Y = x+i*u,y+j*v
            assert 0<=X<=W-u and 0<=Y<=H-v
            points.append((X,Y,u,v))
    points.sort()
    active = []
    for x,y,u,v in points:
        active = [(end,lo,hi) for end,lo,hi in active if x<end]
        assert all(y+v<=lo or hi<=y for _,lo,hi in active)
        active.append((x+u,y,y+v))
    return len(points)

def replay(t):
    for h,d,j in product(range(7),range(1,7),(0,1,11)):
        W,H,a,b,n = board(h,d,j)
        P = 40*h+7
        tau = 5*h+1
        L = 16*h+3
        D,F,E = 239*h+45,11*h+2,35*h+6
        assert W*H==(n+1)*a*b+D*F+b*E
        assert gcd(a,b)==1 and D*F+b*E<a*b
        assert min((i*b-D)%a for i in range(1,18))==F
        assert not j or (W>=22*b and (W-22*b)%a==0)
        assert 9*(P-E+2*tau)<=4*P
        assert 9*(P-E+2*tau)>2*P
        assert 9*(P-E+3*tau)>4*P
        assert (E-L)<4*tau
        assert central_hits.bounds(W,H,a,b) is None
        p = rw.bounds(W,H,a,b)
        assert p.corner==(5,2*d+1,j) and p.excess==E and p.upper==n
        g = rw.grids(W,H,a,b)
        assert rw.verify_grids(W,H,a,b,n,g)
        t["explicit plans"]+=1
        if n<=8000:
            assert direct(W,H,a,b,g)==n
            t["expanded packings"]+=1
            t["individual tiles"]+=n

    for k in (*range(4,29),2**12,2**48+1,2**127+3):
        W,H,a,b,n = long_case(k)
        assert gcd(a,b)==1 and W*H//(a*b)==n+1
        plan = rw.bounds(W,H,a,b)
        assert plan.k==k and plan.excess==k*k and plan.upper==n and plan.long
        assert central_hits.bounds(W,H,a,b) is None
        p = gap_plan(W,H,a,b)
        assert p.lower==n and p.upper==n+1
        schedule = GapSchedule(W,H,a,b,plan=p)
        assert schedule.count==n
        for i in {0,schedule.moves//2,schedule.moves}:
            # Some frames contain exponentially many bands. Query the
            # first, middle and last part, even on the largest examples.
            count = schedule.parts(i)
            if not count:
                continue
            for j in {0, count//2, count-1}:
                r = schedule.runs(i,j)
                if not r:
                    continue
                for z in {0,r//2,r-1}:
                    grid = schedule.grid_at(i,j,z)
                    if grid:
                        assert (grid.w,grid.h) in ((a,b),(b,a))
                        assert 0<=grid.x<=W-grid.w*grid.columns
                        assert 0<=grid.y<=H-grid.h*grid.rows
                        t["queried nonempty grids"]+=1
        t["long examples"]+=1
        t["longest target bits"]=max(t["longest target bits"],n.bit_length())


def extended(t):
    for k,w,q,h,d,j in product(range(2,8),range(3,7),range(1,7),
                               (0,1,6),(1,3),(0,2)):
        if gcd(k,q)>1:
            continue
        ell = min(d, (w-1)//2, h)
        A,B,a,b,n=growing(k,w,q,h,d,j,ell)
        plan=rw.bounds(A,B,a,b)
        assert plan and plan.corner and plan.upper==n
        assert (plan.k,plan.w,plan.q,plan.beta)==(k,w,q,q*k)
        assert plan.ell==ell
        assert plan.tau==plan.s==q*(k*(w-1)+1)*h+1
        assert gcd(a,b)==1 and plan.L>k*plan.tau
        assert plan.corner==(k*(w-1)+1,(k*b-plan.L)//a,j)
        physical=(11*B+3,11*A+7,11*b,11*a)
        pieces=rw.grids(*physical)
        assert len(pieces)==4
        assert rw.verify_grids(*physical,n,pieces)
        assert not rw.verify_grids(*physical,n+1,pieces)
        assert rw.decide(*physical,n+1) is False
        # Recompute the old obstruction on the one-layer board.
        C=(plan.z-plan.beta+k-1)//k
        if w==3 and q==1 and h==0 and k>=4:
            assert C==2*k+1 and C+1 < plan.excess-1
        t["extended plans"]+=1
    for k in (4,5,17,2**64,2**127+1):
        *data,n=growing(k,3,1,0,1,0)
        a=data[2]
        *data,n=growing(k,3,1,0,4*a*a,800*a**3)
        p=rw.bounds(*data)
        assert p.long and p.corner and p.upper==n
        assert central_hits.bounds(*data) is None
        ref=gap_plan(*data)
        assert ref.lower==n and ref.upper==n+1
        assert ref.error > ref.steps.cutoff(ref.board)+1
        t["extended long cases"]+=1


def main():
    t=Counter()
    inequalities(t)
    print("Arithmetic",dict(t))
    offsets(t)
    print("Residues",dict(t))
    replay(t)
    extended(t)
    print("Complete",dict(t))


if __name__=="__main__":
    main()
