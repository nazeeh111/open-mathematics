"""Independent physical expansion for selected prefix sweeps and signed cuts.

This audit expands bounded test cases only. The production reader uses
arithmetic prefix counts, including on the large examples at the end.
"""
from dataclasses import replace
from bisect import bisect_left, insort
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
from random import Random

from prefix_sweeps import (Cut, Parameters, Sweep, assess, charge, grouped,
                           limit_boxes, separation_test)
from below_area import dimensions
from short_strips import permitted_rows

stats=Counter()


def expand(plan):
    """Render to physical grids by literal single steps. No prefix queries."""
    out=[]
    c=plan.data
    a,b=c.a,c.b

    def put(x,y,w,h,u,v):
        assert min(w,h)>=0 and w%u==h%v==0
        if w*h:
            out.append((x,y,w,h,u,v))

    if isinstance(plan,Cut):
        # Start with the prescribed small centre and give excess width
        # to it. Undo one upper-right step for each child in reverse.
        groups=[kid for count,kid,_,_ in plan.runs for _ in range(count)]
        X,Y=c.W,c.H
        stack=[]
        x,y=0,0
        for pos in reversed(range(len(groups))):
            child=groups[pos].data
            cw=plan.F+a*b*(child.p+1)
            ch=plan.G+(a*b*plan.last if pos==len(groups)-1 else 0)
            x,y=X-cw,Y-ch
            stack.append((x,y,X,Y))
            X,Y=x+child.W,y-child.H
        assert Y==plan.G
        x=y=0
        put(x,y,X,Y,b,a)
        for kid,(l,d,r,t) in zip(groups,reversed(stack),strict=True):
            assert X-l==kid.data.W and d-Y==kid.data.H
            put(x,Y,l-x,c.H-Y,a,b)
            put(X,0,r-X,d,a,b)
            put(l,d,r-l,t-d,b,a)
            out.extend((l+u,Y+v,w,h,i,j) for u,v,w,h,i,j in expand(kid))
            x,y,X,Y=l,d,r,t
        assert (X,Y)==(c.W,c.H)
        stats["child cuts"]+=len(groups)
        return out

    assert isinstance(plan,Sweep)
    d=plan.core
    U,L=d.U,d.L
    x=0
    y=0 if d.d>0 else d.Y
    steps=[]

    def slab(k):
        nonlocal x,y
        low,high=(y-k*a-U,y) if k else (y,y+U)
        width=b-L if k else L
        assert 0<=low<high<=d.Y

        def draw(j,h,I,K,turned):
            if not h:
                return
            i=I if d.theta==1 else 1-I
            z=K if d.theta==1 else 1-K
            xx=a*x+i-(1-d.eta)//2
            yy=b*j-z+(1-d.theta)//2
            if turned:
                put(xx,yy,a*width+1-2*i,b*h-1+2*z,b,a)
            else:
                put(xx,yy,a*width,b*h,a,b)
        draw(0,low,1,0,False)
        for z in range(k+1):
            draw(low+z*a,U,int(k>0),0,True)
            if z<k:
                draw(low+z*a+U,a-U,1,1,True)
        draw(high,d.Y-high,0,1,False)
        x+=width
        y=low if k else high
        steps.append(k)

    if d.d<0:
        slab(d.q)
    left=d.m+1 if d.d<0 else d.m-d.q
    while left:
        k=min(left,max(1,d.q-1))
        while y<k*a+U:
            slab(0)
        slab(k)
        left-=k
    if d.d>0:
        while y<d.Y:
            slab(0)
    assert y==(d.Y if d.d>0 else 0) and a*x+d.eta==d.W
    assert sum(i==j==0 for i,j in zip(steps,steps[1:]))==d.t
    assert all(not (i and j) for i,j in zip(steps,steps[1:]))
    stats["slabs"]+=len(steps)
    F=b*(d.eta*pow(b,-1,a)%a)
    put(0,d.H,F,c.H-d.H,b,a)
    put(F,d.H,d.W-F,c.H-d.H,a,b)
    put(d.W,0,c.W-d.W,a*L,b,a)
    put(d.W,a*L,c.W-d.W,c.H-a*L,a,b)
    return out


def physical(plan, exhaustive=False):
    c=plan.data
    events=[]
    count=0
    for x,y,w,h,u,v in expand(plan):
        assert 0<=x<x+w<=c.W and 0<=y<y+h<=c.H
        assert sorted((u,v))==sorted((c.a,c.b)) and w%u==h%v==0
        events.extend(((x,1,y,y+h),(x+w,0,y,y+h)))
        num=(w//u)*(h//v)
        steps=range(num) if exhaustive else sorted({0,num//2,num-1})
        for k in steps:
            row,col=divmod(k,w//u)
            assert plan.tile(count+k)==(x+col*u,y+row*v,u,v)
            stats["compared indices"]+=1
        count+=num
        stats["physical grids"]+=1
    active=[]
    for _,start,y,t in sorted(events):
        if not start:
            active.remove((y,t))
            continue
        j=bisect_left(active,(y,t))
        assert j==0 or active[j-1][1]<=y
        assert j==len(active) or active[j][0]>=t
        insort(active,(y,t))
    assert not active and count==plan.count
    assert c.W*c.H-count*c.a*c.b==c.t
    stats["physical layouts"]+=1


def row_checks():
    for a,b in product(range(3,24),repeat=2):
        if gcd(a,b)>1:
            continue
        for t,eta,theta in product(range(1,min(a,b)-1),(-1,1),(-1,1)):
            c=Parameters(a,b,t,eta,theta,0,1)
            wanted=set(range(t)) if eta>0 else set(range(a-t,a))
            have={(b*v-1+(1-theta)//2)%a for v in range(c.U,c.Y-c.U+1)}
            assert c.permitted()==(wanted<=have)
            if c.theta!=c.s:
                assert c.permitted()==permitted_rows(a,a-c.U,eta*c.s,t)
            stats["row tests"]+=1
            stats["row exclusions"]+=int(not c.permitted())


def tests():
    for a,b in ((3,4),(4,3),(5,7),(9,11),(11,9),(13,18),(19,23),(24,17),(27,29)):
        for t,eta,theta,q in product(range(1,min(a,b)-1),(-1,1),(-1,1),(0,1,2,3,5)):
            c=Parameters(a,b,t,eta,theta,0,q)
            if not c.permitted():
                continue
            c=replace(c,p=c.need()+t%2)
            assert (c.W,c.H,a,b)==dimensions(a,b,t,c.p,c.q,eta,-theta)
            low,top=limit_boxes(c)
            assert low<=top and separation_test(c) is None
            physical(Sweep(c),a*b<=35)
    for a,b,t in ((5,7,3),(7,5,3),(13,18,11),(18,13,11),(25,41,22),
                  (41,25,22),(41,43,36),(43,41,36)):
        for eta,theta,q in product((-1,1),(-1,1),(10,11,12,14,15,18,20,23)):
            J=q//5
            if J>t:
                continue
            part=Parameters(a,b,t,eta,theta,q,q)
            p=max(q,(11*(part.small_turns+1)+q-1)//q)
            z=replace(part,p=p)
            assert assess(z.W,z.H,a,b,z.count).answer is True
            physical(grouped(z,J,q//J-2),a*b<=35)


def examples():
    c=Parameters(143,175,25,1,-1,12,11)
    assert c.p*c.q==11*(c.small_turns+1)
    assert (c.W,c.H,c.count)==(331475,294176,3896583)
    o=assess(c.W,c.H,143,175,c.count)
    assert o.answer is True and o.swapped and isinstance(o.layout,Cut)
    physical(o.layout)
    print("Final tile",o.tile(c.count-1))
    for flag1,flag2 in product((False,True),repeat=2):
        A,B=(c.H,c.W) if flag1 else (c.W,c.H)
        u,v=(175,143) if flag2 else (143,175)
        p=assess(7*A+3,7*B+6,7*u,7*v,c.count)
        assert p.answer is True and p.optimum==c.count
        for k in [0,1,c.count//2,c.count-1]:
            x,y,w,h=p.tile(k)
            assert 0<=x<=7*(A-w//7) and 0<=y<=7*(B-h//7)
            assert not any(z%7 for z in (x,y,w,h)) and {w,h}=={7*u,7*v}
            stats["scale and order queries"]+=1
    for d in [3*i for i in range(1,41)]+[3*(2**n) for n in (50,200,800)]:
        m=4*d*d//3+d
        k=m+1
        a,b,t=3*k+1,3*k+4,3*k-2
        z=Parameters(a,b,t,-1,-1,d,d)
        x,y=d*b+2,d*a+1
        assert (z.small_turns,z.W,z.H)==(m,a*(x+k+1)-1,b*(y+k)+1)
        low,area,octa=charge(z)
        assert low==4*d*d//3 and octa<low<=area
        assert (1+(x-b)//(b-k-1))*(y//a)>=low
        assert (1+(y-a)//(a-k))*(x//b)>=low
        for n in (z.count-1,z.count):
            plan=assess(z.W,z.H,a,b,n)
            assert plan.answer==(n<z.count) and plan.optimum==z.count-1
            plan.tile(z.count-2)
        stats["octagon optima"]+=1
    print("Octagon",assess(8574,8529,49,52,28700).optimum)

    for d in [6*j for j in range(1,50)]+[6<<96,6<<256,6<<1024]:
        for width,coefficient in ((3,7),(6,6),(d,6)):
            k=coefficient*d*d//6+d+1
            a,b=width*k+1,width*(k+1)+1
            c=Parameters(a,b,width*(k-1)+1,-1,-1,d,d)
            low,top=limit_boxes(c)
            assert low==coefficient*d*d//6 and low<=top
            proof=separation_test(c)
            if width==3:
                assert proof=="overlaps of enlarged rectangles"
                stats["overlap optima"]+=1
            else:
                assert proof=="diamond bound"
                stats["diamond optima"]+=1
            plan=assess(c.W,c.H,a,b,c.count)
            assert plan.answer is False and plan.optimum==c.count-1
            plan.tile(c.count-2)
    assert assess(141783,141639,148,151,898604).optimum==898603
    assert assess(423723,423471,259,265,2614328).optimum==2614327


def large():
    rng=Random(551)
    for bits in (64,192,512):
        a=(1<<bits)+1
        b=a+2
        for eta,theta,q in product((-1,1),(-1,1),(2,3,1<<(bits//2),1<<(bits-1))):
            c=Parameters(a,b,a-2,eta,theta,0,q)
            c=replace(c,p=c.need())
            cases=[Sweep(c)]
            if q>=10:
                J=q//5
                p=max(q,(11*(c.small_turns+1)+q-1)//q)
                cases.append(grouped(replace(c,p=p),J,q//J-2))
            for pack in cases:
                d=pack.data
                for i in [0,1,pack.count//2,pack.count-2,pack.count-1]+[
                        rng.randrange(pack.count) for _ in range(8)]:
                    x,y,w,h=pack.tile(i)
                    assert 0<=x<=d.W-w and 0<=y<=d.H-h and {w,h}=={a,b}
                    stats["huge indices"]+=1


def boundary():
    # Force each of the two residue supports at the only possible tie.
    for a,b in product(range(3,21),repeat=2):
        if a>=b or gcd(a,b)>1:
            continue
        for eta,theta,p,q in product((-1,1),(-1,1),range(3),range(3)):
            c=Parameters(a,b,a-1,eta,theta,p,q)
            expect=eta!=theta or min(p,q)>0 or (b-theta)%a==0
            for swapped in (False,True):
                W,H=(c.H,c.W) if swapped else (c.W,c.H)
                r=assess(2*W+1,2*H,2*b,2*a,c.count)
                assert r.answer is expect
                if r.lower:
                    for j in (0,r.lower//2,r.lower-1):
                        x,y,w,h=r.tile(j)
                        assert min(x,y)>=0 and x+w<=2*W+1 and y+h<=2*H
                        assert {w,h}=={2*a,2*b}
                if a*b<=33 and r.answer:
                    cells=set()
                    for j in range(c.count):
                        x,y,w,h=r.tile(j)
                        assert not (x%2 or y%2)
                        assert 0<=x<=2*W-w and 0<=y<=2*H-h
                        cells.update((i,k) for i in range(x//2,(x+w)//2)
                                     for k in range(y//2,(y+h)//2))
                    assert len(cells)==W*H-c.t
                    stats["tie tiles"]+=c.count
                stats["tie tests"]+=1
                stats["tie excluded"]+=int(not expect)


def constants():
    def bound(q):
        if q<10:
            return Fraction(q*(q-1),q-2)
        J=q//5
        g=q//J-2
        return Fraction(g*q*(q+2),(g-1)*J*(q-J+1))
    assert max(map(bound,range(3,10)))==Fraction(72,7)
    assert max(map(bound,range(10,25)))==Fraction(65,6)
    assert max(map(bound,range(3,10000)))<11


if __name__=="__main__":
    constants()
    row_checks()
    tests()
    examples()
    boundary()
    large()
    print(dict(stats))
