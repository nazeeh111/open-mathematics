"""Independent geometry and arithmetic checks for threshold.py. Run with python3 -B."""
from bisect import bisect_left,insort
from collections import Counter
from math import gcd
from random import Random

from threshold import (Blueprint, compile_layout, Grid, Array, basis, List, Units,
                       Rows, Dyadic, ordered_overlap, match, area)


def check(test,message):
    if not test:
        raise ArithmeticError(message)


def crt(a,b,x,y,m=2000000):
    return (x+a*((y-x)*pow(a,-1,b)%b))%(a*b) + m*a*b


def clear(W,H,boxes):
    """Sort horizontal endpoints. At each start check the vertical neighbors."""
    events = []
    for i,(x,y,w,h) in enumerate(boxes):
        check(0<=x<x+w<=W and 0<=y<y+h<=H,"containment")
        events.extend([(x,1,y,y+h,i),(x+w,0,y,y+h,i)])
    events.sort()
    active = []
    for _,begin,y,t,i in events:
        interval = (y,t,i)
        k = bisect_left(active,interval)
        if begin:
            check(k==0 or active[k-1][1]<=y,"lower neighbor")
            check(k==len(active) or t<=active[k][0],"upper neighbor")
            insort(active,interval)
        else:
            check(active[k]==interval,"missing end")
            active.pop(k)
    check(not active,"unclosed boxes")


def target(W,H,a,b):
    N,t = divmod(W*H,a*b)
    D = []
    for m in (a,b):
        x,y = W%m,H%m
        D.append(min(x*y,((m-x)%m)*((m-y)%m)))
    U = (W*H-max(D))//(a*b)
    return min(U,N-1),N,U


def grids(g,a,b):
    """Locate grid corners by full row and column sums, independently of grid_at."""
    if isinstance(g,Grid):
        check(g.x==g.y==0 and sorted([g.w,g.h])==[a,b],"grid")
        yield (0,0,g.w*g.columns,g.h*g.rows,g.w,g.h)
        return
    check(isinstance(g,Array),"box type")
    if g.N%a or g.M%a or g.C%b or g.D%b:
        a,b = b,a
    check(g.N%a==g.M%a==g.C%b==g.D%b==0,"array divisibilities")
    n = g.R+g.T
    check(n<=300,"finite expanded check limit")
    word = [1]*g.T+[0]*g.R
    ranks = [[],[]]
    ypos = [0]*n
    for j in range(n):
        x = 0
        row = [[],[]]
        for i in range(n):
            z = (i+j)%n
            val = word[z]
            w,h,r,s = (g.N,g.C,a,b) if val else (g.D,g.M,b,a)
            row[val].append((z,(x,ypos[i],w,h,r,s)))
            x += w
            ypos[i] += h
        check(x==g.width,"row")
        for k in (0,1):
            ranks[k].extend(q for z,q in sorted(row[k]))
    check(ypos==[g.height]*n,"column")
    yield from ranks[1]
    yield from ranks[0]


def replay(plan,statistics,all_tiles=False):
    W,H,a,b = plan.W,plan.H,plan.a,plan.b
    n,N,U = target(W,H,a,b)
    if plan.floor:
        check(U==N and 4*(W*H%(a*b))>=2*a*b+a*a,"floor promise")
        n = N
    check(plan.K==W*H-n*a*b and plan.k==W*H-U*a*b,"target")
    result = compile_layout(plan)
    check(result.counts[-1]==n,"physical count")
    check(W>=result.requirements[0] and H>=result.requirements[1],"requirements")
    flat = []
    rank = 0
    occupied = bytearray(W*H) if all_tiles else None
    for x,y,g in result.boxes:
        if isinstance(g,Grid):
            w,h = g.w*g.columns,g.h*g.rows
        else:
            w,h = g.width,g.height
            statistics['physical arrays'] += 1
        pieces = list(grids(g,a,b))
        if len(pieces)>1:
            clear(w,h,[q[:4] for q in pieces])
        for l,d,u,v,r,s in pieces:
            check(r*s==a*b and u%r==v%s==0,"physical grid")
            size = (u//r)*(v//s)
            for i in (range(size) if all_tiles else sorted({0,size//2,size-1})):
                row,col = divmod(i,u//r)
                expected = (x+l+col*r,y+d+row*s,r,s)
                check(result.tile(rank+i)==expected,"address")
                if all_tiles:
                    X,Y,_,_ = expected
                    for xx in range(X,X+r):
                        for yy in range(Y,Y+s):
                            check(not occupied[yy*W+xx],"unit overlap")
                            occupied[yy*W+xx]=1
                statistics["addresses"] += 1
            rank += size
        flat.append((x,y,w,h))
    clear(W,H,flat)
    check(rank==n,"expanded grid count")
    if all_tiles:
        check(occupied.count(0)==plan.K,"unit area")
        statistics["tiles expanded"] += rank
    for i in (-1,n):
        try:
            result.tile(i)
        except IndexError:
            continue
        raise ArithmeticError("invalid address accepted")
    statistics["physical layouts"] += 1
    statistics['physical boxes'] += len(flat)
    if U<N:
        statistics["Barnes below N"] += 1
    return result


def check_ordered():
    # A narrow packet begins two columns into the wide packet and finishes
    # in another partial row with two complete rows in between.
    l,r = List(),List()
    w = Rows(l,l.base(8,4))
    sizes = []
    for h in (1,12,3):
        n = Rows(r,r.base(2,h))
        sizes.append([area(a) for a,b in ordered_overlap(w,n)])
    check(sizes==[[2],[6,16,2],[6]],"three-part overlap")
    for bits in (12,26,80,130):
        W = (1<<bits)-1
        for H in (1,11,W):
            # Exercise both the single-row and variable-height receiving rules.
            a,b = List(),List()
            da,db = Dyadic(a,[a.base(W,H)],5),Dyadic(b,[b.base(W,H)],5)
            check(bool(da.tails)==bool(db.tails)==True,"tail required")
            for x,y in list(da.receive(db,2))+list(db.receive(da,2)):
                check(area(x)==area(y),"tail pair")
            for owner in (a,b):
                check(sum(map(area,owner.pieces))==W*H,"tail distribution")
        for m in (1,3,8):
            a,b = List(),List()
            la = [a.base(W,W) for _ in range(m)]
            lb = [b.base(m*W,W)]
            pairs = list(match((a,b),(la,lb),1,1))
            check(sum(area(x) for x,y in pairs)==m*W*W,"matching area")
            check(all(area(x)==area(y) for x,y in pairs),"matched dimensions")
            check(len(pairs)<=(3*((16*(m+1)-1).bit_length()+4)+4)*(m+1),"matching count")
            check(max(len(p.prefix) for p in a.pieces+b.pieces)<=5,"matching depth")


def check_bounds():
    from fractions import Fraction as Q
    f = Q(1,76)
    height = Q(1,2)-2*f
    width = Q(1,2)-19*f
    check(height>Q(473,1000) and width==Q(1,4),"chunk limits")
    check(Q(17,4)<9*height and Q(552,100)+7*f<23*width,"transfer limits")
    check(Q(13,2)/height**2+2*Q(1578,100)/height<96,"extra cuts")
    check(52*226+2*53+6==11864 and (127+41)*11864+2<2000000,"general estimate")
    check(43*22+2*13+2==974 and (32+36)*974+2<70000,"tight estimate")
    check((41+Q(19,4)*2888)*140+2<2000000,"small estimate")
    check(Q(8,13)+Q(8,13)**2<1,"basis split")
    for a in [144,145,151,152,159,2888,2963,2964,3000,10**30+3]:
        for b in (a+1,2*a-1,a*a+1,a+97,2*a+17):
            if gcd(a,b)!=1:
                continue
            for scale in (9,76):
                if scale==76 and a<2888:
                    continue
                C = a//scale
                sign,(d,s),(e,t) = basis(a,b,C)
                check(0<d*e<=C and d*t-e*s==a and gcd(d,e)==1,"lattice")
                check((d+sign*b*s)%a==(e+sign*b*t)%a==0,"lifts")
                check(Q(s,d)<=Q(13*a,8*C) and Q(t,e)<=Q(2*a,d*e),"lift size")


def main():
    check_ordered()
    check_bounds()
    stats = Counter()
    # Exercise all four signs and unit/nonunit examples in the actual coordinates.
    for a,b,r,s,u,v in [(3,4,1,2,2,1),(5,7,1,3,3,1),(7,8,2,3,3,2)]:
        for k in (-1,1):
            for j in (-1,1):
                P = a*b
                W,H = crt(a,b,k*r,j*u,24),crt(a,b,k*s,j*v,24)
                replay(Blueprint(W,H,a,b),stats,True)
    # The paper's numerical example and nontrivial equal-minimum transfers.
    for a,b,x,y,u,v,m in [
            (11,13,2,3,3,2,100),
            (3,17,2,8,2,8,2000000),
            (2,23,1,1,11,11,2000000),
            (3,17,2,2,8,8,2000000),
            (2,3,0,1,0,0,2000000),
            (144,163,2,3,3,2,70000),
            (2561,2580,2,3,3,2,70000),
            (2888,2889,0,0,0,0,2000000),
            (2561,2562,1234,1245,1234,1245,2000000),
            (10**40+7,10**40+8,2,3,3,2,70000)]:
        p = Blueprint(crt(a,b,x,u,m),crt(a,b,y,v,m),a,b)
        z = replay(p,stats)
        if a==11:
            check(z.counts[-1]==1444837,"published example")
            print("Example",p.W,p.H,"tiles",z.counts[-1],"boxes",len(z.boxes),
                  "supply consumed",z.requirements,flush=True)
        if a==2561 and b==2580:
            check(p.strips[0] and p.strips[1],"both transfers")
    check(stats["Barnes below N"]>=2,"Barnes branch")
    print("Geometry",dict(stats),flush=True)

    # Check projections and constants without materializing the long paths.
    rng = Random(347)
    maximum = [0]*6
    tally = Counter()
    def probe(W,H,a,b):
        p = Blueprint(W,H,a,b)
        n,N,U = target(W,H,a,b)
        check(W*H-p.K==n*a*b and p.k==W*H-U*a*b,"arithmetic")
        check(max(p.cost)<=(70000 if p.tight else 2000000)*a*b,"constant")
        if p.tight:
            check(p.depth<=11 and p.coefficients<=22 and len(p.locals)<=974,"short")
        else:
            check(p.depth<=14 and p.coefficients<=226 and len(p.locals)<=11864,"general")
        vals = [p.depth,p.coefficients,*p.strips,len(p.locals),max(p.cost)//(a*b)]
        maximum[:] = list(map(max,maximum,vals))
        tally["inputs"] += 1
        tally["tight" if p.tight else "general"] += 1
        tally["U<N" if U<N else "U=N"] += 1
        if p.base and p.base[2] is not None:
            tally["basis sign "+str(p.base[0])] += 1
        if min(p.strips)>0:
            tally["both strip directions"] += 1

    for a,b in [(2,3),(3,4),(3,5),(4,5)]:
        for x in range(a*b):
            for y in range(a*b):
                probe(x+2000000*a*b,y+2000000*a*b,a,b)
    for i in range(144):
        a = rng.choice([143,144,145,2887,2888,2889,3201,32001,rng.randrange(5,70000)])
        b = rng.choice([a+1,rng.randrange(a+1,3*a),a*a+1])
        while gcd(a,b)!=1:
            b += 1
        x,y,u,v = rng.randrange(a),rng.randrange(a),rng.randrange(b),rng.randrange(b)
        probe(crt(a,b,x,u),crt(a,b,y,v),a,b)
        h = rng.randrange(1,a//3)
        i,j = rng.choice([-1,1]),rng.choice([-1,1])
        probe(crt(a,b,2*i,h*j),crt(a,b,h*i,2*j),a,b)
    for a,b in [(10**40+7,10**40+8),(10**40+7,10**80+14*10**40+50)]:
        probe(crt(a,b,a//3,b//3),crt(a,b,2*a//3,2*b//3),a,b)
    print("Arithmetic",dict(tally))
    print("Maxima (prefix, pieces, vertical, horizontal, pairs, whole periods)",maximum)
    print("All checks passed.")


if __name__=="__main__":
    main()
