"""Finite independent checks for crossing_times.py. Use Python 3.10 or later."""

from collections import Counter
from fractions import Fraction
from math import ceil, gcd
from random import Random

import audit_ordered_crossings as dense
import crossing_times as reader


def timing(stats):
    for q in range(2,12):
        for R in range(2,31):
            for z in range(1,R):
                if gcd(R,z) != 1:
                    continue
                for d in (1,2,3,11):
                    for n,b in ((1,11),(3,5),(1,1),(3,2),(7,4),(13,5),(5,1),(103,3)):
                        L = Fraction(d*n,b)
                        D = R-z
                        optimum = max([Fraction(d*D,q-1)] + [
                            Fraction(int(h*L),h) for h in range(1,q-1)])
                        expected = ((q-1)*L >= d*D and
                                    ceil(d*z/optimum)*D <= (q-1)*z and
                                    (optimum > Fraction(d*D,q-1) or (q-1)%D == 0))
                        assert reader.enough_time(q,R,z,d,n,b) == expected
                        stats["time comparisons"] += 1


def cells(stats):
    for R in range(2,20):
        for z in range(1,R):
            if gcd(R,z) != 1:
                continue
            for n,b in ((2,5),(7,10),(1,1),(5,3),(7,2),(200,1)):
                spacing = Fraction(n,b)
                cost = reader.max_cut_cost(R,z,n,b)
                blocks = list(dense.translated(R,z,spacing))
                assert cost == max(block.levels[-1]-1 for block in blocks)
                stats["translated cost comparisons"] += 1
                for q in (cost+1,cost+4):
                    T = q*R-z
                    columns, _ = dense.assemble(R,z,q,spacing,blocks)
                    compact = reader.TranslatedTable(R,T,n,b)
                    prefixes = [0]*R
                    for j, column in enumerate(columns):
                        Q = 0
                        for i,x in enumerate(column):
                            total = x+prefixes[i]+Q
                            ell = ceil(Fraction(total,R))
                            expected = (x,prefixes[i],Q,ell,ell*R-total)
                            actual = compact.cell(i+1,j+1)
                            assert actual == expected,(R,z,q,n,b,i,j,actual,expected)
                            Q += x
                            prefixes[i] += x
                            stats["indexed cells"] += 1
                    assert prefixes == [T]*R
                    stats["translated tables"] += 1


def request(R,z,q,d,e,f,J):
    # a-b=e, b=(e*J+1)/f and Z=aJ.
    T = q*R-z
    b, rem = divmod(e*J+1,f)
    a = b+e
    assert not rem and e*J+1 == f*b and gcd(a,b) == 1
    K = d*R*T*e
    assert K < min(a,b)
    W,H = (q+1)*a*b-d*(R+T)*a*J-d*R, R*a+T*b
    n, rem = divmod(W*H-K,a*b)
    assert min(W,H,n) > 0 and not rem
    return W,H,a,b,n


def replay(args, stats, literal=False):
    A,B,a,b,n = args
    t = reader.decide(*args)
    assert t and reader.verify(*args,t)
    assert t == reader.decide(*args,fractional=True)
    g = gcd(a,b)
    packed = t.layout()
    assert packed.n == n and packed.scale == g
    R,T = t.R,t.T
    W,H = t.W,t.H
    if t.transpose:
        assert (W,H) == (B//g,A//g)
    else:
        assert (W,H) == (A//g,B//g)
    # A signed corner test gives exact coverage after filling the declared gaps.
    corners = Counter()

    def box(x,y,w,h,sign=1):
        assert 0 <= x <= x+w <= W and 0 <= y <= y+h <= H
        corners[x,y] += sign
        corners[x+w,y] -= sign
        corners[x,y+h] -= sign
        corners[x+w,y+h] += sign

    box(0,0,W,H,-1)
    area = 0
    for i in range(1,R+1):
        for j in range(1,T+1):
            x,y,_,_ = packed.crossing(i,j)
            box(x,(R-i)*packed.M+j*packed.C,y-x,t.e)
            area += (y-x)*t.e
    assert area == W*H-n*t.a*t.b
    count = 0
    for kind in ("M","C"):
        for k in range(1,(R if kind=="M" else T)+1):
            for h in range((T if kind=="M" else R)+1):
                i,j = (k,h) if kind == "M" else (h,k)
                x,y,nx,ny,w,l = packed.grid(kind,i,j)
                assert nx>=0 and ny>0 and {w,l}=={t.a,t.b}
                box(x,y,nx*w,ny*l)
                if nx:
                    stats["nonempty grids"] += 1
                    indices = range(nx*ny) if literal else (0,nx*ny-1,(nx*ny)//2)
                    for z in indices:
                        xx,yy = x+(z%nx)*w, y+(z//nx)*l
                        tile = (yy,xx,l,w) if t.transpose else (xx,yy,w,l)
                        assert tuple(g*v for v in tile)==packed.tile(count+1+z)
                        stats["rank queries"] += 1
                count += nx*ny
    assert count == n and not any(corners.values())
    stats["expanded layouts"] += 1
    if literal:
        stats["fully indexed tiles"] += n


def examples(stats):
    cases = [
        (request(11,6,3,1,41,3,1000),False),
        (request(9,5,3,1,23,2,1001),False),
        (request(9,5,3,1,12,1,1000),True),
        ((31127035,349546,4621,4591,512860),True),
        ((31739913120,11994807704,93331,93026,43849915136),None),
    ]
    for args,ok in cases:
        W,H,a,b,n = args
        for g in (1,11,2**33+1):
            for u,v in ((a,b),(b,a)):
                for x,y in ((W,H),(H,W)):
                    raw = g*x+g//3,g*y+g//2,g*u,g*v,n
                    result = reader.decide(*raw)
                    if ok:
                        replay(raw,stats)
                    else:
                        assert result is ok
                        if ok is False:
                            assert reader.decide(*raw,fractional=True) is False
                    stats["scaled requests"] += 1
    for args in ((870,650,19,32,930),(1152,738,35,22,1104),(219,186,13,9,348)):
        replay(args,stats,True)
    accepted = cases[2][0]
    plan = reader.decide(*accepted)
    malformed = [None,False,tuple(plan),plan._replace(scale=True),plan._replace(transpose=0),
                 plan._replace(method="reflected"),plan._replace(W=plan.W+1),
                 tuple.__new__(reader.Certificate,()),tuple.__new__(reader.Certificate,(*plan,7))]
    for bad in malformed:
        assert not reader.verify(*accepted,bad)
        stats["malformed plans"] += 1
    for i in range(5):
        bad = list(accepted)
        bad[i] += 1
        assert not reader.verify(*bad,plan)
        stats["tampered requests"] += 1


def transitions(stats):
    for w in (2,3,4,5,7,30,2**25,2**63,2**127):
        R,z = 6*w-2, 4*w-1
        q = w+1
        T = q*R-z
        length = 1+2*w*R*T
        no = request(R,z,q,1,2*w*(R+2)-1,2*w,length)
        yes = request(R,z,q,1,R+2,1,length)
        assert reader.decide(*no,fractional=True) is False
        plan = reader.decide(*yes)
        assert reader.verify(*yes,plan)
        if w <= 3:
            replay(yes,stats)
        else:
            W,H,a,b,n = yes
            for rank in (1,n//3,n):
                x,y,u,v = plan.tile(rank)
                assert min(x,y)>=0 and x+u<=W and y+v<=H and {u,v}=={a,b}
                stats["variable-q ranks"] += 1
        stats["variable-q pairs"] += 1
    for m in (*range(5,26),2**50,2**253):
        R,z = 4*m-1,2*m
        T = 3*R-z
        for step in range(1, min(6,m//5)+1):
            e = R + m + step - 1
            L = R*T+1
            no = request(R,z,3,1,e,1,L)
            assert reader.enough_time(3,R,z,1,(m+step-1)*L+1,L)
            assert reader.decide(*no,fractional=True) is False
            stats["three-layer exclusions beyond time tests"] += 1


def balanced(stats):
    for z in range(6,44):
        r = 2*z-1
        t = 5*z-3
        table = reader.BalancedTable(z)
        bound = -(-(2*z-3)//3)
        blocks = []
        for k in range(z):
            start,u,g,s,v = table.block(k)
            blocks.append(dense.Block(start,s,tuple(b-a for a,b in zip(u,v)),v.count(z)))
        columns, history = dense.assemble(r,z,3,bound,blocks)
        assert len(columns)==t
        prefixes = [0]*r
        for j, column in enumerate(columns):
            Q = 0
            for i,x in enumerate(column):
                total = x+prefixes[i]+Q
                ell = ceil(Fraction(total,r))
                expected = (x,prefixes[i],Q,ell,ell*r-total)
                actual = table.cell(i+1,j+1)
                assert actual == expected,(r,z,i,j,actual,expected)
                Q += x
                prefixes[i] += x
                stats["balanced table cells"] += 1
        assert prefixes == [t]*r
        stats["balanced tables"] += 1
        if z <= 11:
            args = request(r,z,3,1,r+bound,1,r*t+1)
            assert reader.decide(*args).method=="balanced"
            replay(args,stats)
        if z in (6,7,9,10,12,15):
            lower=bound-1
            no = request(r,z,3,1,r+lower,1,r*t+1)
            assert reader.decide(*no) is False
            stats["additional matched boundaries"] += 1
    for z in (2**53,2**127+1,2**311):
        R,T = 2*z-1,5*z-3
        bound = -(-(2*z-3)//3)
        args = request(R,z,3,1,R+bound,1,R*T+1)
        W,H,a,b,n = args
        plan = reader.decide(*args)
        assert reader.verify(*args,plan) and plan.method=="balanced"
        for rank in (1,n//2,n):
            x,y,u,v = plan.tile(rank)
            assert min(x,y)>=0 and x+u<=W and y+v<=H and {u,v}=={a,b}
            stats["balanced large ranks"] += 1


def offsets(stats):
    # In these families the first relaxation below the integral budget matters.
    for z in (8,11,14,17):
        R,T = 2*z-1,5*z-3
        for d in (2,3,4,7,2**73+1):
            L = reader.drop_budget(z,d)
            assert 2*L + int(L) >= 2*z-3
            less = L - Fraction(1,d)
            assert 2*less + int(less) < 2*z-3
            assert d*L == int(d*L)
            e = d*R + int(d*L)
            request0 = request(R,z,3,d,e,1,d*R*T+1)
            W,H,a,b,n = request0
            plan = reader.decide(*request0)
            assert plan and plan.method=="balanced" and reader.verify(*request0,plan)
            assert d*(L+R) <= Fraction(b,d*R*T+1) < d*(ceil(L)+R)
            replay(request0,stats)
            stats["fractional-offset layouts"] += 1
    for z,d in ((6,2),(6,3),(6,142),(9,2)):
        R,T = 2*z-1,5*z-3
        L = reader.drop_budget(z,d)
        e = d*R + int(d*L)
        assert reader.decide(*request(R,z,3,d,e-1,1,d*R*T+1),
                             fractional=True) is False
        yes = request(R,z,3,d,e,1,d*R*T+1)
        assert reader.verify(*yes,reader.decide(*yes))
        stats["matched boundaries with d>1"] += 1
    z,d = 3*(2**113)+2,2**97+1
    R,T = 2*z-1,5*z-3
    L = reader.drop_budget(z,d)
    args = request(R,z,3,d,d*R+int(d*L),1,d*R*T+1)
    W,H,a,b,n = args
    plan = reader.decide(*args)
    assert reader.verify(*args,plan) and plan.method=="balanced"
    for rank in (1,n//2,n):
        x,y,u,v = plan.tile(rank)
        assert all(type(r) is int for r in (x,y,u,v))
        assert min(x,y)>=0 and x+u<=W and y+v<=H and {u,v}=={a,b}
        stats["large fractional-offset ranks"] += 1


def huge(stats):
    rng = Random(855)
    for bits in (6,20,64,128,300):
        z = 2**bits+1
        R = z+4
        n3 = 2**(3*bits)+1
        no = request(R,z,3,1,2*R+5,2,n3)
        yes = request(R,z,3,1,R+3,1,n3)
        assert reader.decide(*no,fractional=True) is False
        plan = reader.decide(*yes)
        assert reader.verify(*yes,plan)
        W,H,a,b,n = yes
        for rank in (1,n//2,n,rng.randrange(1,n)):
            x,y,w,h = plan.tile(rank)
            assert min(x,y)>=0 and x+w<=W and y+h<=H and {w,h}=={a,b}
            stats["large rank queries"] += 1
        stats["largest count bits"] = max(stats["largest count bits"],n.bit_length())
        stats["large exact pairs"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions active.")
    stats = Counter()
    for test in (offsets,examples,transitions,balanced,cells,timing,huge):
        print(test.__name__,flush=True)
        test(stats)
        print(dict(stats),flush=True)
