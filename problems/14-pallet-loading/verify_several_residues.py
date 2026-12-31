"""Independent expansions and finite checks for Several vacancy residues.

Run python3 -B verify_several_residues.py. Only this test file expands small
packets and full tables. The reader itself does neither for indexed access.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd
from random import Random
from several_residues import (Problem, Box, Certificate, Packet, Grid, edges,
                              forced_matrix, successor, sweep, filling_periods)


def literal(cert):
    """Enumerate all tiles by rank into physical unit-cell masks."""
    P=cert.P
    masks=[0]*P.H
    horizontal=0
    for rank in range(P.n):
        x,y,u,v=cert.tile(rank)
        assert (u,v) in ((P.a,P.b),(P.b,P.a))
        assert 0<=x and x+u<=P.W and 0<=y and y+v<=P.H
        horizontal+=int(u==P.b)
        mask=((1<<u)-1)<<x
        for j in range(y,y+v):
            assert masks[j]&mask == 0
            masks[j]|=mask
    assert horizontal==cert.horizontal
    mixed=[[0]*P.J for _ in range(P.G)]
    holes=set()
    for y,row in enumerate(masks):
        empty=((1<<P.W)-1)^row
        while empty:
            bit=empty&-empty
            x=bit.bit_length()-1
            holes.add((x,y))
            i,j=(x+P.left)%P.a,(P.bottom-1-y)%P.b
            assert i<P.G and j<P.J
            mixed[i][j]+=1
            empty-=bit
    assert len(holes)==P.W*P.H-P.n*P.a*P.b
    assert mixed==[[cert.residue_count(i,j) for j in range(P.J)] for i in range(P.G)]
    matrix,base,last=forced_matrix(P,mixed)
    X=edges(P.G,P.a,P.U)
    Y=edges(P.J,P.b,P.Z)
    actual=[[0]*len(Y) for _ in X]
    for z in cert.boxes:
        actual[X.index((z.left,z.right))][Y.index((z.bottom,z.top))]+=z.copies
    add,rem=divmod(horizontal-base,P.a*P.b)
    assert not rem and 0<=add<=last
    assert actual==[[val+add for val in row] for row in matrix]
    return holes,tuple(tuple(row) for row in mixed)


def jump(d,t,sign,scale=1,swap=False,asym=False):
    """An actual packet on a board with small corners, possibly under transposition."""
    a=d*(t+3)+1
    b=scale*a+sign*d
    assert gcd(a,b)==1
    m=t+1
    G,J=d,1 if asym else d
    w,h=scale,((sign*J)*pow(b,-1,a))%a
    if not asym:
        assert h==1
    W,H=a*m*w+sign*G,b*m*h-sign*J
    if swap:
        W,H,a,b,G,J,sign=H,W,b,a,J,G,-sign
    P=Problem.tight(W,H,a,b)
    assert P.G==G and P.J==J
    z=Box(0,0,P.left,P.right,P.bottom,P.top,m)
    return Certificate(P,[z],mixed=[[t]*J for _ in range(G)])


def jumps():
    totals=Counter()
    for d,t,sign,scale,swap,asym in product(range(2,6),range(1,6),(-1,1),(1,2),(False,True),(False,True)):
        if asym and d>2:
            continue
        cert=jump(d,t,sign,scale,swap,asym)
        P=cert.P
        holes,_=literal(cert)
        assert len(holes)==P.G*P.J*t
        if not asym:
            assert filling_periods(P.W,P.a,P.b)==filling_periods(P.H,P.a,P.b)==0
        totals['boards']+=1
        totals['tiles']+=P.n
        totals['vacancies']+=len(holes)
        totals['unequal jumps']+=int(asym)
    print('diagonals',dict(totals),flush=True)


def degree_two(rows):
    """Return the 2-regular layout and its independent corner test."""
    n=len(rows)
    P=Problem.tight(28*n-2,27*n+2,7,9)
    z=[]
    for y,row in enumerate(rows):
        for i,x in enumerate(row):
            j=sum(x in r for r in rows[:y])
            z.append(Box(4*x,3*y,2-i,1-i,2-j,1-j))
    ok=True
    for y,x in product(range(1,n),repeat=2):
        h=sum(j<x for j in rows[y])-sum(j<x for j in rows[y-1])
        v=sum(x in r for r in rows[:y])-sum(x-1 in r for r in rows[:y])
        if h*v<0: ok=False
    return P,z,ok


def regular_rows(n):
    rem=[2]*n
    rows=[]
    def go():
        if len(rows)==n:
            assert sum(rem)==0
            yield tuple(rows)
            return
        for i,j in combinations(range(n),2):
            if not rem[i] or not rem[j]:
                continue
            rem[i]-=1
            rem[j]-=1
            rows.append((i,j))
            if max(rem)<=n-len(rows):
                yield from go()
            rows.pop()
            rem[i]+=1
            rem[j]+=1
    yield from go()


def regular():
    totals=Counter()
    for n in (3,4,5):
        for rows in regular_rows(n):
            P,z,ok=degree_two(rows)
            totals['layouts']+=1
            try:
                cert=Certificate(P,z)
            except ValueError as err:
                assert not ok and str(err)=='physical overlap'
                totals['rejected']+=1
                continue
            assert ok
            holes,mixed=literal(cert)
            totals['accepted']+=1
            totals['tiles']+=P.n
            totals['vacancies']+=len(holes)
            totals['nonuniform']+=int(len(set(sum(mixed,())))>1)
    print('degree two',dict(totals),flush=True)
    rows=((0,1),(0,2),(1,3),(2,4),(3,5),(4,5))
    P,z,ok=degree_two(rows)
    assert ok
    B=Certificate(P,z,horizontal=144,mixed=[[0,4],[4,0]])
    holes,mixed=literal(B)
    print('six rows',P,'holes',sorted(holes),'mixed',mixed,'matrix',forced_matrix(P,mixed),flush=True)


def arcs():
    totals=Counter()
    for a,b in product(range(3,24),repeat=2):
        if gcd(a,b)!=1: continue
        U=pow(b,-1,a)
        Z=(b*U-1)//a
        for span in range(1,min(a,b)):
            for modulus,step,other,reverse in ((a,U,b,Z),(b,Z,a,U)):
                E=edges(span,modulus,step)
                assert sum((v-u)*reverse%other for u,v in E)==other
                for i,j in product(range(span+1),repeat=2):
                    assert successor(span,modulus,step,i,j)==((i,j) in E)
                    totals['tests']+=1
    print('successor',dict(totals),flush=True)


def returns():
    """Check the size separation for every permitted span at the stated threshold."""
    totals=Counter()
    for a,b in product(range(3,43),repeat=2):
        if gcd(a,b)!=1: continue
        U=pow(b,-1,a)
        Z=(b*U-1)//a
        for K in range(1,(min(a,b)-1)//2+1):
            for J in range(1,K+1):
                R=1
                for d in range(1,K):
                    if K%d or J%d: continue
                    den=min(d*Z%b,-d*Z%b)
                    R=max(R,(b+den-1)//den)
                T=4*(K+R)
                X=edges(K,a,U)
                Y=edges(J,b,Z)
                xs=[j-i for i,j in X if ((j-i)*Z%b)*T<b]
                ys=[j-i for i,j in Y if ((j-i)*U%a)*T<a]
                totals['tests']+=1
                if xs and ys:
                    assert len(set(xs+ys))==1
                    d=abs(xs[0])
                    if K%d or J%d:
                        totals['imbalance']+=1
                    else:
                        assert K==J==d and len(xs)==len(ys)==1
                        totals['isolated']+=1
    print('returns',dict(totals),flush=True)


def permutation_check():
    """Check one-cell transfer obstructions using a nonunit pair of jumps."""
    totals=Counter()
    for n in range(3,7):
        P=Problem.tight(13*n+2,15*n-2,13,15)
        def packing(seq,weights):
            x,y={},{}
            pos=0
            for v in sorted(seq):
                x[v]=pos
                pos+=weights[v]
            pos=0
            for v in seq:
                y[v]=pos
                pos+=weights[v]
            return Certificate(P,[Box(x[v],y[v],0,2,0,2,weights[v]) for v in seq])
        for seq in permutations(range(n)):
            try:
                packing(seq,[1]*n)
            except ValueError as err:
                assert str(err)=='physical overlap'
                continue
            for i in range(1,n-1):
                v=seq[i]
                if v in (0,n-1): continue
                def direction(a,b,c):
                    return int(a<b<c)-int(a>b>c)
                blocked=direction(seq[i-1],v,seq[i+1])*direction(seq.index(v-1),i,seq.index(v+1))<0
                weights=[1]*n
                weights[v]=0
                weights[seq[0]]=2
                try:
                    cert=packing(seq[:i]+seq[i+1:],weights)
                except ValueError as err:
                    assert blocked and str(err)=='physical overlap'
                    totals['blocked']+=1
                    continue
                assert not blocked
                literal(cert)
                totals['legal']+=1
    print('transfers',dict(totals),flush=True)


def large():
    rng=Random(347)
    totals=Counter()
    for scale,swap,sign,asym in product((1,5),(False,True),(-1,1),(False,True)):
        B=jump(2,2**230+1,sign,scale,swap,asym)
        P=B.P
        ranks={0,P.n-1,B.horizontal-1,B.horizontal,*[rng.randrange(P.n) for _ in range(40)]}
        pieces=[]
        for r in ranks:
            x,y,u,v=B.tile(r)
            pieces.append(Grid(x,y,u,v,u,v))
        sweep(P.W,P.H,pieces)
        totals['boards']+=1
        totals['rank checks']+=len(pieces)
        totals['max bits']=max(totals['max bits'],P.n.bit_length())
    print('large',dict(totals),flush=True)


def malformed():
    count=0
    B=jump(2,4,1)
    P=B.P
    bad=[
        ([],{}),
        ([Box(0,0,0,2,0,2,0)],{}),
        ([Box(0,0,0,2,0,2,6)],{}),
        ([Box(0,0,0,2,2,1,2)],{}),
        ([Box(0,0,0,1,0,2)],{}),
        ([Box(0,0,0,2,0,2,5),Box(0,0,0,2,0,2)],{}),
        ([Box(0,0,0,2,0,2.0,5)],{}),
        (B.boxes,{'horizontal':6}),
        (B.boxes,{'mixed':[[4,4],[5,3]]}),
        (B.boxes,{'mixed':[[4,4]]}),
    ]
    for z,kwargs in bad:
        try: Certificate(P,z,**kwargs)
        except ValueError:
            count+=1
            continue
        raise AssertionError(z)
    for i in (-1,P.n):
        try: B.tile(i)
        except IndexError:
            count+=1
            continue
        raise AssertionError(i)
    print('rejections',count,flush=True)


if __name__=='__main__':
    jumps()
    regular()
    arcs()
    returns()
    permutation_check()
    large()
    malformed()
