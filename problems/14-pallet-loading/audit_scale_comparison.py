"""Check the exact numerical claims in staging.md. Uses only standard Python.

Optional flag --project imports the implementation in ../scaling, with the
project's pallet-loading modules on PYTHONPATH. Run with Python -B.
"""
from scale_comparison import (Q, floor, ceil, area, scale, isermann, real_opt, same, interval,
                     bound, knots, support, rows, barnes)
import sys

def witness24():
    # Mirror these rows in the two center lines. This is a feasible integer dual.
    a=[
        [0,0,0,0,0,0,0,1,0,8,0,0],
        [0,0,8,0,20,1,6,0,1,8,0,4],
        [8,0,4,4,0,7,0,5,7,0,8,2],
        [0,0,9,3,0,1,0,8,0,0,4,2],
        [0,15,0,1,0,7,8,0,8,0,0,8],
        [0,1,3,0,12,0,2,2,0,8,4,0],
        [0,0,4,0,8,4,0,0,4,8,0,2],
        [0,12,0,0,4,4,4,4,4,0,4,4],
        [0,0,12,4,0,0,6,6,0,0,4,4],
        [4,0,8,0,0,8,4,0,8,0,0,6],
        [2,2,0,4,8,0,0,4,0,8,4,0],
    ]
    def val(i,j): return a[min(j,21-j)][min(i,23-i)]
    assert min(map(min,a))>=0
    total=sum(val(i,j) for i in range(24) for j in range(22))
    sums=[sum(val(i,j) for i in range(x,x+w) for j in range(y,y+h))
          for w,h in [(5,3),(3,5)] for x in range(25-w) for y in range(23-h)]
    assert total==1536 and min(sums)==44 and total<35*min(sums)
    print('24x22 dual:',len(sums),'placements, minimum',min(sums),'total',total)
    return a

def iso():
    W,D=1189,841
    def f(i): return 19*i//26
    def g(i): return 37*i//27
    assert [f(t) for t in (W,D,37,26)]==[868,614,27,19]
    assert [g(f(t)) for t in (W,D,37,26)]==[W,D,37,26]
    # A fitting pair counts respectively long then short arcs.
    def pairs(L,b,a):
        return {(j,i) for j in range(L//b+1) for i in range((L-j*b)//a+1)}
    for T,r in [(W,775),(D,396)]:
        p=pairs(T,37,26)
        assert len(p)==r and p==pairs(f(T),27,19)
    assert {(4,40),(23,13)}<=pairs(W,37,26)
    assert not ({(16,23),(2,43)}&pairs(W,37,26))
    assert (15,11) in pairs(D,37,26)
    # Prefix sums of the sparse diagonal weightmap. No sampling of placements.
    table=[[0]*(W+1)]
    for j in range(D):
        s=[0]
        last=table[-1]
        acc=0
        for i in range(W):
            if f(j+1)>f(j) and f(i+1)>f(i) and (f(i)+f(j))%27==26:
                acc+=1
            s.append(last[i+1]+acc)
        table.append(s)
    assert table[D][W]==19736
    for w,h in [(37,26),(26,37)]:
        count=0
        diag,base=W*D,W*D
        for j in range(D-h+1):
            bottom,top=table[j],table[j+h]
            for i in range(W-w+1):
                count+=1
                diag=min(diag,top[i+w]-top[i]-bottom[i+w]+bottom[i])
                base=min(base,(f(i+w)-f(i))*(f(j+h)-f(j)))
        assert diag==19 and base==513 and f(W)*f(D)==532952
        print('ISO',w,h,'placements',count,'map minima',base,diag)
    assert Q(19736,19)<Q(1038768234,10**6)<Q(532952,513)<1039

def profiles():
    # A direct check of the integer row and column model. Generate all feasible
    # row counts, add them repeatedly, then compare every possible orientation
    # split with the support-hull criterion, both with and without wall reduction.
    count=passed=0
    def sums(T,L,b,a,vertical):
        choices={(h,v) for h in range(T+1) for v in range(T+1)
                if (a*h+b*v if vertical else b*h+a*v)<=T}
        p={(0,0)}
        for _ in range(L):
            p={(h+i,v+j) for h,v in p for i,j in choices}
        return p
    for W in range(3,10):
        for D in range(3,W+1):
            for b in range(2,D+1):
                for a in range(1,b):
                    N=W*D//(a*b)
                    A=area(W,D,b,a)
                    t=Q(b,a)
                    xi,yi=a*support(W,a,b,t),a*support(D,a,b,t)
                    assert xi.denominator==yi.denominator==1
                    for red in (False,True):
                        X,Y=(int(xi),int(yi)) if red else (W,D)
                        if red:
                            I=isermann(W,D,b,a)
                        else:
                            I=([(z,t,support(W,a,b,z)*Q(D,a)) for z in knots(W,a,b)]
                              +[(t,w,Q(W,a)*support(D,a,b,w)) for w in knots(D,a,b)]
                              +[(Q(1),Q(0),(W//b)*Q(D,a)),(Q(0),Q(1),(D//b)*Q(W,a))])
                        R=sums(W,Y,b,a,False)
                        C=sums(D,X,b,a,True)
                        for n in range(1,N+2):
                            lo,hi=interval(I,n)
                            low,high=interval(A,n)
                            for k in range(n+1):
                                l=n-k
                                p=(a*k,b*l) in R and (b*k,a*l) in C
                                assert (lo<=k<=hi)==p
                                if low<=k<=high:
                                    assert p
                                count+=1
                                passed+=int(p)
    print('integer profile checks',count,'feasible',passed)

def relaxed_class():
    def caps(L,b,a):
        return tuple(i for j,i in rows(L,a,b))
    def bs(W,D,b,a):
        return min(barnes(Q(W,t),Q(D,t))*Q(t*t,a*b) for t in (a,b))
    assert caps(26,7,3)==(8,6,4,1)
    assert caps(18,5,2)==caps(28,8,3)==(9,6,4,1)
    assert caps(19,7,3)==caps(13,5,2)==caps(20,8,3)==(6,4,1)
    assert bs(26,19,7,3)==Q(70,3)
    assert bs(18,13,5,2)==23
    assert bs(28,20,8,3)==Q(68,3)
    print('Relaxed class checked at two representatives')

def a9():
    """Independent replay of the short CoPEER row and column argument."""
    W,D,b,a=1189,841,52,37
    boxes=[(52*i,37*j,52,37) for i in range(20) for j in range(3)]
    boxes += [(1040+37*i,52*j,37,52) for i in range(4) for j in range(2)]
    boxes += [(37*i,111+52*j,37,52) for i in range(32) for j in range(14)]
    assert len(boxes)==516
    for i,(x,y,w,h) in enumerate(boxes):
        assert 0<=x and x+w<=W and 0<=y and y+h<=D
        assert (w,h) in ((a,b),(b,a))
        for X,Y,u,v in boxes[:i]:
            assert x+w<=X or X+u<=x or y+h<=Y or Y+v<=y
    for L,J,T in [(W,1188,160),(D,839,113)]:
        assert max(b*j+a*i for j,i in rows(L,a,b))==J
        assert max(7*j+5*i for j,i in rows(L,a,b))==T
    totals=[]
    for n in range(518):
        m=517-n
        K=839*160-(7*a*n+5*b*m)
        L=1188*113-(5*b*n+7*a*m)
        assert K==n-180 and L==341-n and K+L==161
        # A V tile occurs in one row of each residue mod 52. Similarly
        # an H tile occurs in one column of each residue mod 52.
        rr=sum(((4*len(range(i,839,52))-m)*5)%7 for i in range(52))
        cc=sum(((3*len(range(i,1188,52))-n)*5)%7 for i in range(52))
        assert K<rr or L<cc
        totals.append(rr+cc)
    assert min(totals)==245
    assert [totals[180+r] for r in range(7)]==[294,301,245,245,609,245,245]
    print('A9 independent check',len(boxes),'tiles,',len(totals),'orientation counts')

def layouts():
    cases=[
        (26,19,7,3,22,[(0,0,3,7,4,1),(7,12,3,7,6,1),(0,7,7,3,1,4),(12,0,7,3,2,4)]),
        (14,13,4,3,14,[(0,0,4,3,2,4),(8,0,3,4,2,3)]),
        (24,22,5,3,34,[(0,0,3,5,1,4),(3,0,3,5,7,2),(3,10,5,3,4,4)]),
        (32,22,5,4,34,[(0,0,4,5,8,2),(0,10,5,4,6,3)]),
    ]
    for W,D,b,a,n,blocks in cases:
        cells=set()
        count=0
        for x,y,u,v,c,r in blocks:
            assert (u,v) in ((a,b),(b,a)) and min(c,r)>0
            assert 0<=x and x+u*c<=W and 0<=y and y+v*r<=D
            for i in range(x,x+u*c):
                for j in range(y,y+v*r):
                    assert (i,j) not in cells
                    cells.add((i,j))
            count+=c*r
        assert count==n and len(cells)==a*b*n,(W,D,b,a,n,count)
    print('verified layouts',len(cases))

def comparison(do_project=False):
    if do_project:
        import scale_bounds as project
    examples=[
        ((6,6,4,1),8,8),
        ((9,8,5,2),6,6),
        ((19,19,7,2),24,24),
        ((26,19,7,3),Q(68,3),22),
        ((18,13,5,2),Q(68,3),22),
        ((28,20,8,3),Q(68,3),22),
        ((14,13,4,3),15,14),
        ((24,22,5,3),35,35),
        ((32,22,5,4),35,35),
        ((43,26,7,3),53,53),
        ((1189,841,37,26),Q(19736,19),1038),
    ]
    for c,expected,cap in examples:
        W,D,b,a=c
        top=W*D//(a*b)
        Ic,Ac,Sc=isermann(*c),area(*c),scale(*c)
        i,f,s=[real_opt(cuts)[0] for cuts in (Ic,Ac,Sc)]
        common=same(*c,top)[0]
        print(c,'Isermann',i,'DFF area',f,'common',common,'independent',s,'integer',bound(Sc,top),'cuts',len(Sc))
        assert s<=f<=i and s<=common and common==expected
        assert bound(Sc,top)==cap
        if c==(26,19,7,3):
            assert (i,f,s)==(Q(93,4),Q(116,5),Q(68,3))
            assert all(Q(68,5)*z+Q(48,5)*w<=r for z,w,r in Ac)
        if c==(14,13,4,3):
            assert (i,f,s)==(15,15,Q(89,6))
            assert all(9*z+6*w<=r for z,w,r in Ac)
        if c==(24,22,5,3):
            assert all(20*z+15*w<=r for z,w,r in Sc)
        if c==(32,22,5,4):
            assert all(18*z+17*w<=r for z,w,r in Sc)
        if W==1189:
            assert (i,f,s)==(Q(1920119,1848),Q(532952,513),Q(19736,19))
            assert interval(Ic,1039)==(429,Q(905,2))
            assert all(352*z+Q(13048,19)*w<=r for z,w,r in Sc)
        if do_project:
            assert project.common(*c)[0]==common
            assert project.upper(*c)==cap
            for n in (cap,cap+1):
                lo,hi=interval(Sc,n)
                ans=None if ceil(lo)>floor(hi) else (ceil(lo),floor(hi))
                assert project.orientations(*c,n)==ans
                if ans is None:
                    proof=project.exclusion(*c,n)
                    assert project.verify(*c,n,proof)
    print('comparison boards',len(examples),'project',do_project)

if __name__=='__main__':
    assert __debug__
    witness24()
    relaxed_class()
    layouts()
    a9()
    comparison('--project' in sys.argv)
    iso()
    profiles()
