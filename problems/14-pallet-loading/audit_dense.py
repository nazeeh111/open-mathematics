"""Independent expansion from the signed recipe and production packet checks.

This script does not call the indexed formulas when deriving the boxes.
Only bounded tests expand a layout; direct constructions never call this script.
"""
from itertools import product,pairwise
from collections import Counter
from random import Random
from diagonal_packets import Board,Packet,Panel,check_panels
from dense_reader import Dense
from dense_glue import read


def reference(k,M,N,L,H,c=1,d=1):
    r=k-1
    a,b=k*H-d,k*L-c
    s=b*H-a*L
    p,q=2*r*(M+1)-3,2*r*(N+1)-3
    t=k*(2*k*k*M*N-k*(M+N)+1)+2
    W=b*H+a*(t*L%b)+p*a*b
    V=a*L+b*(t*H%a)+q*a*b
    B=Board(W,V,a,b)
    X,Y=B.X,B.Y
    top=2*k*N-1
    right=2*k*M-1

    def positions(L,c,b,n,t):
        x=L+(k-2)*b
        S=[x]
        for i in range(n-1):
            if i%2:
                x+=r*L-c+c*int((i+1)//2%k==r)
            else:
                x+=r*L+c*(t-1)+c*int(((n-1-i)//2)%k==r)
            S.append(x)
        return S
    XS=positions(L,c,b,right,top)
    YS=positions(H,d,a,top,right)
    packets=[]
    for j in range(top):
        for i in range(right):
            u=XS[i]+(1 if i%2==0 else -1)*c*((j+1)//2)
            v=YS[j]+(1 if j%2==0 else -1)*d*((i+1)//2)
            sign=s if i%2==j%2 else -s
            packets.append(Packet(u,v,sign,sign,r if sign==s else 1))
    def wall(M,L,H,c,d,b,T,ts):
        width=L+(k-2)*b
        def box(x,y,fx,fy):
            if ts:x,y,fx,fy=y,x,fy,fx
            z=Packet(x,y,s*fx,s*fy)
            packets.append(z)
            _,_,u,v=B.span(z)
            packets.append(Packet(X-u,Y-v,s*fx,s*fy))
        def row(y,count,trailing,sy):
            x=width-count*b-trailing*L
            for _ in range(count):
                box(x,y,1,sy)
                box(x+L,y,-1,sy)
                x+=b
            if trailing:box(x,y,1,sy)
        for g in range(M):
            for i in range(1,k+1):
                if g==M-1 and i==k:break
                y=T[2*(g*k+i)-1]
                if i<r:row(y-H,r-i,0,1)
                width+=c
                if i<r:row(y,r-i-1,1,-1)
                elif i==r:
                    x=width-c-L
                    for j in range(r):
                        box(x,y+j*H,1,1)
                        x-=k*L
                else:row(y,r-1,1,-1)
    wall(N,L,H,c,d,b,YS,False)
    wall(M,H,L,d,c,a,XS,True)
    assert sum(p.m*p.sx*p.sy for p in packets)==t+1
    return B,packets


def physical(B,boxes,panels):
    """Direct physical tile sweep for small boards, reconstruct each vacancy."""
    tiles=[]
    for panel in panels:
        if panel.m>1:
            C=(panel.dx-panel.s)//panel.m
            D=C+panel.s
            for i,j in product(range(panel.m),repeat=2):
                x=panel.x+j*C+panel.s*(j>i)
                y=panel.y+i*D-panel.s*(i>j)
                w,h,dx,dy=(B.b,B.a,D,C) if i==j else (B.a,B.b,C,D)
                tiles.extend((u,v,w,h) for u in range(x,x+dx,w) for v in range(y,y+dy,h))
        else:
            tiles.extend((u,v,panel.w,panel.h)
                     for u in range(panel.x,panel.x+panel.dx,panel.w)
                     for v in range(panel.y,panel.y+panel.dy,panel.h))
    events={}
    for i,(x,y,w,h) in enumerate(tiles):
        assert 0<=x<x+w<=B.W and 0<=y<y+h<=B.H and {w,h}=={B.a,B.b}
        events.setdefault(x,[]).append((1,i))
        events.setdefault(x+w,[]).append((0,i))
    active=set()
    holes=set()
    for x,u in pairwise(sorted(events)):
        for enter,i in events[x]:
            if enter:active.add(i)
            else:active.remove(i)
        z=0
        for y,h in sorted((tiles[i][1],tiles[i][3]) for i in active):
            if z!=y:
                assert y-z==u-x==1,(x,z,u,y)
                holes.add((x,z))
            z=y+h
        assert z==B.H
    assert len(tiles)==len(set(tiles))==B.N and len(holes)==B.t
    return set(tiles),holes


def small(args,rng,stats,expand=False):
    B,boxes=reference(*args)
    R=Dense(*args)
    assert Counter(R.boxes())==Counter(boxes)
    assert B.N==R.n
    panels=B.panels(boxes)
    stats['boxes']+=len(boxes)
    stats['boards']+=1
    if expand:
        tiles,holes=physical(B,boxes,panels)
        stats['expanded boards']+=1
        stats['literal tiles']+=len(tiles)
        stats['vacancies']+=len(holes)
    # Independent ordering on the actual packet list, then explicit anchor intervals.
    blocks=[B.span(p) for p in boxes]
    offset=0
    queries={}
    for packet in R.boxes():
        p=B.panel(packet)
        for index in {0,p.count-1,rng.randrange(p.count)}:
            if rng.randrange(5)==0:
                queries[index+offset]=p.tile(index)
        offset+=p.count
    assert offset==R.ncore+R.nwall
    for y in {0,B.Y-1,*[rng.randrange(B.Y) for _ in range(7)]}:
        active=sorted((x,u) for x,d,u,v in blocks if d<=y<v)
        count=B.X*y-sum((u-x)*max(0,min(y,v)-d) for x,d,u,v in blocks)
        assert R.below(y)==count
        for x in {0,B.X-1,*[rng.randrange(B.X) for _ in range(12)]}:
            before=x-sum(max(0,min(x,u)-l) for l,u in active)
            assert R.before(x,y)==before
            stats['prefix checks']+=1
            if all(u<=x or l>x for l,u in active):
                f=sum(u<=x for l,u in active)%2
                g=sum(v<=y and l<=x<u for l,d,u,v in blocks)%2
                assert R.before(x,y,False,True)==f and R.before(y,x,True,True)==g
                if rng.randrange(8)==0:
                    queries[offset+count+before]=(B.a*x+R.s*f,B.b*y-R.s*g,B.a,B.b)
    for index,expected in queries.items():
        got=R.tile(index)
        assert got==expected,(args,index,got,expected)
        if expand:assert got in tiles
        stats['index checks']+=1


def main():
    stats=Counter();rng=Random(343235)
    for args in [(3,1,1,16,15),(3,1,1,15,16),(3,1,1,33,49,2,3),
                 (3,1,2,153,154),(3,2,1,154,153),(4,1,1,51,52),
                 (5,1,1,161,241,2,3),(4,2,1,201,302,2,3),
                 (3,2,2,503,754,2,3),(4,1,2,107,106)]:
        if len(args)==7 and abs(args[3]*args[6]-args[4]*args[5])!=1:
            raise ValueError(args)
        small(args,rng,stats,args[3] in [15,16])
        print(args,dict(stats),flush=True)
    for k,M,N in [(2**12,1,1),(3,2**128,2**120-3),(2**40+1,2**63,2**41)]:
        t=k*(2*k*k*M*N-k*(M+N)+1)+2
        R=Dense(k,M,N,t+4,t+3)
        for idx in [0,R.ncore-1,R.ncore,R.ncore+R.nwall-1,R.ncore+R.nwall,R.n-1]:
            x,y,w,h=R.tile(idx)
            assert 0<=x<=R.W-w and 0<=y<=R.H-h and {w,h}=={R.a,R.b}
            stats['huge tile queries']+=1
        print('huge case',k.bit_length(),M.bit_length(),N.bit_length(),R.n.bit_length(),flush=True)
    print('PASS',dict(stats),flush=True)


if __name__=='__main__':
    main()
