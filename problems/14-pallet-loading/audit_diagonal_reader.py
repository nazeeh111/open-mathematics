"""Independent expansion and large-index checks, with no nonstandard dependencies."""
from collections import Counter
from random import Random
from diagonal_reader import Reader,limit
from itertools import product
from time import monotonic

rng=Random(143581)
stats=Counter()


def explicit(R,dense):
    # Expand horizontal grids and fill the remaining anchor square positions.
    # A 1D sweep on physical x intervals then checks containment and disjointness.
    a,b=R.a,R.b
    macros=[]
    occupied=set()
    for j in range(R.Y):
        for i in range(R.X):
            m=R.macro(i,j)
            if m:
                macros.append(m)
                for y in range(m.y,m.z):
                    for x in range(m.x,m.u):
                        assert (x,y) not in occupied
                        occupied.add((x,y))
    free=[]
    row=0
    for s in range(R.V):
        assert len(free)==R.below(s)
        for r in range(R.U):
            if (r,s) not in occupied:
                f=sum(m.y<=s<m.z and m.u<=r for m in macros)%2
                g=sum(m.x<=r<m.u and m.z<=s for m in macros)%2
                free.append((a*r+f,b*s-g,a,b))
        row+=1
    assert len(free)==R.nv
    def expand(g):
        x,y,u,z,w,h=g
        for yy in range(y,z,h):
            for xx in range(x,u,w):
                yield xx,yy,w,h
    horizontal=[t for m in macros for t in expand(m.physical(a,b))]
    extra=[t for g in R.extra for t in expand(g)]
    tiles=horizontal+free+extra
    assert R.n==len(tiles) and R.nh==len(horizontal)
    events={}
    for i,(x,y,w,h) in enumerate(tiles):
        assert 0<=x<x+w<=R.W and 0<=y<y+h<=R.H and {w,h}=={a,b}
        events.setdefault(x,[]).append((1,i))
        events.setdefault(x+w,[]).append((0,i))
    active=set()
    xx=sorted(events)
    gaps=set()
    assert xx[0]==0 and xx[-1]==R.W
    for lo,hi in zip(xx,xx[1:]):
        for start,i in events[lo]:
            if start:
                active.add(i)
            else:
                active.remove(i)
        top=0
        for y,z in sorted((tiles[i][1],tiles[i][1]+tiles[i][3]) for i in active):
            if y!=top:
                assert y-top==hi-lo==1,(R.p,R.q,R.t,lo,hi,y,top)
                gaps.add((lo,top))
            top=z
        assert top==R.H
    assert len(gaps)==R.t
    assert all(x%a==0 and (y+1)%b==0 for x,y in gaps)
    assert {(-x)%b for x,y in gaps}==set(range(1,R.t+1))
    assert {y%a for x,y in gaps}==set(range(R.t))
    select=range(R.n) if dense else {0,R.nh-1,R.nh,R.nh+R.nv-1,R.n-1,*[rng.randrange(R.n) for i in range(14)]}
    for k in select:
        if 0<=k<R.n:
            tile=R.tile(k)
            assert tile==tiles[k],(R.p,R.q,R.a,R.t,k,tile,tiles[k])
            stats['literal tile selections']+=1
    stats['literal boards']+=1
    stats['literal tiles']+=R.n
    stats['vacancies']+=len(gaps)


def access(R):
    for k in {0,R.nh-1,R.nh,R.nh+R.nv-1,R.n-1,*[rng.randrange(R.n) for i in range(5)]}:
        if not 0<=k<R.n:
            continue
        x,y,w,h=R.tile(k)
        assert 0<=x<x+w<=R.W and 0<=y<y+h<=R.H and {w,h}=={R.a,R.b}
        if R.nh<=k<R.nh+R.nv:
            r,s=x//R.a,(y+1)//R.b
            assert (x-R.a*r,R.b*s-y) in ((0,0),(0,1),(1,0),(1,1))
            assert R.below(s)+R.before(r,s)==k-R.nh and R.before(r+1,s)==R.before(r,s)+1
            # Check the at most four potentially overlapping blocks directly.
            for j in R.near(s):
                for i in R.near(r,True):
                    m=R.macro(i,j)
                    if m:
                        l,d,u,z,_,_=m.physical(R.a,R.b)
                        assert x+w<=l or u<=x or y+h<=d or z<=y
        stats['large tile selections']+=1
    for flipped in (True,False):
        n=R.X if flipped else R.Y
        for j in {0,n-1,*[rng.randrange(n) for _ in range(5)]}:
            lines=R.lines(j,flipped)
            assert lines==tuple(R.raw_lines(j,flipped))
            for (c,_),(n0,x,y,dx,dy,w,h) in zip(R.line(j,flipped),lines):
                for k in {n0-1,rng.randrange(n0)}:
                    i=c.index(k)
                    m=R.macro(j,i) if flipped else R.macro(i,j)
                    assert (x+k*dx,y+k*dy)==((m.y,m.x) if flipped else (m.x,m.y))
                    stats['affine evaluations']+=1
    stats['large boards']+=1


def main():
    started=monotonic()
    for p,q,t in [(3,2,18),(1,1,6),(0,1,2),(7,0,9)]:
        try:
            Reader(t+3-t%2,t,p,q)
        except ValueError:
            stats["rejections"]+=1
        else:
            raise AssertionError((p,q,t))
    for p,q in product(range(4),repeat=2):
        for t in range(1,15):
            if t>=2 and (min(p,q)<1 or t//2>limit(p,q,t%2)):
                continue
            explicit(Reader(t+3-t%2,t,p,q),p+q<=3)
    print('Literal tests passed',dict(stats),flush=True)
    for p,q,t in [(3,3,28),(3,2,16),(2,3,17),(2,2,10),(2,2,13),(3,3,31)]:
        explicit(Reader(t+3-t%2,t,p,q),False)
    print('Larger literal tests passed',dict(stats),flush=True)
    for p,q in [(17,16),(22,21),(2**59+7,2**53+3),(2**179+1,2**125+1)]:
        for e,s in [(0,0),(1,1),(0,2),(1,3)]:
            deficit=int(not e and p%2 and q%2)+4*(q//3)+s
            r=limit(p,q,e)-deficit
            t=2*r+e
            a=t+3-e
            access(Reader(a,t,p,q) if s%2 else Reader(a,t,q,p))
        print('Large case passed',p.bit_length(),q.bit_length(),dict(stats),flush=True)
    print('PASS',dict(stats),'elapsed',round(monotonic()-started,2),flush=True)

if __name__=='__main__':
    main()
