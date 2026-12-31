"""Independent physical sweeps and compressed index checks for half_reader.py."""
from collections import Counter
from itertools import product,combinations
from math import gcd
from random import Random
from half_reader import Optimum,Pallet,check_sides,limit
from diagonal_reader import Optimum as Old

stats=Counter()
rng=Random(9341761)


def expand(grid):
    x,y,u,z,w,h=grid
    assert x<u and y<z and (u-x)%w==(z-y)%h==0
    for j in range(y,z,h):
        for i in range(x,u,w):
            yield (i,j,w,h)


def physical(o,a,b,t):
    # Reconstruct every free anchor directly from its incident horizontal grids.
    R=o.reader
    macros=[R.macro(i,j) for j in range(R.Y) for i in range(R.X)]
    macros=[m for m in macros if m]
    horizontal=[t for m in macros for t in expand(m.physical(a,b))]
    assert len(horizontal)==R.nh
    M=[[0]*R.U for _ in range(R.V)]
    left=[[0]*(R.U+1) for _ in range(R.V)]
    below=[[0]*R.U for _ in range(R.V+1)]
    for m in macros:
        for j in range(m.y,m.z):
            left[j][m.u]^=1
            for i in range(m.x,m.u):
                assert not M[j][i]
                M[j][i]=1
        for i in range(m.x,m.u):
            below[m.z][i]^=1
    vertical=[]
    for j in range(R.V+1):
        for i in range(R.U+1):
            if j<R.V and i:
                left[j][i]^=left[j][i-1]
            if i<R.U and j:
                below[j][i]^=below[j-1][i]
            if j==R.V or i==R.U or M[j][i]:
                continue
            vertical.append((a*i+left[j][i],b*j-below[j][i],a,b))
    assert all(row[-1] for row in left) and all(below[-1])
    assert len(vertical)==R.nv
    extra=[t for g in R.extra for t in expand(g)]
    tiles=horizontal+vertical+extra
    assert len(tiles)==o.n
    events={}
    for k,(x,y,w,h) in enumerate(tiles):
        assert {w,h}=={a,b}
        assert 0<=x<x+w<=o.W and 0<=y<y+h<=o.H
        events.setdefault(x,[]).append((1,k))
        events.setdefault(x+w,[]).append((0,k))
    cuts=sorted(events)
    assert (cuts[0],cuts[-1])==(0,o.W)
    live=set()
    holes=set()
    for l,r in zip(cuts,cuts[1:]):
        for start,k in events[l]:
            if start:live.add(k)
            else:live.remove(k)
        top=0
        for y,z in sorted((tiles[k][1],tiles[k][1]+tiles[k][3]) for k in live):
            if y!=top:
                assert (r-l,y-top)==(1,1),(o.W,o.H,l,r,y,top)
                holes.add((l,top))
            top=z
        assert top==o.H
    assert len(holes)==t
    assert {(x%a,y%a) for x,y in holes}=={(0,j) for j in range(t)}
    assert {((-x)%b,(-y)%b) for x,y in holes}=={(j,1) for j in range(1,t+1)}
    return tiles,holes


def grid_audit(o,a,b,t):
    g=o.grids
    assert len(g)<=12
    assert o.W*o.H-o.n*a*b==a*b+t
    for x,y,u,z,w,h in g:
        assert 0<=x<u<=o.W and 0<=y<z<=o.H and {w,h}=={a,b}
        assert (u-x)%w==(z-y)%h==0
    for l,r in combinations(g,2):
        assert l[2]<=r[0] or r[2]<=l[0] or l[3]<=r[1] or r[3]<=l[1]
    n=0
    for x,y,u,z,w,h in g:
        assert o.tile(n)==(x,y,w,h)
        n+=(u-x)*(z-y)//(w*h)
        assert o.tile(n-1)==(u-w,z-h,w,h)
    assert n==o.n


def audit(a,b,t,p,q,alltiles=False):
    U,Z,E,D=check_sides(a,b,t)
    o=Optimum(a,b,t,p,q)
    assert (o.W%a,o.H%a,o.W%b,o.H%b)==(1,t,b-t,b-1)
    assert sum((o.W-u*b)%a==0 for u in range(1+o.W//b))==p+1
    assert sum((o.H-u*a)%b==0 for u in range(1+o.H//a))==q+1
    assert o.W*o.H//(a*b)-o.n==int(not o.area)
    if o.area:
        tiles,holes=physical(o,a,b,t)
        R=o.reader
        queries=range(o.n) if alltiles else {0,o.n-1,R.nh-1,R.nh,R.nh+R.nv-1,rng.randrange(o.n)}
        for k in queries:
            if 0<=k<o.n:
                assert o.tile(k)==tiles[k],(a,b,t,p,q,k)
                stats['literal lookups']+=1
        stats['literal tiles']+=len(tiles)
        stats['holes']+=len(holes)
        stats['literal boards']+=1
        if (t+1)*E>=a or (t+1)*D>=b:
            stats['broad seams']+=1
    else:
        grid_audit(o,a,b,t)
        stats['shortfall examples']+=1
    scale=rng.choice([1,11,2**97+7])
    u,v=scale*o.W+scale//2,scale*o.H+scale-1
    l=Pallet(v,u,b*scale,a*scale)
    assert l.capacity==o.n and l.fits(o.n) and not l.fits(o.n+1)
    x,y,w,h=l.tile(o.n-1)
    assert 0<=x<=v-w and 0<=y<=u-h and {w,h}=={a*scale,b*scale}
    stats['normalizations']+=1


def main():
    for args in [(13,31,4,1,1),(7,16,4,0,0),(16,9,6,1,1),
                 (16,9,7,1,1),(32,17,12,2,2),(17,12,5,2,2),
                 (13,15,10,2,2),(64,33,28,3,3),(11,8,2,1,1)]:
        audit(*args,alltiles=args==(11,8,2,1,1))
    print('Worked examples',stats,flush=True)
    for a,b in product(range(3,20),repeat=2):
        if gcd(a,b)>1:continue
        for t in range(1,min(a,b)-1):
            try:check_sides(a,b,t)
            except ValueError:continue
            for p,q in ((0,0),(0,2),(2,0),(1,1),(1,2),(2,1)):
                o=Optimum(a,b,t,p,q)
                if not o.area:
                    grid_audit(o,a,b,t)
                    stats['shortfall grid sweeps']+=1
                elif rng.randrange(16)==0:
                    audit(a,b,t,p,q)
    print('Small cases',stats,flush=True)
    for p,q in [(12,9),(2**43+1,2**24),(2**128+3,2**103+1)]:
        for e in (0,1):
            t=2*(limit(p,q,e)-4*(q//4)-1)+e
            b=t+3-(t%2)
            a=2*b-2
            if e:p,q=q,p
            o=Optimum(a,b,t,p,q)
            R=o.reader
            for k in {0,R.nh-1,R.nh,o.n-1,rng.randrange(o.n)}:
                if k>=o.n:continue
                x,y,w,h=o.tile(k)
                assert 0<=x<=o.W-w and 0<=y<=o.H-h and {w,h}=={a,b}
                if R.nh<=k<R.nh+R.nv:
                    i,j=x//a,(y+1)//b
                    assert R.below(j)+R.before(i,j)==k-R.nh
                    assert R.before(i+1,j)==R.before(i,j)+1
                    for v in R.near(j):
                        for u in R.near(i,True):
                            m=R.macro(u,v)
                            if m:
                                l,d,r,z,_,_=m.physical(a,b)
                                assert r<=x or x+w<=l or z<=y or y+h<=d
                stats['huge selections']+=1
            for flip in (False,True):
                dim=R.X if flip else R.Y
                for j in (0,dim-1,rng.randrange(dim)):
                    assert R.lines(j,flip)==tuple(R.raw_lines(j,flip))
            stats['huge boards']+=1
    for a,t,p,q in [(5,2,0,0),(7,5,1,1),(13,10,2,2),(31,28,3,3),(15,12,2,3)]:
        old,new=Old(a,t,p,q),Optimum(a,a+2,t,p,q)
        assert old.n==new.n
        if new.area:
            for k in {0,old.n-1,rng.randrange(old.n)}:
                assert old.tile(k)==new.tile(k)
                stats['old reader matches']+=1
    print('PASS',stats,flush=True)


if __name__=='__main__':
    main()
