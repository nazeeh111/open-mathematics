"""Literal layouts, original inputs and independently computed level walks."""

from collections import Counter
from itertools import chain, product
from random import Random

from corner_pairs import board, bounds
from corner_pass import sweep, check, decide, ordinary_width
from cyclic import verify_grids


def placement(c):
    for a in range(5,36,2):
        for t in range(2,a-1):
            u=ordinary_width(t)
            for l in sorted({t//2,t//2+2,u}):
                for p,q in sorted({(l,1),(l,3),(1,l),(3,l)}):
                    A,B,a,b,n=board(a,t,p,q)
                    z=sweep(A,B,a,b)
                    plans=[z._batch(j) for j in range(z.batches)]
                    gs=tuple(chain.from_iterable(plans))+z._extension()
                    assert verify_grids(A,B,a,b,n,gs)
                    assert sum(g.columns*g.rows for g in gs)==n
                    assert check(A,B,a,b,n,z)
                    assert decide(A,B,a,b,n) is True
                    k=0
                    for j,ps in enumerate(plans):
                        assert z._prefix(j)==k
                        for g in ps:
                            if a<=9 and q==1 or (k%7==0 and a<=21):
                                for h in (0,g.columns*g.rows-1):
                                    row,col=divmod(h,g.columns)
                                    tile=z.tile_at(k+h)
                                    assert tile.x==g.x+col*g.w and tile.y==g.y+row*g.h
                                    c["random access"]+=1
                            k+=g.columns*g.rows
                    assert z._prefix(z.batches)==k
                    c["grids"]+=len(gs)
                    c["boards"]+=1
                    c["dual"]+=z.dual
                    c["separations"]+=n>bounds(A,B,a,b).upper
                    if a<=9 and q==1:
                        # Check every cell against the two required residue tables.
                        cells=set(chain.from_iterable(
                            product(range(g.x,g.x+g.w*g.columns),range(g.y,g.y+g.h*g.rows))
                            for g in gs))
                        holes={(x,y) for x in range(A) for y in range(B) if (x,y) not in cells}
                        assert len(holes)==t
                        assert {(x%a,y%a) for x,y in holes}=={(0,i) for i in range(t)}
                        assert {(x%b,y%b) for x,y in holes}=={(j,b-1) for j in range(b-t,b)}
                        c["cell boards"]+=1
                        c["cell tiles"]+=n


def walks(c):
    rng=Random(550415)
    for a,q in product(range(5,22,2),range(5)):
        b=a+2
        for t in range(2,a-1):
            _,H,_,_,_=board(a,t,1,q)
            sums={i*a+j*b for i in range(1+H//a) for j in range(1+H//b)
                  if i*a+j*b<=H}
            opts=[]
            for i in range(t):
                opts.append([y for y in range(i,H,a) if y%b==b-1
                             and y in sums and H-y-1 in sums])
            if not q:
                assert not all(opts)
                c["empty supports"]+=1
                continue
            m=(a+1)//2
            C=(m+1)*a
            M=2*q-1+t%2
            levels=[]
            for j in range(M+1):
                base=(j//2)*a+(j%2)*m
                end=base+t//2-1+(t%2 if j%2==0 else 0)
                levels.append((C+b*base,C+b*end))
            for i,values in enumerate(opts):
                expected=[levels[j][0]+(i//2)*b for j in range(i%2,M+1,2)]
                assert values==expected
                c["supported classes"]+=1
            for _ in range(4):
                path=[rng.choice(v) for v in opts]
                downs=0
                caps=[]
                for k in range(M):
                    y=levels[k][1]+1
                    assert 0<y<levels[k+1][0] and y not in path
                    before={x for x in path if x<=y}
                    D=[int(i==0)+int(path[i-1] in before)-int(path[i] in before)
                       for i in range(t)]
                    D[0]-=int(path[-1] in before)
                    D += [int(path[-1] in before)]
                    z=sum(1 for x,w in zip(path,path[1:]) if x>y>w)
                    assert D.count(-1)==z and D.count(1)==z+1
                    assert sum((m*d)%a for d in D)==m+a*z
                    downs+=z
                    caps.append(z)
                assert t-1<=2*downs+M and t-1<=(2*max(caps)+1)*M
                c["drawn walks"]+=1


def boundaries(c):
    for r in list(range(1,22))+[2**305+19,2**306]:
        a=2*r+3
        for t in (2*r,2*r+1):
            u=ordinary_width(t)
            assert r <= (1+t%2)*u+u%2
            assert r > (1+t%2)*(u-1)+(u-1)%2
            for p in {0,1,u-1,u,u+1,max(0,u-2)}:
                v=board(a,t,p,1)
                z=bounds(*v[:4])
                assert z.upper==z.lower
                assert decide(*v)==(p>=u)
                assert decide(*v[:4],v[-1]-1)
                c["boundaries"]+=1
                c["largest target bits"]=max(c["largest target bits"],v[-1].bit_length())


if __name__=='__main__':
    out=Counter()
    placement(out)
    print(dict(out))
    walks(out)
    boundaries(out)
    print(dict(out))
