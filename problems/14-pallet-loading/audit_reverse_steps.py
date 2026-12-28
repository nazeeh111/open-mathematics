"""Replay backward steps on small and rescaled original pallets.

This file expands bounded examples. Run with assertions enabled.
"""
from math import gcd
from collections import Counter

from cyclic import Grid
from audit_turns import check
from reverse_steps import find, verify


def table(p):
    """Assemble the complete tiling without the indexed reader."""
    a,b,s,t,J,K = p.a,p.b,p.s,p.t,p.J,p.K
    W,H = (J*a+s)*b,(K*a+t)*b
    e = s*t*b%a
    V = a-(H%a)+p.offset*a
    C = (V*s+e)//a
    w = gcd(V,C)
    q = next(j for j in range(1,a) if j*b%a==w)
    l = V//w
    r = C//w
    assert (r,l,w,q) == p.parameters()
    assert J>=r and r*b>=l*((s*b+a-1)//a)
    U = (a-q)*b
    out = []

    def box(x, y, X, Y, u, v):
        assert 0<=x<=X<=W and 0<=y<=Y<=H
        assert (X-x)%u == (Y-y)%v == 0
        if X>x and Y>y:
            c,f = (X-x)//u,(Y-y)//v
            if p.transpose:
                out.append(Grid(y,x,v,u,f,c))
            else:
                out.append(Grid(x,y,u,v,c,f))

    # Fill horizontal bands first. Extend the last one to the top of
    # the core. Then partition each side into its vertical stacks.
    steps = [i*r*b//l*a for i in range(l+1)]
    for i,x in enumerate(steps[:-1]):
        box(x,i*U,x+s*b,(i+1)*U+w,b,a)
    box(steps[-1],l*U,steps[-1]+s*b,l*U+a*b,b,a)
    waste = 0
    for i,(x,y) in enumerate(zip(steps,steps[1:]),1):
        box(x,i*U+w,y,(l+1)*U+w,a,b)
        box(x+s*b,0,y+s*b,i*U,a,b)
        assert y-x>=s*b
        waste += (y-x-s*b)*w
    box(0,(l+1)*U+w,steps[-1],l*U+a*b,b,a)
    box(0,l*U+a*b,steps[-1]+s*b,H,b,a)
    box(steps[-1]+s*b,0,W,H,a,b)
    assert waste == e*b == W*H-p.count*a*b
    return out


def compare(args, p):
    """Cross-check the complete set of individual tile positions."""
    n = p.count
    boxes = table(p)
    check(*args,n,boxes)
    pool = {(g.x+i*g.w, g.y+j*g.h, g.w, g.h)
            for g in boxes for i in range(g.columns) for j in range(g.rows)}
    assert len(pool) == n
    tiles = [p.tile_at(i) for i in range(n)]
    check(*args,n,tiles)
    for g in tiles:
        pool.remove((g.x,g.y,g.w,g.h))
    assert not pool


def audit():
    stats = Counter()
    for a in range(3,14):
        for b in range(a+1,2*a+2):
            if gcd(a,b)>1:
                continue
            h = pow(b,-1,a)
            for s in range(1,a):
                for t in range(1,a):
                    e = s*t*b%a
                    if not e:
                        continue
                    for off in range(3):
                        V = (off+1)*a-t*b%a
                        if (a-s*b%a)*V>e*b:
                            break
                        C = (V*s+e)//a
                        # Check every divisor in place of the maximal one.
                        data = []
                        for w in range(1,e+1):
                            if V%w or C%w:
                                continue
                            l = V//w
                            q = h*w%a
                            assert (a+l*(a-q))%a == t
                            data.append((C//w,1+l*(a-q)//a))
                        J,K = data[-1]
                        assert all(J<=j and K<=k for j,k in data)
                        stats["divisors"] += len(data)
                        W,H = (J*a+s)*b,(K*a+t)*b
                        p = find(W,H,a,b,off)
                        assert p and verify(W,H,a,b,p.count,p)
                        assert not verify(W,H,a,b,p.count+1,p)
                        assert (p.J,p.K,p.transpose)==(J,K,False)
                        assert p.count == W*H//(a*b)
                        boxes = table(p)
                        check(W,H,a,b,p.count,boxes)
                        stats["boards"] += 1
                        stats["boxes"] += len(boxes)
                        if s%h and t%h:
                            stats["neither residue divisible"] += 1
                        if off:
                            stats["positive offset"] += 1
    for A,B,a,b,i in ((992,1760,21,32,0),(720,432,13,24,0),
                      (42,42,5,6,1),(1344,1056,13,24,0)):
        for args in ((7*A+1,7*B+3,7*b,7*a),(7*B+2,7*A+4,7*a,7*b)):
            p = find(*args,i)
            assert p and verify(*args,p.count,p)
            compare(args,p)
            stats["tiles"] += p.count
            stats["layouts"] += 1
    for k in sorted(stats):
        print(k,stats[k])


if __name__ == "__main__":
    audit()
