"""Independent budget recurrence and geometric checks for corner-pairs.tex."""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

from chain_cuts import Reader, decode, verify
from corner_pairs import board, bounds, capacity
from test_corner_pairs import literal, expanded


@lru_cache(None)
def possible(i, j, p, q):
    """All sizes from the two budgets before the cutoff t <= a-2.

    In doubled units, each part uses one extra unit when odd and two
    times the corresponding state bit when even. No asymptotic estimates
    or formulas for the states are used in this recurrence.
    """
    options = []
    if i == j:
        options.append((1, 1, 0, 0, 1))
    for u in range(p):
        for v in range(q):
            for n in possible(i,1-j,u,v):
                x,y = (1,1) if n % 2 else (2*i,2*j)
                options.append((x + 2*(u+1), y, 0, 2*(v+1), n))
            for n in possible(1-i,j,u,v):
                x,y = (1,1) if n % 2 else (2*i,2*j)
                options.append((x, y + 2*(v+1), 2*(u+1), 0, n))

    P,Q = 2*p+1+i, 2*q+1+j
    done = {(0,0,0,0,0)}
    todo = list(done)
    while todo:
        x,y,l,r,z = todo.pop()
        for dx,dy,a,b,t in options:
            L,R = max(l,a),max(r,b)
            if x+dx+L > P or y+dy+R > Q:
                continue
            k = (x+dx, y+dy, L, R, z+t)
            if k not in done:
                done.add(k)
                todo.append(k)
    return frozenset(z for *_,z in done if z)


def budget_audit(counts):
    for i,j,p,q in product(range(2),range(2),range(8),range(8)):
        values = possible(i,j,p,q)
        s = max(values, default=0)
        k,N = p+1,q+1
        if i == j == 0:
            assert values == set(range(1, capacity(p,q)+1))
            counts['thresholds'] += 1
        elif i == j == 1:
            assert s <= max(2*min(k,N),1+p*q//2)
        else:
            if i:
                k,N = N,k
            assert 2*s <= k*N
            if k == 2:
                assert s <= 2*(N//2)
            if k == 3:
                assert s <= 2*(2*N//3)
            if k >= 4:
                assert 2*s <= k*(N-1)
            if k >= 5:
                assert 2*s <= (k-1)*(N-1)+2
        counts['budget states'] += 1
        counts['attainable sizes'] += len(values)


def opening_figure():
    args = 846,1439,13,15
    z = bounds(*args)
    r = Reader.from_bits(*args,z.bits)
    actual = set()
    for k in range(r.count):
        t = r.tile_at(k)
        actual.add((t.x,t.y,t.w,t.h))

    expected = set()
    def grid(x,y,W,H,vertical):
        a,b = (13,15) if vertical else (15,13)
        assert W % a == 0 and H % b == 0
        expected.update((X,Y,a,b) for X in range(x,x+W,a) for Y in range(y,y+H,b))

    grid(0,0,105,104,False)
    grid(0,104,104,1335,True)
    grid(105,0,104,105,True)
    grid(104,105,105,1274,False)
    grid(104,1379,637,60,True)
    grid(209,0,637,165,True)
    grid(741,165,105,1274,False)
    for x,y,W,H,vertical in (
        (0,0,480,104,False), (0,104,26,1110,True),
        (480,0,26,555,True), (26,555,480,104,False),
        (26,659,26,555,True), (506,0,26,1110,True), (52,1110,480,104,False)):
        grid(209+x,165+y,W,H,vertical)
    holes = {(104,104)}
    for X,Y in ((235,269),(261,824)):
        for j in range(5):
            grid(X+91*j,Y+90*j,90,91,False)
        for j in range(4):
            grid(X+91*j,Y+91+90*j,91,360-90*j,True)
            grid(X+90+91*j,Y,91,90+90*j,True)
            holes.add((X+90+91*j,Y+90+90*j))
    assert len(expected) == 6243
    assert expected == actual
    assert {(x%13,y%13) for x,y in holes} == {(0,j) for j in range(9)}
    assert {(x%15,y%15) for x,y in holes} == {(j,14) for j in range(6,15)}
    for x,y,w,h in expected:
        assert all(not(x<=X<x+w and y<=Y<y+h) for X,Y in holes)
    print("Opening figure", len(actual), "tile positions and", len(holes), "vacancies")


def board_audit(counts):
    for p,q in product(range(16), repeat=2):
        v = capacity(p,q)
        requests = set((1,max(1,v-1),v,v+1,v+2))
        if v>6:
            requests.update((3,v//2,v//2+1))
        for t in sorted(requests):
            a = max(5, t + 2 + int(t%2 == 0))
            W,H,a,b,n = board(a,t,p,q)
            assert W*H-n*a*b == t
            assert (W%a,H%a,W%b,H%b) == (1,t,b-t,b-1)
            assert p+1 == sum((W-r*a)%b==0 for r in range(W//a+1))
            assert q+1 == sum((H-r*a)%b==0 for r in range(H//a+1))
            z = bounds(W,H,a,b)
            assert z.upper == n-int(t>v)
            assert z.class_answer(n) == (t<=v)
            if t<=v or q>=1:
                assert z.lower == z.upper
            if not z.bits:
                continue
            nodes, transposed = decode(z.bits)
            assert transposed == (t>v and t%2 == 0) and len(nodes) <= 10
            assert verify(W,H,a,b,z.lower,z.bits)
            assert not verify(W,H,a,b,z.upper+1,z.bits)
            assert len(z.bits) < 48*sum(x.bit_length() for x in (W,H,a,b,n))
            if p%2 == q%2 == 0 and min(p,q)>=6 and t == v:
                assert expanded(nodes) == 1+min(p,q)//2+p*q//4
                counts["rigid"] += 1
            counts["words"] += 1
            counts["lower board"] += t>v
            if W*H <= 30000:
                occ = literal(W,H,a,b,z)
                assert len(occ) == z.lower*a*b
                counts["literal boards"] += 1
                counts["literal tiles"] += z.lower


def binary_audit(counts):
    rng = Random(5504)
    for bits in (35,125,561,1024):
        for _ in range(6):
            p,q = (2**bits+rng.randrange(150) for _ in range(2))
            t = capacity(p,q)+rng.choice((-13,-2,-1,0,1,2))
            a = t+2+int(t%2==0)
            W,H,a,b,n = board(a,t,p,q)
            g = 2**(bits//2)+1
            args = H*g+g-1, W*g, b*g, a*g
            z = bounds(*args)
            assert z.transpose
            assert z.lower == z.upper == n-int(t>capacity(p,q))
            assert verify(*args,z.lower,z.bits)
            r = Reader.from_bits(*args,z.bits)
            for j in (0,1,r.count-1,r.count//2,rng.randrange(r.count)):
                t0 = r.tile_at(j)
                assert (t0.w,t0.h) in (args[2:],args[2:][::-1])
                assert 0<=t0.x<=args[0]-t0.w
                assert 0<=t0.y<=args[1]-t0.h
                counts["index queries"] += 1
            counts["largest target bits"] = max(n.bit_length(), counts["largest target bits"])


if __name__ == "__main__":
    results = Counter()
    opening_figure()
    budget_audit(results)
    board_audit(results)
    binary_audit(results)
    print(dict(results))
