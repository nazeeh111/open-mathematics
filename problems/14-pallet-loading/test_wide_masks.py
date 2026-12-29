"""Checks by a direct strip automaton, an independent geometric sweep and exact words."""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

import wide_masks as wm


@lru_cache(None)
def transitions(allowed, state, a,b):
    """Reserve one remaining length for every occupied unit row."""
    if any(r and not (allowed>>i)&1 for i,r in enumerate(state)):
        return ()
    out = set()

    def fill(t):
        for i,r in enumerate(t):
            if r or not (allowed>>i)&1:
                continue
            for w,h in {(a,b),(b,a)}:
                if allowed>>i & ((1<<h)-1) == (1<<h)-1 and not any(t[i:i+h]):
                    fill(t[:i]+(w,)*h+t[i+h:])
            return
        out.add(tuple(max(0,q-1) for q in t))
    fill(state)
    return tuple(sorted(out))


@lru_cache(None)
def advance(a,b,allowed,frontier,width):
    seen = {}
    i = 0
    while i<width:
        if frontier in seen:
            length = i-seen[frontier]
            skip = (width-i)//length*length
            if skip:
                i += skip
                continue
        seen[frontier] = i
        frontier = frozenset(n for t in frontier for n in transitions(allowed,t,a,b))
        i += 1
    return frontier


def literal(mask,a,b):
    ymin = min([0]+[l for col in mask.columns for l,r in col])
    ymax = max([0]+[r for col in mask.columns for l,r in col])
    empty = (0,)*(ymax-ymin)
    frontier = frozenset((empty,))
    for l,r,col in zip(mask.xs,mask.xs[1:],mask.columns):
        allowed = sum(((1<<(v-u))-1)<<(u-ymin) for u,v in col)
        frontier = advance(a,b,allowed,frontier,r-l)
    return empty in frontier


def sweep(M,a,b,grids):
    """Check tile dimensions and reconstruct all vertical sections."""
    xs = set(M.xs)
    for x,y,W,H,w,h in grids:
        assert (w,h) in ((a,b),(b,a)) and W>0 and H>0 and W%w==H%h==0
        xs.update((x,x+W))
    for z in sorted(xs):
        observed = []
        for y,t in sorted((y,y+H) for x,y,W,H,w,h in grids if x<=z<x+W):
            if observed and observed[-1][1]==y:
                y = observed.pop()[0]
            observed.append((y,t))
        goal = next((col for x,r,col in zip(M.xs,M.xs[1:],M.columns) if x<=z<r),())
        assert tuple(observed)==goal,(z,observed,goal,M,a,b,grids)


def make(widths,columns):
    xs = [0]
    for d in widths:
        xs.append(xs[-1]+d)
    return wm.Mask(tuple(xs),tuple(columns))


stats = Counter()
rng = Random(29851)


def check(M,a,b,kind):
    S,limit,ranks = wm.parameters(M,a,b)
    if any(r>1 for r in ranks):
        return
    assert all(r-l>=limit for l,r in zip(M.xs,M.xs[1:]))
    ans = wm.solve(M,a,b)
    truth = literal(M,a,b)
    assert (ans is not None)==truth,(M,a,b,truth)
    group = f"{kind} h={max(ranks,default=0)}"
    stats[group] += 1
    stats[group+" feasible"] += truth
    if truth:
        sweep(M,a,b,ans)
        stats["largest plan"] = max(stats["largest plan"],len(ans))
        if ans:
            assert not wm.verify(M,a,b,ans[:-1])
            assert not wm.verify(M,a,b,ans+ans[:1])
    elif M.area%(a*b)==0:
        stats["no despite area"] += 1
    if max(ranks,default=0)==1 and M.area%(a*b)==0:
        gg = wm._Graph(M)
        for component in gg.components:
            if not component[2]:
                continue
            n = sum(bool(wm._Projection(gg,component,u,v).U)
                    for u,v in ((a,b),(b,a)))
            stats[f"nontrivial cycle words {n}"] += 1
            stats[f"nontrivial cycle words {n} feasible"] += truth


def trials():
    for a,b,H in ((2,3,9),(3,2,9),(1,3,7),(2,5,10),(3,4,10)):
        p = a*b
        L = 20000*p
        heights = {a*i+b*j for i,j in product(range(1+H),repeat=2) if 0<a*i+b*j<=H}
        borders = tuple((x,y) for x,y in product(sorted(heights),repeat=2) if x+y<H)
        if not borders:
            continue
        for n in range(280 if a*b<10 else 100):
            w = rng.randrange(1,5)
            C = [((0,H),)]
            for _ in range(w):
                i,j = rng.choice(borders)
                C.append(((0,i),(H-j,H)))
            C.append(((0,H),))
            D = [L+rng.randrange(p) for _ in C]
            if n%8==0:
                D = [L]*len(C)
            for t in range(p):
                M = make(D,C)
                if M.area%p==0:
                    break
                r = rng.randrange(len(D))
                D[r] = L+(D[r]+1)%p
            check(M,a,b,"cycle")
        for n in range(180):
            C = []
            for j in range(rng.randrange(2,6)):
                size = rng.choice(sorted(heights))
                dy = rng.randrange(H-size+1)
                C.append(((dy,dy+size),))
            D = [L+rng.randrange(p) for _ in C]
            if n%5==0:
                D = [L]*len(C)
            for t in range(p):
                M = make(D,C)
                if M.area%p==0:
                    break
                r = rng.randrange(len(D))
                D[r] = L+(D[r]+1)%p
            check(M,a,b,"tree")
        print("through",a,b,H,dict(stats),flush=True)


def exact_small():
    # All three width residues of two rectangular and two bent openings.
    for middle in [(((0,2),(5,9)),), (((0,3),(6,9)),),
                   (((0,2),(5,9)),((0,3),(6,9))),
                   (((0,4),(7,9)),((0,3),(6,9)))]:
        C = (((0,9),),)+middle+(((0,9),),)
        for T in product(range(6),repeat=len(C)):
            M = make([120000+t for t in T],C)
            check(M,2,3,"exhaustive")
        print("all residues",middle,dict(stats),flush=True)


def huge():
    a,b = 2**521+7,2**521+8
    p = a*b
    L = p*2**1024
    for u,v in ((a,b),(b,a)):
        for C in [(((0,3*p),),((0,p),(2*p,3*p)),((0,3*p),)),
                  (((0,3*p),),((0,p),(2*p,3*p)),((0,2*p),)),
                  (((0,3*p),),((0,p),(2*p,3*p)),((0,2*p),),((p,3*p),))]:
            M = make([L]*len(C),C)
            P = wm.solve(M,u,v)
            assert P
            sweep(M,u,v,P)
            stats["huge exact"] += 1
    # Both projections of this unit hole are nontrivial.
    M = make((L,L+1,L),(((0,2*L+1),),((0,L),(L+1,2*L+1)),((0,2*L+1),)))
    P = wm.solve(M,a,b)
    assert P
    sweep(M,a,b,P)
    stats["huge exact"] += 1
    # The shifted hole violates parity for 2 by 3 tiles.
    T = 6*2**1700
    M = make((T+1,T+1,T-1),(((0,2*T+1),),((0,T),(T+1,2*T+1)),((0,2*T+1),)))
    assert wm.solve(M,2,3) is None
    stats["huge no"] += 1


def pairs():
    for a,b in ((2,3),(1,4),(5,3),(2**60+1,2**60+3)):
        p = a*b
        for _ in range(100):
            states = [[],[]]
            # Equal per-type lists and differing interleavings.
            A,B = [],[]
            for index in range(rng.randrange(1,10)):
                m = rng.choice((a,b))
                (B if m==a else A).append((int(m==a),rng.randrange(m),rng.randrange(1,10*p)))
            for z in range(2):
                L,R = A[:],B[:]
                while L or R:
                    states[z].append((R if not L or (R and rng.randrange(2)) else L).pop())
            P,Q = map(tuple,states)
            W = (4*len(P)+5)*p
            G = wm._connect(0,W,0,a,b,P,Q)
            # Add the abutting initial tiles manually where they enter from the left.
            y = 0
            start = []
            for kind,r,n in P:
                w,h = (a,b) if kind else (b,a)
                if r:
                    start.append((r-w,y,w,n*h,w,h))
                y += n*h
            H = y
            allgrids = G+tuple(start)
            events = sorted({0,W}|{v for x,y,w,h,s,t in allgrids for v in (x,x+w) if 0<v<W})
            for z in events[:-1]:
                level = 0
                for low,high in sorted((y,y+h) for x,y,w,h,s,t in allgrids if x<=z<x+w):
                    assert low==level
                    level = high
                assert level==H
            for j,word in ((0,P),(W-1,Q)):
                observed = []
                for y,x,H,w,h in sorted((y,x,H,w,h) for x,y,C,H,w,h in allgrids if x<=j<x+C):
                    assert H%h==0 and (w,h) in ((a,b),(b,a))
                    observed.append((int(w==a),x%w,H//h))

                def runs(steps):
                    out = []
                    for kind,phase,count in steps:
                        if out and out[-1][:2]==(kind,phase):
                            count += out.pop()[2]
                        out.append((kind,phase,count))
                    return out
                assert runs(word)==runs(observed)
            stats["channel replays"] += 1


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    pairs()
    huge()
    print("independent",dict(stats),flush=True)
    trials()
    exact_small()
    print("passed",dict(stats),flush=True)
