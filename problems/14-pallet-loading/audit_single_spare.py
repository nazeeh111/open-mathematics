"""Finite checks for single-spare.tex using a complete transfer relation.

At each cut skip continuing rows and independently refill each remaining
gap with all possible height compositions. Bits track which starting
shuffles reach each full stack. No delay, marker or rank-clock formulas
are used for that search. Compare the resulting relation with the
criterion and exercise the independent constructor on selected witnesses.
"""
from criterion import Checks
from single_spare import solve, accepts, rows, word, spans as compact
from collections import Counter, defaultdict
from itertools import product
from random import Random
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def perm(A, B):
    if not A:
        yield B
    elif not B:
        yield A
    else:
        for t in perm(A[1:], B):
            yield (A[0],) + t
        for t in perm(A, B[1:]):
            yield (B[0],) + t


@lru_cache(200000)
def refill(a, b, height, x):
    if height == 0:
        return ((),)
    out = []
    for h, code in ((a, x % b), (b, ~(x % a))):
        if height >= h:
            out.extend((code,)+s for s in refill(a, b, height-h, x))
    return tuple(out)


@lru_cache(100000)
def successors(a, b, x, stack):
    answers = [()]
    height = 0
    for code in stack + (None,):
        if code in (x % b, ~(x % a)):
            height += a if code >= 0 else b
        else:
            if height:
                choices = refill(a, b, height, x)
                answers = [p+q for p in answers for q in choices]
                height = 0
            if code is not None:
                answers = [p+(code,) for p in answers]
    return answers


def fixtures():
    # The two copies overlap in time, as in Figure 1.
    args = 3, 4, (0,), (1, 2), (0, 1), (1, 1), 12
    order = (2,), (0,)
    assert accepts(*args, *order)
    text = rows(*args, *order)
    assert list(map(tuple, text[::4])) == [
        (-2,0,0,0,0,-3,0), (0,-2,0,0,0,-3,0), (0,-2,0,0,0,0,-3)]
    # Fixed ranks cannot in general be existentially eliminated from 2-CNF.
    a,b,A,B,D = 3,4,(0,2),(1,0),14
    good = [((0,1),(1,2),(0,0),(0,0)),
            ((0,0),(1,1),(0,0),(2,1)),
            ((0,0),(0,2),(2,1),(1,0))]
    for L,R,X,Y in good:
        assert rows(a,b,A,B,X,Y,D,L,R) is not None
    for p,q,r,s in product(range(3),repeat=4):
        assert not accepts(a,b,A,B,(p,q),(r,s),D,(0,0),(1,2))
    # A large value on every axis, without expanding the column words.
    large = (1 << 4096) + 1
    a,b = large, large+2
    D = a*b*large
    instance = a,b,(0,),(1,2),(0,1),(1,1),D
    L,R=solve(*instance)
    assert accepts(*instance,L,R)
    for problem,l,r in [
        (instance,L,R),
        ((a,b,(0,),(3,1,3),(0,2),(1,1),D),(3,),(0,)),
    ]:
        spans=compact(*problem,l,r)
        assert spans and spans[0].lo==0 and spans[-1].hi==D
        assert all(v.hi==w.lo for v,w in zip(spans,spans[1:]))
    print("PASS opening figure, forgotten ranks and large integer inputs", flush=True)


def interleavings(A,B):
    def ranks(w):
        z=[]
        q=0
        for r in w:
            if r<0:q+=1
            else:z.append(q)
        return tuple(z)
    return {ranks(s):s for s in perm(A,B)}

def board(A,B,u,v):
    """All core shuffles with a map of prefix rank pairs."""
    W=interleavings(A,B)
    order=list(W)
    bits=tuple(tuple(sum(1<<n for n,L in enumerate(order) if L[i]>j)
                     for j in range(v)) for i in range(u))
    allowed=defaultdict(int)
    for k,L in enumerate(order):
        w=W[L]
        assert len(w)==u+v
        i=j=0
        allowed[0,0]|=1<<k
        for x in w:
            if x<0:j+=1
            else:i+=1
            allowed[i,j]|=1<<k
    return [W[L] for L in order],order,bits,allowed

def gates(a,b,W,D):
    """Every packed column must have one run of b incoming A letters here.

    The channel gap at the external face can always be filled by these
    dummy letters. They all renew at the terminal cut D.
    """
    result=defaultdict(list)
    for k,w in enumerate(W):
        p=q=0
        for t in range(len(w)+1):
            result[p,q].append((k,w[:t]+(D%b,)*b+w[t:]))
            if t<len(w):
                if w[t]<0:q+=1
                else:p+=1
    return result

def run(a,b,A,B,X,tmax=None):
    u,v=len(A),len(B)
    if tmax is None:tmax=2*a*b
    W,order,mask,valid=board(A,tuple(~x for x in B),u,v)
    start=gates(a,b,W,0)
    d={w:1<<n for n,w in start[X]}
    C=Counter()
    for t in range(tmax+1):
        e=defaultdict(int)
        for s,bits in d.items():
            for z in successors(a,b,t%(a*b),s):
                e[z]|=bits
        d=e

        for Y,items in gates(a,b,W,t).items():
            pred=Checks(a,b,A,B,X,Y,t)
            start=valid[X] if pred.ok else 0
            end=valid[Y]
            for side,i,j,req in pred.unary:
                f=mask[i][j] if req else ~mask[i][j]
                if side:end&=f
                else:start&=f
            C['relations']+=1
            possible=any(d.get(w,0) for _,w in items)
            found=solve(a,b,A,B,X,Y,t)
            assert (found is not None)==possible
            if possible:
                L,R=found
                selected=next(w for k,w in items if order[k]==R)
                assert d[selected]&(1<<order.index(L))
                if C['relations']%43==1:
                    passage=rows(a,b,A,B,X,Y,t,L,R)
                    assert passage is not None
                    spans=compact(a,b,A,B,X,Y,t,L,R)
                    expanded=[]
                    for h in spans:
                        assert len(expanded)==h.lo
                        row=h.bottom+(h.label,)*h.copies+h.top
                        expanded.extend([row]*(h.hi-h.lo))
                    assert expanded==list(map(tuple,passage))
                    C["column witnesses"]+=1
            for k,w in items:
                exact=d.get(w,0)
                expected=start if end&(1<<k) else 0
                for i,j,m,n,req in pred.pairs:
                    if (order[k][m]>n)!=req:
                        expected&=~mask[i][j] if req else mask[i][j]
                C["positive"]+=exact.bit_count()
                C["endpoints"]+=valid[X].bit_count()
                if exact!=expected:
                    bit=1<<((exact^expected).bit_length()-1)
                    L,R=order[bit.bit_length()-1],order[k]
                    assert pred.test(L,R)==bool(expected&bit)
                    raise ArithmeticError((a,b,A,B,X,Y,t,L,R,bool(exact&bit),pred.ok,pred.unary,pred.pairs))
    return C

def sample(a,b,N,maximal=False):
    T=Counter()
    for _ in range(N):
        u,v=(b-1,a-1) if maximal else (rng.randrange(b),rng.randrange(a))
        A=tuple(rng.randrange(b) for j in range(u))
        B=tuple(rng.randrange(a) for j in range(v))
        X=(rng.randrange(u+1),rng.randrange(v+1))
        T+=run(a,b,A,B,X)
    print('PASS',a,b,N,'maximal',maximal,dict(T),flush=True)
    return T

if __name__=='__main__':
    fixtures()
    rng=Random(394)
    total=Counter()
    # B moves down across the marker between two untouched pieces.
    a,b,A,B,X,Y,D,L,R=4,5,(0,),(3,1,3),(0,2),(1,1),30,(3,),(0,)
    z=Checks(a,b,A,B,X,Y,D)
    assert z.test(L,R)
    total+=run(a,b,A,B,X,D)
    # Enumerate all possible core phase lists and normalized port ranks.
    C=Counter()
    for u,v in product(range(3),range(2)):
        for A in product(range(3),repeat=u):
            for B in product(range(2),repeat=v):
                for X in product(range(u+1),range(v+1)):
                    C+=run(2,3,A,B,X,18)
    print("PASS all 2 by 3 through 3 periods",dict(C),flush=True)
    total+=C
    for a,b,n in [(2,5,25),(3,4,35),(3,5,18),(4,5,8)]:
        total+=sample(a,b,n)
    for a,b,n in [(3,4,20),(3,5,12),(4,5,4)]:
        total+=sample(a,b,n,True)
    assert total["relations"]==43847 and total["endpoints"]==1307471
    assert total["positive"]==468016
    print("ALL",total,flush=True)
