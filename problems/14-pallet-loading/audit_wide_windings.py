"""Independent arithmetic, geometric and large checks for wide_windings.py."""
from collections import Counter
from dataclasses import replace
from math import gcd
from random import Random
from unittest.mock import patch

import wide_windings as w
from cyclic import verify_grids


def original(A, B, u, v, plan, *, expand=False):
    """Restore a schedule and check all extents and optionally all tile cells."""
    g = gcd(u, v)
    boards, count = [], 0
    masks = [0]*B if expand else None
    for i in range(plan.slots):
        rect = plan.grid_at(i)
        if rect is None:
            continue
        left, bottom, x, y, c, r = (g*rect.x, g*rect.y, g*rect.w, g*rect.h,
                                    rect.columns, rect.rows)
        assert {x, y} == {u, v} and c > 0 and r > 0
        right, top = left+x*c, bottom+y*r
        assert 0 <= left < right <= A and 0 <= bottom < top <= B
        for l, d, R, U in boards:
            assert left >= R or right <= l or bottom >= U or top <= d
        boards.append((left, bottom, right, top))
        count += c*r
        if expand:
            for start in range(left, right, x):
                bits = ((1 << x)-1) << start
                for base in range(bottom, top, y):
                    for row in range(base, base+y):
                        assert not masks[row] & bits
                        masks[row] |= bits
    if expand:
        assert sum(z.bit_count() for z in masks) == count*u*v
    assert count == plan.lower
    return len(boards)



def build(z,beta,h,q,L,tau,gamma,x,kappa,T,minimum):
    a=z*L+tau
    b=kappa*a+L
    m=h*z+q
    H=(beta+m)*b-q*L+h*tau
    D=gamma*a+(T-1)*L+x
    g=gcd(H,a)
    e=(m+beta)*D+T*h*tau
    if e%g: return None
    Q=minimum+(e//g*pow(H//g,-1,a//g)-minimum)%(a//g)
    return Q*b-D,H,a,b


def direct_chain(p):
    a,b,x,y,gamma = p.a,p.b,p.x,p.y,p.gamma
    k,T = b//a,p.T
    c = p.z-p.beta
    H = p.beta*(b-p.L)
    small = c//p.beta
    places = [(turn*p.L+d*a, turn*b-turn*p.L-d*a)
              for turn in range(1,T) for d in range(gamma+1)]
    places.sort(reverse=True)
    groups, ends, length = [], 0, p.h
    while length:
        used = places[:length]
        prev, right = p.D+y, 0
        for lag, left in used:
            groups.extend([(H, left, right, lag+y-prev)]*small)
            right = T*b-p.D-y-left
            groups.append((H+a, left, right, y))
            prev = lag
        groups.extend([(H, 0, right, y-prev)]*small)
        ends += c
        length -= len(used)
    groups[:0] = [(H, 0, 0, -p.D)]*((p.q-ends)//p.beta)
    assert len(groups) == p._M
    lower, prev, phase = 0, (T-1)*b, 0
    n = 0
    for i,(height, left, right, shift) in enumerate(groups):
        # Compute the incoming cut directly by the two congruences.
        # The first representative chosen by the proof can exceed the earliest
        # feasible cut, so check alignment and ordering separately.
        base, actual, l, r, pos, dx = p._chain_cut(i)
        assert (base,actual,l,r,dx) == (lower,height,left,right,shift)
        assert pos+min(0,dx) >= prev
        assert (pos-left)%b == 0 and (pos+dx-phase)%a == 0
        assert (p.W-pos-dx-right)%b == 0
        n += (-dx*pow(b,-1,a)) % a
        assert pos == n*b+left
        lower += height
        prev = pos+max(0, dx)
        phase = pos
    assert lower+p.beta*b == p.H
    trim = (p.W-phase)%a
    assert (p.target+p.beta*trim-p.excess)%a == 0
    assert prev <= p.W-(T-1)*b
    assert n+p.w == p.threshold


def direct_repair(p):
    """Check each swap against row and band phases propagated by hand."""
    K, a, b = p.b//p.a, p.a, p.b
    u = (p.h*(p.z*K+1))//(K+1)
    n = p.q+u
    phase = [0]*p.beta
    total = [p.q*p.D-(p.beta-1)*(p.W % a)]+[p.W % a]*(p.beta-1)
    for i in range(n):
        row = 0 if i < p.q else p.T*b-p.D-p.y
        remain = p.D
        for j in range(p.beta):
            if i < p.q:
                delta = -min(remain, total[j])
                remain += delta
                total[j] += delta
            else:
                delta = 0 if j else p.y
            cut, end = p._cut(i, j)
            assert 0 <= cut <= p.W and 0 <= end <= p.W
            assert (cut-row) % b == 0 and (end-phase[j]) % a == 0
            assert end-cut == delta
            row, phase[j] = end, cut
        assert (row-p.W) % b == 0
    assert all(v == 0 for v in total)
    assert all((p.W-q) % a == 0 for q in phase[1:])
    assert (p.W-phase[0]+p.y*(p.h*p.z-u)+p.target-p.excess) % a == 0



def examples():
    rows = ((1567,386,19,44,723), (151958,4117,64,277,35289), (265251,3861,64,277,57768))
    counts = Counter()
    for W,H,a,b,N in rows:
        for g in (1, 3, 635):
            for flip in (True, False):
                for swap in (True, False):
                    u,v = (b,a) if swap else (a,b)
                    x,y = (H,W) if flip else (W,H)
                    args = x*g+g//2, y*g+g-1, g*u, g*v
                    p = w.bounds(*args)
                    assert p and p.upper == p.lower == N
                    assert w.decide(*args,N) and w.decide(*args,N+1) is False
                    assert w.verify(*args,N,p) and not w.verify(*args,N+1,p)
                    for bad in (None,object.__new__(w.Layout),replace(p,T=2),
                                replace(p,transpose=0),replace(p,W=p.W+1)):
                        assert not w.verify(*args,N,bad)
                    counts["grids"] += original(*args,p)
                    counts["boards"] += 1
                    if g==1 and not flip and not swap:
                        # Sweep all tiles by the lower edge of each row.
                        cells = [[] for _ in range(H)]
                        tiles = 0
                        for i in range(p.slots):
                            r = p.grid_at(i)
                            if r:
                                for j in range(r.rows):
                                    bottom = r.y+j*r.h
                                    for k in range(r.columns):
                                        left = r.x+k*r.w
                                        cells[bottom].append((left,left+r.w,bottom+r.h))
                                        tiles += 1
                        assert tiles == N
                        active = []
                        for row,born in enumerate(cells):
                            active = sorted([r for r in active if r[2]>row]+born)
                            assert all(t[1]<=u[0] for t,u in zip(active,active[1:]))
                        counts["individual tiles"] += tiles
    prev = (134230,4117,64,277)
    assert w.decide(*prev,31172) is False
    for bad in (True, 0, -1, None, 1.0):
        try:
            w.decide(*prev,bad)
        except ValueError:
            continue
        raise AssertionError("accepted invalid request")
    for k in (2,3,4,10,100,2**601):
        b = 19*k+6
        H = 9*b-10
        for Q in range(33,90):
            W = Q*b-17
            p = w.bounds(W,H,19,b)
            assert p and p.upper==p.lower==(W*H-170-6*b)//(19*b)
            assert original(W,H,19,b,p)>0
            counts["widths"] += 1
        prev = (17*b-17,H,19,b)
        assert w.decide(*prev,prev[0]*H//(19*b)) is False
        z = w.bounds(*prev)
        assert z.simple and z.exact
        assert original(*prev,z)==9
    print("Opening cases",dict(counts))


def levels():
    # Ignore all restrictions on unit steps except the nondecreasing turn index.
    # A DP picks its value on each first upward crossing to minimize mask use.
    total = tight = stages = 0
    rng = Random(468)
    for _ in range(2100):
        T = rng.randint(3,8)
        z = rng.randint(T,11)
        tau = rng.randint(1,3)
        x = rng.randint((T-1)*tau+1,T*tau+7)
        y = rng.randint(1,10)
        L = x+y
        a = z*L+tau
        if gcd(tau,L)>1:
            continue
        gamma = rng.randint(0,5)
        D = gamma*a+T*L-y
        mask = {k for j in range(1,T) for k in range(j*L-y, j*L)}
        assert sum(i%a in mask for i in range(D)) == y*(T-1)*(gamma+1)
        for extra in (0,x):
            length = a-T*L+y+extra
            count = sum(i%a >= a-length for i in range(D))
            assert count == gamma*length+extra
        for j in range(2,T+z):
            B,d = divmod(j-T,z)
            prev = [0]*(j-1)
            for t in range(y+d*L-B*tau):
                low = prev[0]
                for i in range(1,j):
                    low = min(low,prev[i-1])
                    prev[i-1] = low + int((D-i*L+t)%a in mask)
                stages += 1
            assert min(prev)>=(1-B)*y
            tight += int(min(prev)==(1-B)*y)
            total += 1
    print("Relaxed walk minima",total,"tight",tight,"stages",stages)


def random_boards():
    rng, counts = Random(777), Counter()
    for _ in range(3200):
        beta = rng.randint(1,4)
        z = beta*rng.randint(2,5)+rng.choice((0,0,0,1))
        if z<3: continue
        h, tau = rng.randint(1,18), rng.randint(1,4)
        T = rng.randint(3,min(z,9))
        x = (T-1)*h*tau+rng.randint(1,10)
        L = x+rng.choice((1,h*z*tau,2*h*z*tau,rng.randint(2,12)))
        if gcd(L,tau) != 1:continue
        gamma = rng.randint(0,6)
        kappa = rng.randint(gamma+1,gamma+20)
        r=(T-1)*(gamma+1)
        threshold = (z-beta)*((h+r-1)//r)
        q = max(1,threshold+rng.choice((-2*beta,-beta,-1,0,0,beta,2*beta)))
        if h*z+q > z*((L+tau-1)//tau)+1:continue
        a = z*L+tau
        if kappa*a+L <= gamma*a+(T-1)*L+x+q*L+(T-1)*h*tau:continue
        minimum = (h*z+q+beta+2)*(a+2)
        dims = build(z,beta,h,q,L,tau,gamma,x,kappa,T,minimum)
        if dims is None:continue
        p = w.bounds(*dims)
        assert p and (p.h, p.q, p.z, p.tau, p.T) == (h, q, z, tau, T)
        assert p.loss == max(h*tau*d-p.y*((d+z-1)//z) for d in range(h*(T-2)+1))
        assert p.restricted_loss == max(h*tau*d-p.y*((d+z-1)//z) for d in range(1,h*(T-2)+1))
        counts["narrow"] += int(gamma == 0)
        if p.loss == 0 or p.clean:
            assert p.excluded == (q*r < h*(z-beta))
        if not gamma and p.a-p.D > h*(T-2)*tau:
            assert p.clean
        counts["forced clean"] += int(p.clean)
        counts["inputs"] += 1
        counts["simple"] += int(p.simple)
        if p.chain:
            assert q >= threshold
            direct_chain(p)
            counts["chain"] += 1
            counts["partial length"] += int(h % r > 0)
            counts["many bands"] += int(beta > 1)
            counts["lossless"] += int(p.loss==0)
            counts["many lengths"] += int(gamma > 1)
        elif p.repair:
            direct_repair(p)
            counts["repair"] += 1
            counts["many repair bands"] += int(beta > 1)
        if p.exact:
            counts["exact"] += 1
            assert w.decide(*dims,p.upper) and not w.decide(*dims,p.upper+1)
        if p.slots and p.slots<370 and counts["whole layouts"] < 310:
            counts["whole layouts"] += 1
            counts["physical grids"] += original(*dims,p)
        if p.chain and gcd(beta,a)==1:
            near = build(z,beta,h,q,L,tau,gamma,x,kappa,T,p.threshold)
            f = w.bounds(*near)
            assert f and f.chain and f.threshold == f.Q
            prev = (f.W-f.a*f.b, f.H, f.a, f.b)
            if prev[0] >= f.b and p.force_width:
                prior = w._read(*prev, False)
                assert prior and prior.excluded
                assert w.decide(*prev, prior.N) is False
                counts["previous width"] += 1
            direct_chain(f)
            counts["threshold tests"] += 1
        if p.repair:
            near = build(z,beta,h,q,L,tau,gamma,x,kappa,T,p.repair_width)
            f = w.bounds(*near)
            if f and f.repair:
                direct_repair(f)
                counts["threshold tests"] += 1
        for jump in (-2, 1, 5):
            b = dims[3]
            neighbor = (dims[0]+b*jump,dims[1],a,b)
            y = w._read(*neighbor,False)
            assert y and y.lower<=y.upper
            if y.chain:
                direct_chain(y)
                counts["off phase chain"] += 1
            elif y.repair:
                direct_repair(y)
                counts["off phase repair"] += 1
            if y.slots and y.slots<270 and counts["off phase full layouts"]<270:
                counts["off phase grids"] += original(*neighbor,y)
                counts["off phase full layouts"] += 1
    print("Independent schedules", dict(counts))


def growth():
    counts = Counter()
    for t in (3,4,5,6,13,28,137,2**20+3,2**127-1,2**350,2**751+1):
        z,beta,tau = t*t,t,t+1
        T,gamma,kappa = t,t-1,t*(t-1)+t+2
        h=(gamma+1)*(T-1)
        x=(T-1)*h*tau+1
        L=x+h*z*tau
        for q in (z-2*t,z-t):
            a = z*L+tau
            m = h*z+q
            dims = build(z,beta,h,q,L,tau,gamma,x,kappa,T,(m+t+2)*(a+2))
            z0 = w.bounds(*dims)
            assert z0 and z0.exact and z0.chain == (q == z-t)
            assert z0.N == z0.upper+int(q == z-2*t)
            assert z0.w*tau<=a and z0.loss==0
            n = z0.upper
            counts["boards"] += 1
            counts["max bits"] = max(counts["max bits"],n.bit_length())
            with patch.object(w.Layout, "grid_at", side_effect=AssertionError):
                assert w.verify(*dims,n,z0) and not w.verify(*dims,n+1,z0)
                assert w.decide(*dims,n+1) is False
            size = z0.slots
            for i in {0,1,2,size//2,size-3,size-2,size-1}:
                g = z0.grid_at(i)
                if g:
                    assert verify_grids(*dims,1,[g])
                    counts["grids"] += 1
    print("Growing cases", dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    examples()
    levels()
    random_boards()
    growth()
