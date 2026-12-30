"""Independent arithmetic, geometric and large checks for winding_two.py."""
from collections import Counter
from dataclasses import replace
from math import gcd
from random import Random
from unittest.mock import patch

import winding_two as w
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


def examples():
    seeds = ((3156,469,16,53,1745), (11212,421,16,53,5565), (10788,469,16,53,5966), (11212,517,16,53,6835))
    seen = 0
    for A, B, a, b, n in seeds:
        for scale in (1, 5, 314):
            for flip in (False, True):
                for rot in (False, True):
                    x, y = (B,A) if flip else (A,B)
                    u, v = (b,a) if rot else (a,b)
                    args = scale*x+scale-1, scale*y+scale//2, scale*u, scale*v
                    z = w.bounds(*args)
                    assert z.upper == z.lower == n
                    assert w.decide(*args, n+1) is False
                    assert w.decide(*args, n) is True
                    with patch.object(w.Layout, "grid_at", side_effect=AssertionError):
                        assert w.verify(*args, n, z)
                        assert not w.verify(*args, n+1, z)
                    for bad in (object.__new__(w.Layout), None, replace(z, W=z.W+1),
                                replace(z, x=z.x-1), replace(z, gamma=True),
                                replace(z, transpose=not z.transpose)):
                        assert not w.verify(*args, n, bad)
                    seen += original(*args, z, expand=scale == 1 and not rot)
        print("Seed", A, B, n, "checked with 12 scalings and orderings")
    print("Physical grid checks", seen)
    for index in (None, True, 1.0, -1, z.slots):
        try:
            z.grid_at(index)
        except IndexError:
            continue
        raise AssertionError("bad grid index accepted")
    for bad in (None, True, False, 1.0, 0, -1):
        try:
            w.decide(11212, 421, 16, 53, bad)
        except ValueError:
            continue
        raise AssertionError("bad input accepted")


def build(z, beta, h, q, L, tau, gamma, x, kappa, minimum):
    a = z*L+tau
    b = kappa*a+L
    m = h*z+q
    H = (beta+m)*b-q*L+h*tau
    D = gamma*a+L+x
    g = gcd(H, a)
    t = (m+beta)*D+2*h*tau
    if t % g:
        return None
    Q = minimum+((t//g)*pow(H//g, -1, a//g)-minimum) % (a//g)
    return Q*b-D, H, a, b


def direct_chain(p):
    """Compare the indexed schedule with a literal sequence of symbols."""
    a,b,x,y,gamma = p.a,p.b,p.x,p.y,p.gamma
    k = b//a
    c = p.z-p.beta
    H = p.beta*(b-p.L)
    F = [((k-i)*a) for i in range(gamma+1)]
    small = c//p.beta
    groups, ends = [], 0
    length = p.h
    while length:
        m = min(length, gamma+1)
        groups.extend([(H, F[-1], 0, -x)]*small)
        for i in range(m):
            groups.append((H+a, F[gamma-i], F[i], y))
            if i+1 < m:
                groups.extend([(H, F[gamma-i-1], F[i], y-a)]*small)
        groups.extend([(H, 0, F[m-1], -(gamma+1-m)*a-x)]*small)
        ends += c
        length -= m
    groups[:0] = [(H, 0, 0, -p.D)]*((p.q-ends)//p.beta)
    assert len(groups) == p._M
    lower, prev, phase = 0, F[0], 0
    for i,(height, left, right, shift) in enumerate(groups):
        pos = max(prev, prev-shift)
        # Find the earliest legal end of the incoming horizontal group.
        pos += (left-pos) % b
        while (pos+shift-phase) % a:
            pos += b
        found = p._chain_cut(i)
        assert found == (lower, height, left, right, pos, shift), (p,i,found,pos)
        assert (pos+shift+right-p.W) % b == 0
        lower += height
        prev = pos+max(0, shift)
        phase = pos
    assert lower+p.beta*b == p.H and phase % a == p.W % a
    assert prev <= p.W-F[0]


def direct_repair(p):
    """Check each swap against row and band phases propagated by hand."""
    K, a, b = p.b//p.a, p.a, p.b
    u = (p.h*(p.z*K+1))//(K+1)
    n = p.q+u
    phase = [0]*p.beta
    total = [p.q*p.D-(p.beta-1)*(p.W % a)]+[p.W % a]*(p.beta-1)
    for i in range(n):
        row = 0 if i < p.q else 2*b-p.D-p.y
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
    assert (p.W-phase[0]+p.y*(p.h*p.z-u)) % a == 0


def random_boards():
    rng, counts = Random(61164), Counter()
    for _ in range(4800):
        beta = rng.randint(1,4)
        z = beta*rng.randint(2,5)+rng.choice((0,0,0,1))
        h, tau = rng.randint(1,8), rng.randint(1,4)
        L = h*tau+rng.randint(2,15)
        if gcd(L,tau) != 1:
            continue
        gamma = rng.randint(1,6)
        kappa = rng.randint(gamma+1,gamma+10)
        x = rng.randint(h*tau+1,L-1)
        threshold = (z-beta)*((h+gamma)//(gamma+1))
        q = max(1,threshold+rng.choice((-2*beta,-beta,-1,0,0,beta,2*beta)))
        if h*z+q > z*((L+tau-1)//tau)+1:
            continue
        a = z*L+tau
        if kappa*a+L <= gamma*a+L+x+q*L+h*tau:
            continue
        minimum = (h*z+q+beta+2)*(a+2)
        dims = build(z,beta,h,q,L,tau,gamma,x,kappa,minimum)
        if dims is None:
            continue
        p = w.bounds(*dims)
        assert p and (p.h, p.q, p.z, p.tau) == (h, q, z, tau)
        assert p.excluded == (q*(gamma+1) < h*(z-beta))
        # The sum of all vertical tiles is fixed if the last count fits.
        def check_width(t):
            count = (t.beta*t.W+t.z*t.h*(2*t.b-t.D)-t.q*t.D)//t.a
            minimum = t.W*pow(t.a,-1,t.b) % t.b
            assert (count >= (t.H//t.b+1)*minimum) == (t.Q >= t.threshold)
        check_width(p)
        counts["inputs"] += 1
        if p.chain:
            assert q >= threshold
            direct_chain(p)
            counts["chain"] += 1
            counts["partial length"] += int(h % (gamma+1) > 0)
            counts["many bands"] += int(beta > 1)
            counts["many lengths"] += int(gamma > 1)
        elif p.repair:
            direct_repair(p)
            counts["repair"] += 1
            counts["many repair bands"] += int(beta > 1)
        if p.exact:
            counts["exact"] += 1
            assert w.decide(*dims,p.upper) and not w.decide(*dims,p.upper+1)
        if p.slots and counts["whole layouts"] < 310:
            counts["whole layouts"] += 1
            counts["physical grids"] += original(*dims,p)
        if p.chain:
            # Check the first legal width cutoff in the same residue class.
            near = build(z,beta,h,q,L,tau,gamma,x,kappa,p.threshold)
            f = w.bounds(*near)
            assert f and f.chain and f.threshold == f.Q
            check_width(f)
            prev = (f.W-f.a*f.b, f.H, f.a, f.b)
            if prev[0] >= f.b:
                prior = w._read(*prev, False)
                assert prior and prior.excluded
                check_width(prior)
                assert w.decide(*prev, prior.N) is False
                counts["previous width"] += 1
            direct_chain(f)
            counts["threshold tests"] += 1
        if p.repair:
            near = build(z,beta,h,q,L,tau,gamma,x,kappa,p.repair_width)
            f = w.bounds(*near)
            assert f and f.repair
            direct_repair(f)
            counts["threshold tests"] += 1
    print("Independent schedules", dict(counts))


def growth():
    counts = Counter()
    for t in (3,4,5,6,13,28,137,2**30+3,2**127-1,2**512,2**1024+1):
        z,beta,h,tau = t*t,t,t,t+1
        L = 2*h*tau+1
        x = h*tau+1
        for q in (z-2*t,z-t):
            a = z*L+tau
            m = h*z+q
            dims = build(z,beta,h,q,L,tau,t-1,x,t+1,(m+t+2)*(a+2))
            z0 = w.bounds(*dims)
            assert z0 and z0.exact and z0.chain == (q == z-t)
            assert z0.N == z0.upper+int(q == z-2*t)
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
    random_boards()
    growth()
