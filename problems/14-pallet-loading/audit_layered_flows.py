"""Independent replays of the layered projection criterion. Run with assertions on."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction
from math import gcd
from random import Random
from unittest.mock import patch

import layered_flows as reader
from cyclic import Grid, verify_grids
from gap_return import gap_plan
from gap_schedule import gap_grids
from mixed_strip import SearchLimit


def six():
    # An independent specification of the six grids on the original board.
    args = (12995, 1563, 41, 87)
    witness = (
        Grid(0, 0, 41, 87, 5, 1), Grid(0, 87, 87, 41, 3, 2),
        Grid(206, 0, 87, 41, 147, 2), Grid(261, 82, 41, 87, 310, 1),
        Grid(0, 169, 41, 87, 5, 16), Grid(206, 169, 87, 41, 147, 34),
    )
    p = reader.bounds(*args)
    assert p.E == 6 and (p.B, p.Z, p.S, p.upper) == (7, 4, 7, 5693)
    assert set(witness) == {g for i in range(p.slots) if (g := p.grid_at(i))}
    assert verify_grids(*args, 5693, witness)
    # Expand one example and count every tile on every intersected row.
    W, H, a, b = args
    masks = [0]*H
    count = 0
    for x in witness:
        assert {x.w, x.h} == {a, b}
        for i in range(x.rows):
            y = x.y+i*x.h
            assert 0 <= y <= H-x.h
            for j in range(x.columns):
                left = x.x+j*x.w
                assert 0 <= left <= W-x.w
                bits = ((1 << x.w)-1) << left
                for row in range(y, y+x.h):
                    assert not masks[row] & bits
                    masks[row] |= bits
                count += 1
    assert count == 5693
    assert W*H-5694*a*b == 687
    assert W*H-sum(m.bit_count() for m in masks) == 687+a*b
    totals = Counter(W-m.bit_count() for m in masks)
    assert totals == Counter({1: 82+16*b, 80: 5, 24: 82, 206: 2}), totals

    # The width and height call order is independent of the tile call order.
    for scale in (1, 7, 279):
        for turn in (True, False):
            for swap in (True, False):
                x, y = ((H, W) if turn else (W, H))
                u, v = ((a, b) if swap else (b, a))
                dims = (scale*x+scale-1, scale*y+scale//2, scale*u, scale*v)
                q = reader.bounds(*dims)
                assert q.upper == 5693 and q.exact
                assert reader.decide(*dims, 5693) is True
                assert reader.decide(*dims, 5694) is False
                assert reader.verify(*dims, 5693, q)
                assert not reader.verify(*dims, 5694, q)
                gs = [g for i in range(q.slots) if (g := q.grid_at(i))]
                assert verify_grids(*dims, q.upper, gs)
    for bad in (None, replace(p, W=p.W-1), replace(p, E=p.E+1),
                replace(p, allocation=True), replace(p, k=True),
                object.__new__(reader.Layout)):
        assert not reader.verify(*args, 1, bad)
    for bad in (True, None, -1, p.slots):
        try:
            p.grid_at(bad)
        except IndexError:
            continue
        raise AssertionError("accepted an invalid grid index")
    for bad in (0, True, -1, 1.0):
        try:
            reader.decide(*args, bad)
        except ValueError:
            continue
        raise AssertionError("accepted invalid count")
    print("Seed checked", count, "tiles,", W*H, "cells, 12 axis and scale choices")


def arithmetic():
    # The upper endpoint may be clipped at U strictly below (E-v*tau)/L.
    reg = (120, 152812, 89, 1, 41, 1, 39, 1, 157, 1, 41, 82)
    assert not reader._capacity(*reg)
    assert reader.bounds(600164476, 14412626, 3729, 156659) is None
    rng = Random(9975)
    for _ in range(7000):
        x, y = sorted(rng.choices(range(-40, 100), k=2))
        a, b, c, d = [rng.randint(-10, 10) for _ in range(4)]
        if rng.randrange(4) == 0:
            a = 0
        def p(t):
            return ((a*t+b)*t+c)*t+d
        assert reader._positive(p, x, y) == all(p(t) > 0 for t in range(x, y+1))
        n, m = rng.randint(0, 50), rng.randint(1, 50)
        assert reader._floors(n, m, c, d) == sum((c*i+d)//m for i in range(n))
    # Near-double roots with very large denominators in the neighboring tests.
    for i in (21, 60, 200, 600, 1200):
        m = 2**i-1
        for sign in (-1, 1):
            for k in (-1, 0, 1):
                def p(v):
                    return (2*m+sign*v)*(v-m)**2+k
                assert reader._positive(p, 0, 2*m-1) == (k > 0)
    totals = Counter()
    for _ in range(6000):
        h, tau = rng.randint(1, 7), rng.randint(1, 5)
        E = rng.randint(h*tau, h*tau+60)
        D, S = rng.randint(1, 250), E+rng.randint(1, 40)
        L = rng.randint(1, 25)
        c, k, q = rng.randint(1, 900), rng.randint(1, 6), rng.randint(1, 10)
        d, mu, Z = rng.randint(h, h+5), rng.randint(1, 5), rng.randint(0, 25)
        expected = True
        for v in range(h, E//tau+1):
            A = 2*v-1+(2*d+1)*(v-h)
            T = S-v*tau
            P = 0 if v < 2*h else min(D, Z*T, mu*(Fraction(v, h)-1)*T)
            U = min((E-h*tau)//L, Fraction(E-v*tau, L))
            for u in (0, U):
                expected &= (c-k*u*A)*(S-E+L*u) > k*(q+u)*P
            totals["endpoint pairs"] += 1
        found = reader._capacity(E, D, c, k, L, h, tau, q, S, d, mu, Z)
        assert found == expected
        totals["accepted" if found else "rejected"] += 1
    assert all(totals.values())
    print("7000 cubic and floor comparisons, 30 large cubic checks", dict(totals))


def direct(W, H, a, b):
    # A literal O(a^2 + aD) check, independent of the reader and floor hulls.
    D, F = (-W) % b, (-H) % b
    E = ((W*H-D*F)//b) % a
    if not (4 <= a < b <= min(W, H) and 0 < D and 0 < F and E < min(D, b-D-F)):
        return None
    height = [(i, (H-i*b)//a) for i in range(1, a)
              if (H-i*b) % a == 0 and 0 < (H-i*b)//a < b]
    if not height:
        return None
    (beta, alpha), = height
    m = (H+F)//b-beta
    if not beta < m <= a:
        return None
    L, k = min((i*b % a, i) for i in range(1, beta+1))
    tau, z = min((-i*b % a, i) for i in range(1, m))
    if z <= beta or z*L+k*tau != a:
        return None
    pairs = [(h, q) for h in range(1, m//z+1) for q in range(1, m//k+1)
             if m == h*z+q*k and F == q*L-h*tau]
    if not pairs:
        return None
    (h, q), = pairs
    theta = h*tau
    if E < theta:
        return None
    dist = [min((i*b-D) % a, (D-i*b) % a) for i in range(1, a+1)]
    costs = [i*theta+x for i, x in enumerate(dist, 1)]
    B = min(costs)
    if E > B or any(c == E and d > 0 for c, d in zip(costs, dist)):
        return None
    J = E//theta
    S = min((i*theta+(i*b-D) % a for i in range(1, J+1-int(E == B))),
            default=theta+a)
    Z = sum((p+i*b-D) % a == 0 for p in range(D) for i in range(1, J))
    U = (E-theta)//L
    d = (alpha+U*(k*b//a))//((z*b+tau)//a)
    for v in range(h, E//tau+1):
        T = S-v*tau
        P = 0 if v < 2*h else min(D, Z*T, ((D+a-1)//a)*Fraction(v-h, h)*T)
        top = min(U, Fraction(E-v*tau, L))
        V = 2*v-1+(2*d+1)*(v-h)
        for u in (top, *range(int(top)+1)):
            if (z-beta-k*u*V)*(S-E+L*u) <= k*(q+u)*P:
                return None
    rho = W % a
    # Search for two nonnegative integer values of the sums modulo a.
    if rho:
        ok = any(k*(s-t) == beta and s*rho+t*(a-rho) == q*D
                 for t in range(q*D//a+1) for s in [t+beta//k])
    else:
        ok = (q*D) % a == 0
    value = (W*H-D*F-b*E)//(a*b)-int(not (E == B and ok))
    return value, B, S, Z, d


def shifts(t):
    assert t>=3 and t%2
    h=q=w=t
    L=t+2
    z=10*t**3*L+(L+1)//2
    a=z*L+1
    b=2*a+L
    n=(t*z+1)//L
    assert n*L==t*z+1
    D=a+t*L-1
    F=t*L-t
    m=h*z+q
    Q=t+t*(t+z)-n
    assert t+(t-1)*(t+z)<Q<=t*(t+z)
    W,H=Q*b-D,(m+1)*b-F
    return W,H,a,b

def phases(t,passage):
    assert t>=3
    k=tau=q=h=w=t
    L=t**3+1
    z=8*t**6+1
    a=z*L+t*t
    ell=((t-1)*a+L)//t
    assert ell*t==(t-1)*a+L
    b=4*a**3+ell
    beta=t if passage else t+1
    D=a+t*L
    F=t*L-t*t
    m=t*z+t*t
    H=(beta+m)*b-F
    E=t**4
    assert gcd(H,a)==1
    Q=800*a**4+1+((E+D*(m+beta))*pow(H,-1,a)-1)%a
    return Q*b-D,H,a,b


def boards():
    rng = Random(52)
    totals = Counter()
    for run in range(8100):
        tau, k = rng.choices((1, 1, 1, 2, 3), k=2)
        h = rng.randint(1, 4)
        L = h*tau+rng.randint(1, 5)
        z = rng.randint(k+1, 22)
        q, beta = rng.randint(1, 4), rng.randint(k, z-1)
        if gcd(k, z) > 1 or gcd(tau, L) > 1:
            continue
        a = z*L+k*tau
        ell = ((-pow(z, -1, k) % k)*a+L)//k
        if gcd(a, beta) > 1:
            continue
        long = run % 2
        b = (4*a*a if long else rng.randint(2, 7))*a+ell
        w = rng.randint(1, 5)
        delta = rng.choice((-3, -1, 0, 0, 1, 1, 2))
        D = (w*b-delta) % a+rng.randint(0, 2)*a
        m = h*z+q*k
        H = (m+beta)*b-(q*L-h*tau)
        e = h*tau*w+rng.choice((0, 0, -1, 1))
        Q = (e+D*(m+beta))*pow(H, -1, a) % a
        Q += a*(800*a**3+1 if long else q+2)
        W = Q*b-D
        args = W, H, a, b
        expected = direct(*args)
        p = reader._read(*args, False)
        assert (None if p is None else (p.upper, p.B, p.S, p.Z, p.d)) == expected
        totals["inputs"] += 1
        if p is None:
            totals["outside"] += 1
            continue
        totals["matched"] += 1
        totals["higher layers"] += int(h > 1)
        totals["nonunit k"] += int(k > 1)
        totals["change of multiplicity allowed"] += int(p.E >= p.h*p.tau+p.L)
        totals["positive phase"] += int(p.allocation)
        totals["negative phase"] += int(p.E == p.B and not p.allocation)
        if p.small:
            gs = [g for i in range(p.slots) if (g := p.grid_at(i))]
            assert verify_grids(*args, p.upper, gs)
            assert sum(g.rows*g.columns for g in gs) == p.upper
            totals["short layouts"] += 1
        if p.long:
            old = gap_plan(*args)
            assert old and old.lower == p.upper
            totals["long layouts"] += 1
            totals["closed gap"] += int(old.upper > p.upper)
            if totals["expanded long"] < 35:
                try:
                    grids = gap_grids(*args, max_slots=450)
                except SearchLimit:
                    totals["larger schedules"] += 1
                else:
                    assert verify_grids(*args, p.upper, grids)
                    totals["expanded long"] += 1
    print("Independent dense formulas and grid replays", dict(totals))


def growth():
    totals = Counter()
    for t in (3, 5, 7, 11, 23, 51, 101, 2**16+1, 2**125+1, 2**257+1, 2**509+1):
        cases = (shifts(t), phases(t, False), phases(t, True))
        for mode, args in enumerate(cases):
            W, H, a, b = args
            p = reader.bounds(*args)
            assert p.upper == W*H//(a*b)-int(mode != 2) and p.exact
            # Verification should never need random access or expansion.
            with patch.object(reader.Layout, "grid_at", side_effect=AssertionError):
                assert reader.verify(*args, p.upper, p)
                assert not reader.verify(*args, p.upper+1, p)
                assert reader.decide(*args, p.upper+1) is False
                assert reader.decide(*args, p.upper) is True
            totals["examples"] += 1
            totals["largest count in bits"] = max(totals["largest count in bits"], p.upper.bit_length())
            if mode == 0:
                assert p.small and not p.long and p.q == t
                if t < 20:
                    gs = [g for i in range(p.slots) if (g := p.grid_at(i))]
                    assert verify_grids(*args, p.upper, gs)
                for i in (0, 1, 2, 3*(t//2), 3*t-1, 3*t, 3*t+1, 3*t+2, 3*t+3):
                    g = p.grid_at(i)
                    if g:
                        assert verify_grids(*args, 1, [g])
                        totals["individual grids"] += 1
            else:
                old = gap_plan(*args)
                assert old.lower == p.upper and old.upper-old.lower == int(mode == 1)
                schedule = reader.schedule(*args)
                assert schedule.count == p.upper
                for i in (0, schedule.moves//2, schedule.moves):
                    size = schedule.parts(i)
                    for part in {0, size//2, size-1} if size else ():
                        n = schedule.runs(i, part)
                        for run in {0, n//2, n-1} if n else ():
                            g = schedule.grid_at(i, part, run)
                            if g:
                                assert verify_grids(*args, 1, [g])
                                totals["long schedule lookups"] += 1
    print("Polynomial readers", dict(totals))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    six()
    arithmetic()
    boards()
    growth()
