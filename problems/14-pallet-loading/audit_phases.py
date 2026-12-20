"""Finite, independent checks for the two packet sizes and pallet schedules.

Run python3 audit_phases.py with assertions enabled. Only this optional
audit expands the bounded examples. The verifier uses integer arithmetic.
"""
from collections import Counter
from itertools import product
from math import gcd
from random import Random

from audit_turns import check
from band_walk import route
from phase_bounds import PhaseSchedule, optimum_plan, upper, verify_plan
from turns import circle


def replay(plan):
    """Follow each individual packet in a short witness."""
    k, r, n, a = plan.k, plan.r, plan.bands, plan.a
    pos = [0]*n
    forward = backward = 0
    for i in range(plan.turns):
        b, c, j, span, delta, cut, phase = plan.turn(i)
        assert b == forward and c == backward and delta
        assert span == (k if delta > 0 else r)
        assert pos == [phase]*cut+[0]*(n-cut)
        assert j >= 0 and j+span <= n and len(set(pos[j:j+span])) == 1
        for z in range(j, j+span):
            pos[z] = (pos[z]+delta) % a
        forward += max(delta, 0)
        backward += max(-delta, 0)
    assert (forward, backward) == (plan.forward, plan.backward)
    assert pos == [plan.goal]*n


def possible(a, n, k, r, limit, ordered):
    """Exact state graph. A state is the forward spend and the entire word."""
    now = {(0, (0,)*n)}
    for t in range(2*limit+1):
        after = set()
        for u, word in now:
            if len(set(word)) == 1:
                yield u, t-u, word[0]
            for d, length in ((1, k), (-1, r)):
                add = u+int(d == 1)
                if max(add, t+1-add) > limit:
                    continue
                for j in range(n+1-length):
                    if not ordered and j and word[j-1] == word[j]:
                        continue
                    z = word[j]
                    if ordered:
                        if any(v != z for v in word[j:j+length]):
                            continue
                    elif word[j+length-1] != z:
                        continue
                    new = word[:j]+((z+d) % a,)*length+word[j+length:]
                    after.add((add, new if ordered else tuple(sorted(new))))
        now = after


def movements(high=7, width=9, budget=8):
    cases = plans = 0
    for a in range(1, high+1):
        for n in range(1, width+1):
            limit = budget if a < 5 else min(budget, 6)
            for k, r in product(range(1, n+1), repeat=2):
                brute = set(possible(a, n, k, r, limit, False))
                if n <= 4:
                    assert brute == set(possible(a, n, k, r, limit, True))
                for x, y, t in product(range(limit+1), range(limit+1), range(a)):
                    p = route(a, n, k, r, x, y, t)
                    assert bool(p) == ((x, y, t) in brute), (a, n, k, r, x, y, t, p)
                    cases += 1
                    if p:
                        replay(p)
                        plans += 1
    return cases, plans


def family(r):
    """For r >= 1, widening by a changes which upper bound is attained."""
    a, y = 42*r+5, 12*r+2
    D = 7*r*y
    b = (7*r+2)*y+4*a**3
    H = (a+1)*b-1
    Q = 800*a**4+1+((D-y)*pow(b, -1, a)-1) % a
    return Q*b-D, H, a, b


def cases(n):
    rng = Random(326)
    for i in range(n):
        a = rng.randrange(4, 26)
        s = rng.choice([1, -1])
        price = rng.choice([1, 1, rng.randrange(1, a), rng.randrange(1, a)])
        if gcd(price, a) > 1:
            continue
        b = a*(4*a*a if i % 2 else rng.randrange(1, 7))+(-s*price) % a
        beta = rng.randrange(1, a)
        m = rng.randrange(1, a+int(s < 0))
        F = (m*price-1) % a+1+a*rng.choice([0, 0, 1, rng.randrange(1, 30)])
        if F >= b-1 or m*b+s*F >= a*b:
            continue
        D = rng.choice([rng.randint(1, b-F-1), rng.randint(1, min(b-F-1, a))])
        H = (m+beta)*b+s*F
        W = (800*a**4+a+rng.randrange(a))*b+s*D
        yield (W, H, a, b), price == 1 and b >= a*beta and (m >= 2 or s > 0)


def layout(args):
    """Sweep actual boxes on the original, scaled and transposed input."""
    W, H, a, b = args
    full = 11*H+3, 11*W+10, 11*b, 11*a
    s = PhaseSchedule(*full)
    assert verify_plan(*full, s.count, s.plan)
    assert not verify_plan(*full, s.count+1, s.plan)
    if s.prior:
        boxes = [g for i in range(s.frames) for j in range(s.parts(i))
                 for k in range(s.runs(i, j)) if (g := s.grid_at(i, j, k)) is not None]
    else:
        # Check the indexed API against all frames. Use one call per frame
        # for the main expansion to avoid repeated geometry calculations.
        boxes = []
        for i in range(s.frames):
            gs = s.layout.frame(i)
            assert len(gs) == s.runs(i)
            assert s.parts(i) == 1
            first = s.grid_at(i, 0, 0)
            assert (first.x, first.y) == (gs[0].y, gs[0].x)
            boxes.extend(type(g)(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in gs)
    check(*full, s.count, boxes)
    return len(boxes)


def main():
    if not __debug__:
        raise RuntimeError("this audit requires assertions")
    tested, accepted = movements()
    print(tested, "movement queries,", accepted, "acceptances")
    rng = Random(8711)
    for _ in range(20000):
        a, n = rng.randint(2, 110), rng.randint(1, 250)
        k, r = rng.randint(1, n), rng.randint(1, n)
        p = route(a, n, k, r, rng.randint(1, 10000), rng.randint(1, 10000),
                  rng.randint(0, a-1))
        if p:
            replay(p)
    checked = bound = exact = grids = 0
    samples = Counter()
    for args, promise in cases(20000):
        p = optimum_plan(*args)
        old = circle(*args)
        ub = upper(*args)
        checked += 1
        if ub is not None:
            bound += 1
            if old:
                assert old.lower <= ub
        if promise:
            assert p is not None, args
        if not p:
            continue
        exact += 1
        assert ub is None or p.count <= ub
        if old:
            assert old.lower <= p.count <= old.upper
        key = p.sign, p.method
        cap = 2 if p.method == "circle" else 24
        if samples[key] < cap and (p.method != "circle" or p.a <= 6):
            grids += layout(args)
            samples[key] += 1
    print(checked, "inputs,", bound, "bounds,", exact, "optima")
    print(sum(samples.values()), "layouts,", grids, "grids")
    print(sorted(samples.items()))
    for r in (1, 2, 3, 9, 21):
        args = family(r)
        print("parameter", r, "boxes", layout(args))
    for r in (1, 37, 2**80, 2**1200):
        W, H, a, b = family(r)
        s = PhaseSchedule(W, H, a, b)
        t = PhaseSchedule(W+a, H, a, b)
        assert s.count+a == t.count
        assert s.plan.error == 1 and t.plan.error == a+1
        assert s.frames == 7*r+7
        for z in (s, t):
            for i in {0, 1, z.frames//2, z.frames-2}:
                z.grid_at(i, 0, 0)
    print("Verified paired decisions through r = 2**1200")


if __name__ == "__main__":
    main()
