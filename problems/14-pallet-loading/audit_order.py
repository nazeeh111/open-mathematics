"""Reproduce the finite comparisons for Sample order and exact counts.

This optional audit expands small witnesses. None of the state graphs,
rectangle sweeps or full listings are used in verifying a short plan.
Run python3 audit_order.py from the problem directory.
"""
from collections import Counter
from math import gcd
from random import Random

from audit_turns import check
from cyclic import footprint
from ordered_columns import Ordered, threshold
from paired_pass import Pairs, target
from pass_bounds import PassSchedule, optimum_plan, upper, verify_plan
from phase_bounds import upper as earlier_upper
from turns import circle, circle_upper


def serial(a, beta, sign, m, ell, F, D, rho, ordered=False):
    """Reachable vertical phases when whole passes must occur in order.

    Full one-pass enumeration uses only the level interval, cost residue
    and permission to move equal phases. A smaller cost at a fixed state
    dominates, since surplus cost can go on the last advance.
    """
    phases = {(0,)*beta}
    for _ in range(D):
        stack = [(0, 0, p) for p in phases]
        best = {}
        phases = set()
        while stack:
            h, spent, p = stack.pop()
            if best.get((h, p), F+1) <= spent:
                continue
            best[h, p] = spent
            if h == m:
                phases.add(p)
                if sign < 0:
                    continue
            for k in range(int(sign < 0), m+1):
                size = abs(k-h)
                after = spent+((k-h)*ell % a)
                if not size or after > F:
                    continue
                for i in range(beta-size+1):
                    if not ordered and i and p[i] == p[i-1]:
                        continue
                    if len(set(p[i:i+size])) != 1:
                        continue
                    x = (p[i]+(1 if k > h else -1)) % a
                    q = p[:i]+(x,)*size+p[i+size:]
                    stack.append((k, after, q if ordered else tuple(sorted(q))))
    return (rho,)*beta in phases


def data(a, beta, s, m, ell, F, D, rho):
    """Choose actual wall lengths having the supplied residues."""
    b = a*((F+D)//a+1)+(-s*ell % a)
    H = (m+beta)*b+s*F
    Q = 800*a**4+(-s*(rho+D)*pow(b, -1, a)) % a
    return Q*b+s*D, H, a, b


def one_pass(hi=9, width=5):
    checks = accepted = 0
    for a in range(4, hi+1):
        for beta in range(1, min(width, a-1)+1):
            for m, s in ((3, 1), (3, -1), (2, 1)):
                if beta < 2 and (m, s) != (3, 1):
                    continue
                for ell in range(1, a):
                    if gcd(a, ell) != 1:
                        continue
                    for rho in range(1, a):
                        if (beta*rho-m) % a:
                            continue
                        for F in range(ell*m % a, 3*a, a):
                            test = a, beta, s, m, ell, F, 1, rho
                            args = data(*test)
                            if (m, s) == (3, 1):
                                p = threshold(*args)
                                assert p and p.rho == rho
                                expect = p.h >= p.minimum
                            else:
                                p = target(*args, s)
                                assert p and p.rho == rho
                                expect = bool(p.kind())
                            assert serial(*test) == expect, test
                            if beta <= 3:
                                assert serial(*test, ordered=True) == expect, test
                            checks += 1
                            accepted += int(expect)
    return checks, accepted


def interleaved(ell=4):
    return data(7, 4, -1, 3, ell, 3*ell, 2, 5)


def example(t, attainable):
    """The order term excludes the upper count exactly below h = 2*t."""
    if t < 2 or t % 2:
        raise ValueError("even t >= 2 required")
    a = 5*t-1
    b = 4*a**3+2*t
    F = (2*t-int(not attainable))*a-t-1
    return (800*a**4+a-4)*b+1, 8*b+F, a, b


def many_pairs(t, s):
    """Large returns, with a partial group of passes for the positive sign."""
    if t < 3 or s not in (-1, 1):
        raise ValueError("t >= 3 and a sign required")
    if s == 1:
        a = 6*t+4
        b = 4*a**3+1
        F = 2*(a-1)+(4*t+5)*a
        return (800*a**4+3*t+2)*b+t, a*b+F, a, b
    a = 6*t
    b = 4*a**3+a-1
    F = (9*t-1)*a-3
    return (800*a**4+2*t)*b-t, (a+2)*b-F, a, b


def state_check(args, *, boxes=True):
    """Compare all indexed cuts to dense vectors of individual phases."""
    W, H, a, b = args
    full = 11*H+2, 11*W+5, 11*b, 11*a
    schedule = PassSchedule(*full)
    plan, lay = schedule.plan, schedule.layout
    assert isinstance(lay, (Ordered, Pairs)) and schedule.flip
    assert verify_plan(*full, plan.count, plan)
    assert not verify_plan(*full, plan.count+1, plan)
    old_h, old_v = [0]*(H*pow(a, -1, b) % b), [0]*((H*pow(b, -1, a)) % a)
    assert len(old_h)*a+len(old_v)*b == H
    out = []
    cost = largest = 0

    def expand(runs, mod):
        return [v % mod for n, v in runs for _ in range(n)]

    for i in range(lay.frames):
        rows, bands, move = lay.state(i)
        assert old_h == expand(rows, b) and old_v == expand(bands, a)
        largest = max(largest, len(rows)*len(bands))
        if move is not None:
            j, k, shift = move
            loss = shift*(a*rows[j][0]-b*bands[k][0])
            assert loss >= 0 and 0 < abs(shift) < b
            cost += loss
            rows[j] = rows[j][0], rows[j][1]+shift
            bands[k] = bands[k][0], bands[k][1]-shift
        old_h = expand(rows, b)
        old_v = expand(bands, a)
        if boxes:
            gs = lay.frame(i)
            assert len(gs) == schedule.runs(i, 0)
            assert schedule.grid_at(i, 0, 0).x == gs[0].y
            out.extend(type(g)(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in gs)
    assert old_h == [W % b]*len(old_h) and old_v == [W % a]*len(old_v)
    assert W*H-plan.count*a*b == cost == lay.board.product
    if boxes:
        check(*full, plan.count, out)
    return len(out), largest


def broad(trials=15400):
    """Compare both classes with prior independent bounds, including ties."""
    rng = Random(1771)
    stats = Counter()
    gaps = ties = 0
    for _ in range(trials):
        a = rng.randint(4, 39)
        rem = rng.randrange(1, a)
        if gcd(a, rem) != 1:
            continue
        b = a*(4*a*a+rng.randrange(20))+rem
        single = rng.randrange(2)
        beta = rng.randrange(single, a)
        lo = (2+single)*b
        alpha = lo//a+1+rng.choice([rng.randint(0, b//a-2), 0, 1, b//a-2])
        H = alpha*a+beta*b
        D = 1 if single else rng.choice([
            rng.randrange(1, b), rng.randrange(0, 3*a), b-H % b,
            b-1, b-2, b-3, b-rng.randrange(1, 3*a)])
        if single and H % b+1 >= b:
            continue
        W = (800*a**4+rng.randrange(a))*b+D
        if rng.randrange(3) and gcd(beta, a) == 1 and D:
            e = (W*H-(W % b)*(H % b))//b % a
            W += b*((-e*pow(beta*b, -1, a)) % a)
        ties += int(W % b+H % b == b)
        args = W, H, a, b
        p = optimum_plan(*args)
        assert p is not None, args
        assert W*H-p.count*a*b >= footprint(*args)
        for test in (upper, earlier_upper, circle_upper):
            u = test(*args)
            assert u is None or u >= p.count, (args, p, u)
        prior = circle(*args)
        if prior:
            assert prior.lower <= p.count <= prior.upper, (args, prior, p)
            gaps += int(prior.lower < prior.upper)
        stats[p.method, p.sign] += 1
    return stats, gaps, ties


def cases():
    for e in (4, 5, 6):
        args = interleaved(e)
        assert not serial(7, 4, -1, 3, e, 3*e, 2, 5)
        yield "interleaved", args
    for a in range(4, 40):
        for beta in range(1, a):
            for rho in range(1, a):
                if (beta*rho-3) % a:
                    continue
                for ell in range(1, a):
                    if gcd(a, ell) > 1:
                        continue
                    # Make a preliminary sample with the right residues.
                    F = 3*ell % a
                    args = data(a, beta, 1, 3, ell, F, 1, rho)
                    p = threshold(*args)
                    h = p.minimum
                    F += (h-p.h)*a
                    assert F > 0
                    args = data(a, beta, 1, 3, ell, F, 1, rho)
                    q = threshold(*args)
                    assert q.h == q.minimum
                    if F > a:
                        smaller = data(a, beta, 1, 3, ell, F-a, 1, rho)
                        t = threshold(*smaller)
                        assert upper(*smaller) == t.board.upper-1
                    if q.extreme:
                        tag = "outer"
                    elif q.minimum > q.v+q.sign:
                        tag = "whole triples"
                    elif (q.v+q.sign-q.minimum) % q.t:
                        tag = "partial triple"
                    else:
                        tag = "packed"
                    yield (tag, q.sign, q.m % 2, q.n % 3), args
    rng = Random(7832)
    for _ in range(28000):
        a = rng.randint(4, 42)
        s = rng.choice([-1, 1])
        beta = rng.randrange(2, a)
        ell = rng.randrange(a//2+1, a)
        if gcd(a, ell*beta) != 1:
            continue
        m = 3 if s < 0 else 2
        D = rng.randint(1, beta*a//m+a)
        rho = m*D*pow(beta, -1, a) % a
        j = rng.choice([-1, 0, 1, rng.randrange(15)])
        args = data(a, beta, s, m, ell, m*ell+j*a, D, rho)
        t = target(*args, s)
        if t.kind() == "pairs":
            overlap = t.pairs > t.rho*(t.beta//2)+(max(0, -t.c)//2)*a
            yield ("pairs", s, t.c > 0, overlap, t.pairs > D, bool(t.pairs % D)), args


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    print("One pass, checks and acceptances", one_pass())
    print("Long strips, plans, earlier circle gaps and product ties", broad())
    seen = Counter()
    states = sweeps = grids = maximum = 0
    for key, args in cases():
        seen[key] += 1
        if seen[key] <= 10:
            sweep = seen[key] <= 3
            k, v = state_check(args, boxes=sweep)
            states += 1
            sweeps += int(sweep)
            grids += k
            maximum = max(maximum, v)
    print(sum(seen.values()), "inputs,", states, "full schedules,",
          sweeps, "sweeps,", grids, "grids, largest piece product", maximum)
    for t in (4, 28, 2**140, 2**1200):
        for args in (example(t, True), example(t, False), many_pairs(t, -1), many_pairs(t, 1)):
            s = PassSchedule(*args)
            assert verify_plan(*args, s.count, s.plan)
            assert not verify_plan(*args, s.count+1, s.plan)
            for i in (0, s.frames//2, s.frames-1):
                if s.parts(i):
                    q = s.runs(i, 0)
                    if q:
                        s.grid_at(i, 0, q-1)
            print(t.bit_length(), "parameter bits,", s.plan.method,
                  s.frames.bit_length(), "frame bits,", s.count.bit_length(), "count bits")


if __name__ == "__main__":
    main()
