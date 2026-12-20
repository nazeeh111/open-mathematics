"""Independent physical sweep of selected gap and ladder schedules.

Run with assertions enabled. This program expands the selected test cases.
Neither arithmetic verifier runs this audit.
"""
from collections import Counter
from math import gcd
from random import Random

from audit_turns import check
from gap_ladder import ladder, ladder_grids
from gap_return import gap_plan, gap_upper, verify_gap
from gap_schedule import GapSchedule
from turns import circle


def parameters(a, b):
    for m in range(3, a+1):
        tau, z = min((-i*b % a, i) for i in range(1, m))
        for beta in range(1, z):
            L, k = min((i*b % a, i) for i in range(1, beta+1))
            if z*L+k*tau != a:
                continue
            for h in range(1, (m-1)//z+1):
                q, left = divmod(m-h*z, k)
                F = q*L-h*tau
                if not left and 0 < F < b:
                    yield beta, m, h, k, z, q, L, tau, F


def family():
    rng = Random(9898)
    for a in range(4, 27):
        for ell in range(1, a):
            if gcd(ell, a) != 1:
                continue
            b = 4*a**3+ell
            for beta, m, h, k, z, q, L, tau, F in parameters(a, b):
                H = (beta+m)*b-F
                for D in sorted({1, ell, 2*ell, a-1, a, a+ell, 2*a,
                                 b-F-1, b-F, rng.randint(1, 2*a)}):
                    W = (800*a**4+1+rng.randrange(a))*b-D
                    yield (W, H, a, b), (beta, h, k, z, q, L, tau)


def replay(args):
    s = GapSchedule(*args)
    boxes = []
    for i in range(s.moves+1):
        for j in range(s.parts(i)):
            for k in range(s.runs(i, j)):
                g = s.grid_at(i, j, k)
                if g is not None:
                    boxes.append(g)
    check(*args, s.count, boxes)
    return len(boxes)


def compact():
    trials = boxes = sharp = 0
    for a in range(4, 16):
        for b in range(a+1, 4*a+1):
            if gcd(a, b) != 1:
                continue
            for beta, m, _, _, _, q, _, _, F in parameters(a, b):
                H = (beta+m)*b-F
                D = min(b-F, (b-1)//2)
                for w in (1, 2, D*pow(b, -1, a) % a or a):
                    x = w*b % a
                    if not 1 <= x <= b-F:
                        continue
                    W = (1+w*q+a)*b-x
                    args = W, H, a, b
                    p = ladder(*args)
                    assert p and p.lower <= gap_upper(*args)
                    gs = ladder_grids(*args)
                    check(*args, p.lower, gs)
                    boxes += len(gs)
                    sharp += p.lower == p.upper
                    trials += 1
    print(trials, "compact schedules,", boxes, "grids,", sharp, "with matching bounds")


def main():
    if not __debug__:
        raise RuntimeError("this audit requires assertions")
    compact()
    tested = total = 0
    shapes = set()
    sizes = Counter()
    gaps = Counter()
    for args, info in family():
        W, H, a, b = args
        p = gap_plan(*args)
        s = p.steps
        assert info == (p.beta, s.layers, s.k, s.z, s.q, s.L, s.tau)
        assert s.cost < s.L and 0 <= p.upper-p.lower <= 1
        assert p.board.product+p.error*b == W*H-p.upper*a*b
        assert W*H-p.lower*a*b == p.board.product+b*(p.move.cost+p.correction)
        assert verify_gap(*args, p.lower, p)
        old = circle(*args)
        if old:
            assert old.lower <= p.upper and old.upper >= p.lower
        tested += 1
        if p.lower < p.upper:
            slack = p.error-s.cutoff(p.board)
            gaps['full' if slack <= 0 else 'one' if slack == 1 else 'other'] += 1
        shape = (p.move.kind, s.q < s.copies, p.correction > 0, min(s.layers, 3),
                 s.k == 1 if s.layers == 1 else s.q == s.copies, s.k < s.r,
                 s.c > 1, p.move.kind == 'single' and not p.correction and
                 s.k > 1 and p.beta > s.k and p.beta % s.k == 0)
        if (a <= 14 or s.layers > 1) and shape not in shapes:
            shapes.add(shape)
            sizes[p.move.kind] += 1
            total += replay((9*H+5, 9*W+8, 9*b, 9*a))
    print(tested, "arithmetic cases,", len(shapes), "complete schedules,", total, "grids")
    print(sorted(sizes.items()), "Remaining counts by search", sorted(gaps.items()))
    for args in ((251000497, 2507, 5, 502), (2639180567, 6869, 7, 1374),
                 (114778052485, 76108, 12, 6919), (114778031728, 76108, 12, 6919)):
        p = gap_plan(*args)
        assert p.lower == p.upper
        print(args, p.lower, "tiles,", replay(args), "grids")


if __name__ == "__main__":
    main()
