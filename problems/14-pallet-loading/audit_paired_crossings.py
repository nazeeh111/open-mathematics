"""Independent geometric and arithmetic checks for paired-crossings.tex.

Visit actual markers on small boards, including very long tiles.
The final two sweeps test every tile on a scaled, axis-exchanged
original input with remainders on both walls.
"""
from collections import Counter
from math import gcd
from random import Random

from audit_turns import check
from multiples import bounds, verify
from paired_crossings import Pair, applies


def intervals(w, i):
    ranks = {}
    x = 0
    vertical = {"E": [], "L": []}
    order = []
    for name, n, start, shift in w.word(i):
        assert n >= 0
        if name in vertical:
            if n:
                vertical[name].append((x, x+n*w.a))
            x += n*w.a
            continue
        for j in range(n):
            index = start+(n-j-1 if name == "R" else j)
            assert 0 <= index < w.widths[name] and (name, index) not in ranks
            ranks[name, index] = (x+j*w.b, shift)
        x += n*w.b
        if not order or order[-1] != name:
            order.append(name)
    assert "".join(order) == "CAMBR" and len(ranks) == w.s
    assert x == (w.a+w.s)*w.b
    return vertical, ranks


def sweep(w):
    """Compare the two actual sections that occupy each marker row."""
    old, before = intervals(w, -1)
    assert all(phase == 0 for x, phase in before.values())
    empty = 0
    for i in range(w.last+1):
        new, after = intervals(w, i)
        occupied = old["L"]+new["E"]
        for rank, (x, v) in before.items():
            z, t = after[rank]
            phase = (w.mark(i)-v) % w.a
            if t == v+1:
                assert phase == 0 and rank[0] in ("C", "M", "R")
            elif t == v-1:
                assert phase == w.a-1 and rank[0] in ("A", "B")
                occupied.extend(((x, x+w.b), (z, z+w.b)))
            else:
                assert t == v
                if phase not in (0, w.a-1):
                    assert x == z
                origin = x if phase else z
                occupied.append((origin, origin+w.b))
        right = 0
        for x, z in sorted(occupied):
            assert right <= x < z, (w, i, right, x, z)
            empty += x-right
            right = z
        empty += (w.a+w.s)*w.b-right
        old, before = new, after
    assert empty == w.b and not old["E"]
    assert all((w.height-phase) % w.a == 0 for x, phase in before.values())


def profiles(stats):
    """Test the height rule, including the preceding constructions."""
    for u in range(5, 121):
        for r in range(1, u):
            if gcd(u, r) != 1:
                continue
            for j in (1, 2, 3, 4, 5, 7, 11, 27, 100):
                t = u*j+pow(r, -1, u)
                a, m = t+u, r*t//u
                s = m+r
                if not (1 <= s <= a-2):
                    continue
                assert s*t == m*a+1
                for d in (2*u-1+u%2, 2*u+3, 2*u+10**7):
                    b = d*a+1
                    ell = max(1, min(m, u))
                    walls = {ell}
                    if d == 2*u-1+u%2:
                        walls.update((max(1, ell-1), ell+1))
                    for periods in sorted(walls):
                        W, H = (a+s)*b, (periods*a+t)*b
                        top = W*H//(a*b)
                        upper, plan = bounds(W, H, a, b)
                        exact = top-int(periods < ell)
                        assert upper == plan.count == exact
                        assert verify(W, H, a, b, exact, plan)
                        assert not verify(W, H, a, b, exact+1, plan)
                        stats["threshold decisions"] += 1
                        if plan.mode == "paired":
                            stats["paired decisions"] += 1


def balances(w, stats):
    """Sample cumulative counters at the ends and at intermediate pairs."""
    h, k, d = w.h, w.k, w.d
    assert min(w.left, w.right, w.final_mid()) >= 0
    assert w.mid_steps(w.u-1) == w.t*k
    assert w.left_steps(h) == w.alpha*w.t
    assert w.right_steps(h-1+w.odd) == w.gamma*w.t
    if w.odd:
        assert min(w.phi-d+1, w.rad, w.x, w.y, w.right-1) >= 0
        assert w.G(1) >= d*(k+1)
        assert w.x >= w.z or w.mid_steps(1) % k == 0
        assert w.L(1) <= w.phi and w.R(1) <= w.G(1)
    for i in {1, 2, 3, 4, h//2, h-2, h-1, h}:
        if w.odd < i <= h:
            assert w.mid_steps(2*i-1) % k == 0
            assert w.mid_steps(2*i-1) >= w.mid_steps(2*i-2)
            assert w.F(i-1) >= max(w.L(i-1), w.L(i))
            assert w.G(i) >= w.R(i-1)
            assert w.middle_odd(i) >= 0
            assert w.left_steps(i) >= w.left_steps(i-1)
            if 2*i < w.u:
                assert w.F(i) >= w.L(i) and w.G(i) >= w.R(i)
                assert w.right_steps(i) >= w.right_steps(i-1)
                assert w.middle_even(i) >= 0
                assert w.mid_steps(2*i) >= w.mid_steps(2*i-1)
    stats["balance profiles"] += 1


def audit():
    stats = Counter()
    for u in range(5, 19):
        for r in range(3, u):
            if gcd(u, r) != 1:
                continue
            for j in (1, 2, 3, 6, 8):
                t = u*j+pow(r, -1, u)
                for d in (2*u-1+u%2, 2**134+7):
                    param = t+u, d, r*t//u+r, t
                    if applies(*param):
                        w = Pair(*param)
                        sweep(w)
                        balances(w, stats)
                        stats["marker rows"] += w.last+1
                        stats["full schedules"] += 1
    rng = Random(55)
    for _ in range(2000):
        u = rng.getrandbits(170)+8
        r = rng.randint(u*2//3, u-1)
        if gcd(u, r) == 1:
            t = u*rng.getrandbits(50)+pow(r, -1, u)
            param = t+u, 2*u+rng.getrandbits(200), r*t//u+r, t
            if applies(*param):
                balances(Pair(*param), stats)
                stats["large profiles"] += 1
    print("Marker tests passed", dict(stats), flush=True)
    profiles(stats)
    print("Threshold tests passed", dict(stats), flush=True)
    for W, H, a, b, n in ((34839, 114219, 44, 441, 205075),
                          (56648, 213160, 53, 584, 390123)):
        args = 11*H+7, 11*W+3, 11*b, 11*a
        high, plan = bounds(*args)
        assert high == plan.count == n and verify(*args, n, plan)
        assert plan.transpose and plan.mode == "paired"
        assert not verify(*args, n+1, plan)
        check(*args, n, [plan.tile_at(i) for i in range(n)])
        print(*args, n, flush=True)
        stats["tiles"] += n
    for name in sorted(stats):
        print(name, stats[name])


if __name__ == "__main__":
    audit()
