"""Direct packet sweeps and arithmetic checks for staggered-rows.tex.

Run with the sibling cyclic.py on the import path. Add --comparison to
also replay sample_split and scale_bounds. The sweep uses a=s+1,b=s+2.
Their endpoint order is the same for all 0<s(b-a)<a.
"""

import argparse
import re
from dataclasses import replace
from itertools import combinations, pairwise
from pathlib import Path

from cyclic import Grid, verify_grids

from general_lanes import (
    Plan,
    Schedule,
    _Chain,
    _packet,
    _strict,
    decide,
    thresholds,
    track_lower,
    verify,
)


def check(f, s, t, d, packet, x=0, y=0, n=0, last=False):
    a, b = s + 1, s + 2
    H = f * a + s * b
    events = {}
    for i in range(t):
        h = v = 0
        for j in range(f + s):
            B, count, off = packet(i, j)
            assert v == count and type(B) is bool and type(off) is int, (i, j, v, count)
            events.setdefault(h, []).append((i, off, off + int(B)))
            v += B
            h += b if B else a
        assert v == s and h == H
    live = [0] * t
    for z in sorted(events):
        for i, l, r in events[z]:
            live[i] = (l, r)
        assert all(u[1] <= v[0] for u, v in pairwise(live)), (z, live)
        assert live[0][0] >= int(n > 0 and z < (s + 1 - x) * a), (z, live)
        assert live[-1][1] <= d + int(n > 0 and not last and z < (s + 1 - y) * a), (
            z,
            live,
        )


def params(s, h, r, n, x, y, last):
    f = r * (s + 1) - h
    try:
        check(
            f,
            s,
            (r + 1) * n - 1 - int(last),
            n,
            lambda i, j: _packet(r, s, h, x, y, n, last, i, j),
            x,
            y,
            n,
            last,
        )
    except Exception:
        print("FAILED", s, h, r, n, x, y, last)
        raise


def direct(R=5, S=10):
    count = 0
    for s in range(2, S + 1):
        for h in range(1, s):
            for r in range(2, R + 1):
                for n in range(1, r + 1):
                    for x in range(h):
                        for y in range(h):
                            if n * h <= x + s - y:
                                params(s, h, r, n, x, y, False)
                                count += 1
                                if not y:
                                    params(s, h, r, n, x, y, True)
                                    count += 1
    print("direct", count, flush=True)


def schedules(R=4, S=10):
    count = 0
    for s in range(2, S + 1):
        for h in range(1, s):
            for r in range(2, R + 1):
                f = r * (s + 1) - h
                for t in list(range(1, 30)) + [2 * (r + 1) ** 2, 5 * (r + 1) ** 2]:
                    p = Schedule(f, s, t)
                    assert p.d >= p.lower >= track_lower(f, s, t)
                    eta = (r + 1) * h - s
                    if eta >= 0 and (h <= r * eta or eta % (h - r * eta) == 0):
                        assert p.d == p.lower == track_lower(f, s, t)
                    check(f, s, t, p.d, p.at)
                    count += 1
    print("schedules", count, flush=True)


def chains():
    count = 0
    for r in range(2, 6):
        for n in range(1, 6):
            for g in range(n + 1, r * n + 2):
                # Limiting shift s/h=K-n/g, including unreduced ratios.
                h = g
                s = (r + 1) * h - n
                f = r * (s + 1) - h
                z = _Chain(r, s, h, g, n)
                t = (r + 1) * z.d - g
                check(f, s, t, z.d, z.at)
                count += 1
    print("Chains", count, flush=True)


def words():
    """Exercise the marking and cover arguments by literal enumeration."""
    count = marked = 0
    for r in range(2, 6):
        K = r + 1
        for s in range(2, 9):
            L = s + 1
            for h in range(1, s):
                f = r * L - h
                if f + s > 20:
                    continue
                marks = {
                    (ell * L - x, (r - ell) * h + x)
                    for ell in range(K)
                    for x in range(h + 1)
                }
                for choice in combinations(range(f + s), s):
                    if s > K * h:
                        assert (
                            sum((i - j, j) in marks for j, i in enumerate(choice)) <= 1
                        )
                        marked += 1
                    count += 1
                # Minimum total cost of reaching each actual A endpoint.
                endpoints = {0: 0}
                for u in sorted(
                    i * L + j * (L + 1) for i in range(f) for j in range(s + 1)
                ):
                    j = u % L
                    i = (u - j) // L - j
                    cost = r + int((i + 1) % L == 0)
                    old = min(
                        (v for e, v in endpoints.items() if e >= u), default=10**9
                    )
                    endpoints[u + L] = old + cost
                assert endpoints[f * L + s * (L + 1)] >= r * (f + s + 2)
    print("Words", count, "in marking range", marked, flush=True)


CASES = (
    (8242, 800, 55, 61, 1965, 9, 5, 15, 6, 7, 7),
    (4433, 538, 37, 41, 1572, 9, 5, 12, 5, 5, 5),
    (5855, 635, 41, 45, 2015, 10, 5, 13, 5, 5, 5),
    (35603, 2494, 106, 113, 7413, 15, 8, 21, 8, 8, 8),
    (226011, 10128, 277, 289, 28594, 23, 13, 34, 13, 13, 13),
    (1468617, 22747, 721, 757, 61207, 20, 11, 97, 37, 37, 37),
    (27281, 1223, 91, 101, 3630, 9, 4, 30, 11, 11, 11),
    (244451, 12233, 281, 291, 36570, 28, 15, 30, 11, 11, 11),
    (57088, 3031, 141, 151, 8127, 14, 7, 27, 10, 10, 10),
    (53074, 4130, 127, 133, 12977, 21, 11, 19, 7, 7, 7),
    (262274, 9005, 305, 321, 24123, 19, 10, 43, 16, 16, 17),
)


def boards(comparison):
    for W, H, a, b, n, f, s, t, E, D, F in CASES:
        q = f
        assert n == t * (q * f + (q + 1) * s)
        assert E == -(-(s + 1) * t // (f + s + 1))
        base = t * q * b
        assert W == base + F and H == f * a + s * b
        p = thresholds(W, H, a, b, n)[0]
        assert (p.lower, p.upper) == (base + D, W)
        assert p.minimum == (W if D == F else None)
        if D < F:
            assert decide(base + D, H, a, b, n) is None
        for flip in (False, True):
            U, V = (H, W) if flip else (W, H)
            args = (U, V, a, b, n)
            plan = decide(*args).witness
            assert plan.transpose == flip and verify(*args, plan)
            fail = (H, base + D - 1) if flip else (base + D - 1, H)
            assert decide(*fail, a, b, n).upper == n - 1
            assert not verify(*fail, a, b, n, plan)
            assert verify(7 * U + 2, 7 * V + 5, 7 * b, 7 * a, n, plan)
            assert decide(7 * U + 2, 7 * V + 5, 7 * b, 7 * a, n).witness == plan
            assert not verify(*args, replace(plan, q=0))
            assert not verify(*args, replace(plan, transpose=1))
            assert not verify(*args, replace(plan, schedule=Schedule(f, s, t - 1)))
            if t <= 34:
                packets = [plan.packet(i, j) for i in range(t) for j in range(f + s)]
                assert verify_grids(*args, packets)
                if n < 3000:
                    tiles = [
                        Grid(g.x + j * g.w, g.y + k * g.h, g.w, g.h, 1, 1)
                        for g in packets
                        for k in range(g.rows)
                        for j in range(g.columns)
                    ]
                    assert len(tiles) == n
                    for i, tile in enumerate(tiles):
                        assert plan.tile(i) == tile
            for i in (-1, n, True):
                try:
                    plan.tile(i)
                except IndexError:
                    pass
                else:
                    raise AssertionError(i)
        extra = min(b - a, a - s * (b - a)) - 1
        assert decide(W, H + extra, a, b, n).witness == p
        if comparison:
            from sample_split import fits
            from scale_bounds import orientations

            a0 = base + E, H, a, b, n
            k = f * t * q
            assert fits(*a0, k)
            x, y = orientations(*a0)
            assert x <= k <= y
        print(
            "Board", W, H, a, b, n, "degree, necessary, sufficient", E, D, F, flush=True
        )
    assert decide(37, 30, 3, 8, 46) is None
    assert decide(1, 1, 1, 1, 1) is None


def huge():
    # Direct reading where traversal is infeasible.
    w = 2**600 + 1
    for r, s, h, t in (
        (53, 153, 5, w**2),
        (3, 27, 19, w),
        (2, 5, 2, w),
        (2, 13, 5, w * w),
        (2, 21, 8, w),
        (2, 73, 28, w),
    ):
        f = r * (s + 1) - h
        z = Schedule(f, s, t)
        u = z.d
        a, b = u * f + 1, u * (f + 1) + 1
        W, H = t * f * b + z.d, f * a + s * b
        n = t * (f * f + (f + 1) * s)
        args = W, H, a, b, n
        plan = decide(*args).witness
        assert plan.schedule == z and verify(*args, plan)
        assert not decide(plan.lower - 1, H, a, b, n).fits
        for j in (0, 1, t // 3, t // 2, t - 1):
            for i in (0, f // 2, s, f, f + s - 1):
                rect = plan.packet(j, i)
                assert (
                    0 <= rect.x <= W - rect.w * rect.columns
                    and 0 <= rect.y <= H - rect.h
                )
                if i + 1 < f + s:
                    assert plan.packet(j, i + 1).y == rect.y + rect.h
        for i in (0, n // 2, n - 1):
            rect = plan.tile(i)
            assert 0 <= rect.x <= W - rect.w and 0 <= rect.y <= H - rect.h
        print("Large board, bit lengths", *(v.bit_length() for v in args), flush=True)
    for r, s, h in ((w, 7 * w, 7), (w, 2 * w + 3, 2), (2, 5 * w + 3, 2 * w + 1)):
        z = Schedule(r * (s + 1) - h, s, w**2)
        p = z.at(z.t // 2, z.f // 2)
        assert 0 <= p[1] <= s and 0 <= p[2] <= z.d - int(p[0])
    print("Three schedules with parameters exceeding 600 bits", flush=True)


def prices():
    """Check ordinary disjoint rows at general primitive price ratios."""
    seen = 0
    for f, s, t in ((9, 5, 15), (10, 5, 13), (15, 8, 21), (23, 13, 34), (9, 4, 30)):
        z = Schedule(f, s, t)
        for jump, delta in ((2, 1), (3, 2)):
            q = jump * f + 1
            p = q + jump
            u = 2 * z.lower - 1 if jump == 2 else 6 * z.lower + 1
            a = (q * u + delta) // jump
            b = a + u
            assert p * a - q * b == delta
            H = f * a + s * b
            base = t * q * b
            W = base + z.d * delta
            N = t * (q * f + p * s)
            plan = decide(W, H, a, b, N).witness
            assert (plan.p, plan.q) == (p, q)
            assert verify(W, H, a, b, N, plan)
            assert not decide(plan.lower - 1, H, a, b, N).fits
            for i in range((plan.lower - 1) // a + 1):
                j = (plan.lower - 1 - i * a) // b
                assert q * i + p * j <= p * q * t
                if q * i + p * j == p * q * t:
                    assert i % p == 0 and j % q == 0 and i // p < z.lower
                seen += 1
    print("Disjoint rows under ten price choices", seen, flush=True)


def figures():
    """Match every packet in the three full diagrams to a direct lookup."""
    source = Path(__file__).with_name("staggered-rows.tex").read_text()
    sections = source.split(r"\begin{figure}")[1:]
    count = 0

    def read(section, f, s, t, a, b, packet):
        nonlocal count
        tiles = []
        for color, x, y, w, h, n in re.findall(
            r"\\packetrow\{(upright|across)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}",
            sections[section],
        ):
            x, y, w, h, n = map(int, (x, y, w, h, n))
            assert (w, h) == ((5, b) if color == "upright" else (4, a))
            tiles.extend((x, y + l * h, w, h) for l in range(n))
        assert len(tiles) == t * (f + s)
        for i in range(t):
            for j in range(f + s):
                B, prior, off = packet(i, j)
                assert tiles[i * (f + s) + j] == (
                    i * 4 + off,
                    j * a + prior * (b - a),
                    4 + int(B),
                    b if B else a,
                )
                count += 1

    read(0, 9, 5, 15, 55, 61, Schedule(9, 5, 15).at)
    read(2, 15, 5, 7, 6, 7, lambda i, j: _packet(3, 5, 3, 2, 1, 2, False, i, j))
    read(3, 15, 8, 21, 9, 10, Schedule(15, 8, 21).at)
    print("Figure packets", count, flush=True)


def strict_sweeps():
    # Check every truncation pattern for the K=3 and K=4 exceptional blocks.
    layouts = 0
    for K in range(3, 7):
        r = K - 1
        for u in range(2):
            h = K * u + 1
            J = r * u + 1
            s = K * h + J
            f = r * (s + 1) - h
            V = K * K + r
            for g in range(2, K + 1):
                d = (K + 1) * g - 1
                t = K * d - g
                check(
                    f,
                    s,
                    t,
                    d,
                    lambda i, j, K=K, h=h, J=J, g=g: _strict(K, h, J, g, g - 1, i, j),
                )
                layouts += 1
            if K <= 4:
                for d in range(1, 2 * V + 1):
                    t = d * K * (V - 1) // V
                    z = Schedule(f, s, t)
                    assert z.lower == z.d == d
                    # The early unshifted blocks with u=0 already exercise all remainders.
                    if not u and d >= V:
                        check(f, s, t, d, z.at)
                        layouts += 1
    for K in (3, 17, 2**500 + 1):
        r = K - 1
        j = 2**300
        h = K * j + 1
        s = K * h + r * j + 1
        V = K * K + r
        z = Schedule(r * (s + 1) - h, s, K * (V - 1) * 2**9 - 1)
        assert z.d == V * 2**9 == z.lower
        for lane in (0, z.t // 2, z.t - 1):
            for index in (0, z.f // 2, z.f + s - 1):
                wide, prior, offset = z.at(lane, index)
                assert 0 <= prior <= s - int(wide) and 0 <= offset <= z.d - int(wide)
    print("Exceptional layouts", layouts, flush=True)


def extensions():
    """All integer caps through two full blocks and geometric checks at cuts."""
    trials = layouts = 0
    for K in range(3, 9):
        for h in range(1, 13):
            for J in range(1, h + 1):
                if K * J > (K - 1) * h + 1:
                    continue
                s = K * h + J
                f = (K - 1) * (s + 1) - h
                V = (K * s - 1) // h
                size = K * (V - 1)
                for budget in range(1, 2 * V + 1):
                    complete, rest = divmod(budget, V)
                    feasible = K * budget - K * complete
                    if rest:
                        feasible -= 1 + rest * h // s
                    for t in (feasible, feasible + 1):
                        z = Schedule(f, s, t)
                        assert (z.d <= budget) == (t == feasible)
                        assert z.lower <= z.d
                        if (K * J - 1) % h == 0 or t <= size:
                            assert z.d == z.lower
                        trials += 1
    for K, h, J, t in (
        (3, 2, 1, 27),
        (3, 2, 1, 28),
        (3, 2, 1, 54),
        (3, 3, 2, 19),
        (3, 3, 2, 46),
        (3, 5, 2, 27),
        (4, 3, 1, 47),
        (4, 7, 2, 49),
        (4, 2, 1, 47),
        (4, 3, 1, 65),
        (4, 3, 1, 66),
        (4, 3, 1, 133),
        (4, 3, 2, 101),
        (5, 2, 1, 86),
    ):
        s = K * h + J
        f = (K - 1) * (s + 1) - h
        z = Schedule(f, s, t)
        check(f, s, t, z.d, z.at)
        layouts += 1
    print("Additional cap tests", trials, "additional sweeps", layouts, flush=True)


def scope():
    plan = Plan(5, 6, 3, 1, Schedule(5, 2, 1), False)
    assert verify(15, 37, 5, 6, 11, plan)
    assert verify_grids(10, 37, 5, 6, 11, [Grid(0, 0, 5, 6, 2, 6)])
    assert not thresholds(15, 37, 5, 6, 11)
    assert plan.minimum is None
    try:
        _ = plan.lower
    except ValueError:
        pass
    else:
        raise AssertionError("No pricing proof exists here")
    marks = (40, 122, 204, 278, 352, 426, 500)
    starts = [37 * i for i in range(10)] + [538 - 41 * j for j in range(1, 5)]
    assert min(sum((u - v) % 538 < 205 for u in marks) for v in starts) == 3
    print("Verified unpriced witness and all fourteen circular shifts", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--comparison", action="store_true")
    p.add_argument(
        "--chains", action="store_true", help="also sweep large individual chains"
    )
    args = p.parse_args()
    scope()
    boards(args.comparison)
    extensions()
    strict_sweeps()
    prices()
    figures()
    words()
    huge()
    direct()
    schedules()
    if args.chains:
        chains()
