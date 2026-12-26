"""Independent replay by chronological paths and recursive chord bounds.

The only shared input is flow.txt. Use exact integers throughout. A true
edge weight is enclosed before, rather than after, the rank is chosen.
"""

from functools import lru_cache
from math import comb
from pathlib import Path

K, N, M = 5, 29, 24
L = 9195336709212166017851353815576491441127
Q = 10**40
D = 10**34  # denominator of all coordinates on an adaptive interval grid
P = 10**15  # precision of edge enclosures
R = 24 * 10**11  # common denominator for all independent profiles
A, B = 122339, 122340  # distances in units 10^-8
I = (2514 * D // 10000, 2524 * D // 10000)
J = (2494 * D // 10000, 2504 * D // 10000)
C1, C2 = (1, 4, 7, 10, 13), (1, 4, 7, 10, 14)


@lru_cache(maxsize=4096)
def top(n, x, d):
    # Numerator of the reward of the best K of n binary offers.
    assert 0 <= x <= d
    return sum(
        min(K, j) * comb(n, j) * x**j * (d - x) ** (n - j) for j in range(1, n + 1)
    )


def chords(n, w, rows, forced, r, fee, intervals):
    # rows give the selection, rejection numerators over w. The gap
    # evaluated at x/D is in units 1/(Q*d^n*w), d = D.
    assert all(min(s, t) >= 0 for s, t in rows) and min(forced, fee) >= 0
    u = Q * D ** (n - 1)
    z = n * (n - 1) * comb(n - 2, K - 1)

    def gap(x):
        price = sum(min(D * s, x * (s + t)) for s, t in rows)
        return u * (price + (forced - fee) * x) - r * w * top(n, x, D)

    work = [(a, b, gap(a), gap(b)) for a, b in intervals]
    leaves = 0
    while work:
        a, b, l, h = work.pop()
        assert 0 <= a < b <= D and min(l, h) >= 0
        # On [a/D,b/D], -B'' <= z*(b/D)^(K-1)*(1-a/D)^(n-1-K).
        # Twice the interpolation error is bounded by cur*t*(1-t).
        cur = r * w * z * b ** (K - 1) * (D - a) ** (n - 1 - K) * (b - a) ** 2
        if 2 * max(l, h) >= cur or 8 * min(l, h) >= cur:
            leaves += 1
        else:
            m = (a + b) // 2
            assert a < m < b
            v = gap(m)
            work.extend(((a, m, l, v), (m, b, v, h)))
    return leaves


def check_long():
    words = Path(__file__).with_name("flow.txt").read_text(encoding="ascii").split()
    k, n, s, c, *raw = map(int, words)
    assert (k, n, s) == (K, N, 10**50) and c > 0 and len(raw) == 4 * M * K
    key = lambda i: (1 + i // M, 1 + i % M)
    rates = {key(i): p for i, p in zip(raw[::4], raw[1::4])}
    order = list(rates)
    assert set(order) == set(map(key, range(K * M)))
    assert 0 < min(rates.values()) and max(rates.values()) < s
    # Forward propagation in chronological order. Include both suffixes.
    w = s**N
    now = {(K, M): w}
    force = 0
    mass = {}
    for remaining in range(N, 0, -1):
        nxt = {}
        for (j, b), m in now.items():
            assert j + b == remaining and m > 0
            if not b:
                force += m
                a = m
            elif not j:
                a = 0
            else:
                a, f = divmod(m * rates[j, b], s)
                assert f == 0
                mass[j, b] = (a, m - a)
            if a:
                nxt[j - 1, b] = nxt.get((j - 1, b), 0) + a
            if m > a:
                nxt[j, b - 1] = nxt.get((j, b - 1), 0) + m - a
        now = nxt
    assert now == {(0, 0): w} and set(mass) == set(order)
    assert force + sum(y for y, _ in mass.values()) == K * w
    print(
        "Long-horizon lower bound by chords",
        chords(N, w, list(mass.values()), force, L, 0, [(0, D)]),
        "leaves",
    )

    # Evaluate the dual objective on each type of edge from its definition.
    q = raw[2::4]
    increments = [u - v for u, v in zip(raw[3::4], raw[7::4] + [0])]
    assert min([c] + increments) > 0 and len(increments) == len(order)
    assert all(s < 10**17 * t < 10**17 * s - s for t in q)
    weights = [z * t for z, t in zip(increments, q)]
    bonus = c * s + sum(weights)
    scores = {
        r: (
            c * s + sum(weights[:i]) + s * sum(increments[i:]),
            c * s + sum(weights[:i]),
        )
        for i, r in enumerate(order)
    }
    best = {(K, M): 0}
    for remaining in range(N, 0, -1):
        nxt = {}
        for (j, b), v in best.items():
            assert remaining == j + b
            plus, minus = scores.get((j, b), (bonus, 0))
            if j:
                nxt[j - 1, b] = max(nxt.get((j - 1, b), 0), v + plus)
            if b:
                nxt[j, b - 1] = max(nxt.get((j, b - 1), 0), v + minus)
        best = nxt
    z = N * c * w + sum(h * top(N, t, s) for h, t in zip(increments, q))
    slack = Q * w * best[0, 0] - L * s * z
    assert 0 <= slack < s * z and slack * 10**32 < Q * s * w * min([c] + increments)
    # Secant error divided by the step plus half the curvature times
    # the step. Compare two feasible flows at two consecutive cuts.
    assert 4 * (10**3 + N * (N - 1) * 5) + 4 < 10**5  # units of 10^-18
    print("Forward path maximum and coordinate error bound verified")

    def bounds(v, tol):
        return v * P // w - tol, (v * P + w - 1) // w + tol

    return {
        key: (bounds(a, 100), bounds(b, 200)) for key, (a, b) in mass.items()
    }, bounds(force, 100)


def route(mass, d):
    # A selection moves to b-1 exactly when the deletion is still
    # ahead. On a rejection the equality case deletes the edge.
    result = {}
    for j, b in mass:
        result[j, b, 1] = (j, b - int(d <= b))
        result[j, b, 0] = None if d == b else (j, b - int(d < b))
    return result


def template(move, cut):
    line = {}
    for (j, b, a), cell in move.items():
        if cell is None:
            continue
        _, h = cell
        if h <= cut[j - 1]:
            line[j, b, a] = 1
        elif a:
            line[j, b, a] = 0
    return line


def price(mass, forced, line, x, side):
    return forced[side] * x + sum(
        mass[j, b][1 - a][side] * (x if linear else D)
        for (j, b, a), linear in line.items()
    )


def plan(delta, theta, d):
    weights = [R // M] * M
    take = delta * (R // 10**8)
    weights[1] -= take
    weights[14] += take * theta // 1000
    weights[d - 1] += take * (1000 - theta) // 1000
    assert sum(weights) == R and min(weights) >= 0
    assert sum(abs(v - R // M) for v in weights) == 2 * take
    return weights


def move_edges(mass, force, maps, weights):
    out = {}
    first = R * force[0]
    for move, w in zip(maps, weights):
        for (j, b, a), cell in move.items():
            if cell is None:
                continue
            lo, hi = mass[j, b][1 - a]
            if cell[1] == 0:
                assert a == 1
                first += lo * w
            else:
                row = out.setdefault(cell, [0, 0, 0, 0])
                row[2 * a] += lo * w
                row[2 * a + 1] += hi * w
    assert len(out) == K * (M - 1)
    for (j, b), (r, s, y, z) in out.items():
        for (l, h), cut in ((I, C1), (J, C2)):
            if b <= cut[j - 1]:
                assert (D - h) * y > h * s
            else:
                assert (D - l) * z < l * r
    return [(row[2], row[0]) for row in out.values()], first


def certify():
    mass, forced = check_long()
    maps = [route(mass, d) for d in range(1, M + 1)]
    for (start, end), cut, rank in ((I, C1, 15), (J, C2, 16)):
        lines = [template(z, cut) for z in maps]
        # Equality tested coefficient by coefficient, for arbitrary flows.
        assert all(t == lines[-1] for t in lines[rank - 1 :])

        def bounds(x, side, lines=lines):
            return [price(mass, forced, t, x, side) for t in lines]

        for x in (start, end):
            lo, hi = bounds(x, 0), bounds(x, 1)
            if cut == C1:
                assert min(lo[:1] + lo[2:]) > hi[1]
                assert lo[-1] > max(hi[:14])
            else:
                assert lo[-1] > hi[14]
        x = (25184313 if cut == C1 else 24994800) * D // 10**8
        assert start < x < end
        hi = bounds(x, 1)

        def fails(weights, drop=0, hi=hi, x=x):
            p = sum(r * t for r, t in zip(weights, hi))
            assert Q * D ** (N - 2) * p < (L - drop) * top(N - 1, x, D) * P * R

        if cut == C1:
            fails(plan(0, 0, 24), 3 * Q // 100000)
            fails(plan(A, 0, 24))
        else:
            for delta in (A, B):
                fails(plan(delta, 630, 24))
    print("Two exposed sets of ranks and all strict upper tests verified")
    size = 0
    for d in range(16, M + 1):
        for theta in (0, 629, 630):
            for delta in (A, B):
                rows, force = move_edges(mass, forced, maps, plan(delta, theta, d))
                pairs = [(0, J[0]), (J[1], I[0]), (I[1], D)]
                if theta <= 629:
                    pairs.append(J)
                if delta == B:
                    pairs.append(I)
                size += chords(N - 1, P * R, rows, force, L + 1, P * R // 10**10, pairs)
    print("All short-horizon lower tests verified on", size, "chord intervals")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    certify()
