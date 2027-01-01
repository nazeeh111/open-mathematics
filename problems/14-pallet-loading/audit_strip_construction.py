"""Construct Section 2 of long-strips.tex on the extra arithmetic branch.

The coordinates of all grids and all gaps are checked independently.
"""

from collections import Counter
from math import gcd
from random import Random
from itertools import product

stats = Counter()
rand = Random(392395401)


def require(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)


def check_grids(W, H, a, b, count, grids, holes):
    edges = []
    n = 0
    for x, y, w, h, i, j in grids:
        require((w, h) in ((a, b), (b, a)) and min(i, j) >= 1)
        edges.append((x, y, x + w * i, y + h * j))
        n += i * j
    require(n == count)
    require(W * H - count * a * b == sum(w * h for x, y, w, h in holes))
    edges.extend((x, y, x + w, y + h) for x, y, w, h in holes)
    active = []
    for x, y, r, t in sorted(edges):
        require(0 <= x < r <= W and 0 <= y < t <= H)
        active = [e for e in active if e[0] > x]
        for _, j, k in active:
            require(k <= y or t <= j, "overlap")
        active.append((r, y, t))


def split(W, H, a, b):
    p = a * b
    sa, sb = [1 if (W % m) * (H % m) <= (-W % m) * (-H % m) else -1 for m in (a, b)]
    Aa, Bb = sa * H % a, sb * H % b
    ca, cb = sa * W % a if Aa else 0, sb * W % b if Bb else 0
    Ka, Kb = ca * Aa, cb * Bb
    K = max(Ka, Kb) + (W * H - max(Ka, Kb)) % p
    z = u = v = 0
    if 0 < Bb < a and Ka * Kb:
        u, v = Aa // gcd(Aa, Bb), Bb // gcd(Aa, Bb)
        z = min(cb // u, ca // v)
        ca -= v * z
        cb -= u * z
    G = a * max(0, (cb - a) // a)
    A = []
    B = []
    if G:
        stats["coincident first gap"] += 1
        A.append((G, Bb, 1, False))
        B.append((G, Bb, sb, True))
    if z:
        stats["equal area paired stage"] += 1
        A.extend([(z, Aa, sa, True)] * v)
        B.extend([(z, Bb, sb, True)] * u)
    A.extend([(1, Aa, sa, True)] * ca)
    B.extend([(1, Bb, sb, True)] * (cb - G))
    if K > Ka + G * Bb:
        A.append((1, K - Ka - G * Bb, 1, False))
    B.extend([(1, b, 1, False)] * ((K - Kb) // b))
    require(sum(c * d for c, d, _, _ in A) == sum(c * d for c, d, _, _ in B) == K)
    stats["negative phase directions"] += int(sa < 0) + int(sb < 0)
    return A, B, K


def pieces(W, H, a, b):
    A, B, K = split(W, H, a, b)
    I = [[a, A, 0, 0], [b, B, 0, 0]]
    out = []
    while I[0][1]:
        d = min(L[0][1] - off for m, L, off, pos in I)
        bands = {}
        width = None
        for item in I:
            m, L, off, pos = item
            c, height, sign, primary = L[0]
            require(width in (None, c))
            width = c
            w = a * b // m

            def at(i):
                old = (H - sign * i) * pow(w, -1, m) % m
                new = (sign * i) * pow(w, -1, m) % m
                return (w * old, w * new) if sign == 1 else (w * new, w * old)

            early = pos if sign == 1 else (pos - c) % m
            bands[m] = (early, at(off), at(off + d))
            item[2] += d
            if item[2] == height:
                if primary:
                    item[3] = (pos + sign * c) % m
                item[2] = 0
                L.pop(0)
        out.append((width, d, bands))
    require(not I[1][1] and sum(c * d for c, d, _ in out) == K)
    require(len(out) * 4 < 17 * a and (7 * len(out) + 1) * a * b <= W)
    return out, K


def build(W, H, a, b):
    p = a * b
    u, v = H * pow(a, -1, b) % b, H * pow(b, -1, a) % a
    T = a * u + b * v
    require(H >= T + 2 * p)
    out, K = pieces(W, H, a, b)
    grids = []
    holes = []

    def move(start, end, y, height, width):
        span = end - start
        require(span >= 0)
        if not height or span == 0:
            return
        if width:
            h = p // width
            require(span % width == height % h == 0, "divisibility")
            grids.append((start, y, width, h, span // width, height // h))
        else:
            require(height % p == 0 and span >= p, "free strip")
            i = span * pow(a, -1, b) % b
            j = (span - a * i) // b
            require(j >= 0)
            if i:
                grids.append((start, y, a, b, i, height // b))
            if j:
                grids.append((start + a * i, y, b, a, j, height // a))

    def advance(stack, indices, target):
        level = 0
        for i, s in enumerate(stack):
            height, width, phase, X = s
            if i in indices:
                to = target if isinstance(target, int) else target(phase)
                move(X, to, level, height, width)
                s[3] = to
            level += height
        require(level == H)

    def state(stack):
        return tuple(x for n, w, c, x in stack for _ in range(n))

    initial = [0] * H
    for index, (c, d, bands) in enumerate(out):
        B = 7 * index * p
        qb, (e, l), (g, k) = bands[b]
        qa, (E, L), (G, M) = bands[a]
        early, late, after, last = e + E, l + L, g + G, k + M
        levels = [early + late, after + last, after + late + d, early + last - d]
        require(
            all(z <= H and (z - H) % p == 0 for z in levels), "mixed heights", levels, H
        )
        boundary = max(early, after + d)
        x = B + 3 * p + next(t for t in range(p) if t % b == qb and t % a == qa)
        j = next(t for t in range(p) if t % b == (qb + c) % b and t % a == qa)
        stack = [
            [e, b, qb, B + qb],
            [l, b, (qb + c) % b, B + (qb + c) % b],
            [E, a, qa, B + qa],
            [L, a, (qa + c) % a, B + (qa + c) % a],
            [boundary - early, 0, 0, B],
            [H - boundary - late, 0, 0, B],
        ]
        require(min(row[0] for row in stack) >= 0 and state(stack) == tuple(initial))
        advance(stack, [1, 2], B + j)
        stack[1], stack[2] = stack[2], stack[1]
        advance(stack, [2, 3, 4], x + c - 2 * p)
        stack[2:5] = [stack[4], stack[2], stack[3]]
        advance(stack, [0, 1, 2], x)
        advance(stack, [3, 4, 5], x + c)
        holes.append((x, boundary - d, c, d))
        stack = [
            [g, b, qb, x],
            [G, a, qa, x],
            [boundary - d - after, 0, 0, x],
            [k, b, (qb + c) % b, x + c],
            [M, a, (qa + c) % a, x + c],
            [H - boundary + d - last, 0, 0, x + c],
        ]
        require(min(row[0] for row in stack) >= 0)
        advance(stack, [2, 3, 4], x + c + p)
        stack[2:5] = [stack[3], stack[4], stack[2]]
        advance(stack, [1, 2], B + 6 * p + j)
        stack[1], stack[2] = stack[2], stack[1]
        advance(stack, range(6), lambda h: B + 7 * p + h)
        initial = state(stack)
    B = 7 * len(out) * p
    finish = [
        [a * u, b, W % b, B + W % b],
        [b * v, a, W % a, B + W % a],
        [H - T, 0, 0, B],
    ]
    require(state(finish) == tuple(initial), "end")
    advance(finish, range(3), W)
    check_grids(W, H, a, b, (W * H - K) // p, grids, holes)
    stats["layouts"] += 1
    stats["grid boxes"] += len(grids)
    stats["distinct gaps"] += len(holes)
    stats["tile count"] += (W * H - K) // p
    return K, grids


def main():
    for a, b in [
        (3, 7),
        (4, 7),
        (5, 6),
        (5, 9),
        (5, 17),
        (7, 12),
        (11, 13),
        (14, 33),
        (19, 47),
        (24, 53),
        (29, 120),
    ]:
        p = a * b
        g = (a - 1) * (b - 1)
        residues = [
            a * i + b * j
            for i, j in product(range(b), range(a))
            if a * i + b * j < 2 * g - p
        ]
        for t in sorted(set(residues), key=lambda t: rand.random())[:8]:
            h = 2 * p + t
            lo = (400 * a * p * p + h - 1) // h
            for w in [lo, lo + 1, lo + p - 1] + [
                lo + rand.randrange(p) for _ in range(5)
            ]:
                require(h < p + 2 * g and w * h >= 400 * a * p * p)
                build(w, h, a, b)
        print("validated", a, b, dict(stats), flush=True)
    print("PASS", dict(stats))


if __name__ == "__main__":
    main()
