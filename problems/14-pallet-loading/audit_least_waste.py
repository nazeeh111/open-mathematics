"""Independent checks of the minimum waste and the transfer on original requests."""

from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path
from random import Random

import quasilinear as plain
import waste_kernel as wk

import least_waste as lw


def require(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def footprint(problem, grids):
    W, H, a, b, n = problem
    rectangles = []
    occupied = 0
    for x, y, w, h, m, k in grids:
        require(all(type(z) is int for z in (x, y, w, h, m, k)))
        require((w, h) in ((a, b), (b, a)) and 0 < m and 0 < k)
        r = x + m * w
        t = y + k * h
        require(0 <= x < r <= W and 0 <= y < t <= H)
        rectangles.append((x, r, y, t))
        occupied += m * k
    active = []
    for x, r, y, t in sorted(rectangles):
        active = [s for s in active if s[0] > x]
        require(all(v <= y or t <= u for _, u, v in active), "overlap")
        active.append((r, y, t))
    require(occupied == n)


def profile(D, a, b):
    return frozenset(
        (i, j)
        for i in range(D // a + 1)
        for j in range(D // b + 1)
        if i * a + j * b <= D
    )


def shortest(S, c, d):
    fits = max(i * c + j * d for i, j in S)
    if profile(fits, c, d) == S:
        return fits
    return None


def pair(X):
    W, H, a, b, n = X
    return profile(W, a, b), profile(H, a, b)


def bruteforce(X):
    """Search placements on unit cells without profile identities or scaling."""
    W, H, a, b, n = X
    options = []
    for i in range(W * H):
        x = i % W
        y = i // W
        options.append(
            [
                (
                    sum(((1 << w) - 1) << (i + j * W) for j in range(h)),
                    (x, y, w, h, 1, 1),
                )
                for w, h in ((a, b), (b, a))
                if x + w <= W and y + h <= H
            ]
        )

    @lru_cache(None)
    def rec(free):
        if free == 0:
            return ()
        m = free & -free
        i = m.bit_length() - 1
        best = rec(free ^ m)
        for bits, tile in options[i]:
            if bits & free == bits:
                candidate = (tile,) + rec(free ^ bits)
                if len(candidate) > len(best):
                    best = candidate
        return best

    G = rec((1 << (W * H)) - 1)
    rec.cache_clear()
    return G


def small(stats):
    for W in range(1, 10):
        for H in range(1, W + 1):
            for a, b in [
                (1, 1),
                (1, 3),
                (2, 3),
                (2, 5),
                (3, 4),
                (3, 5),
                (4, 6),
                (4, 7),
                (5, 6),
            ]:
                G = bruteforce((W, H, a, b, 1))
                for n in range(1, W * H // (a * b) + 2):
                    X = wk.Instance(W, H, a, b, n)
                    actual = lw.decide(*X)
                    require(actual == (n <= len(G)), X, actual, len(G))
                    stats["decisions"] += 1
                    t = lw.reduce(*X)
                    if t is None:
                        continue
                    target = t.center
                    require(pair(X) == pair(target))
                    if actual:
                        require(not t.excluded and target.waste <= X.waste)
                        Z = tuple(lw.transfer_grid(X, target, g) for g in G[:n])
                        footprint(target, Z)
                        footprint(X, t.lift(Z))
                        stats["lifts"] += 1
                    elif t.excluded:
                        stats["area exclusions"] += 1
                    else:
                        stats["geometric exclusions"] += 1


def equivalences(stats):
    rng = Random(300409)
    for _ in range(650):
        a = rng.randint(1, 9)
        b = rng.randint(a, 12)
        W, H = (rng.randint(b, 22) for _ in (1, 2))
        n = rng.randint(1, W * H // (a * b) + 1)
        X = wk.Instance(W, H, a, b, n)
        t = lw.reduce(*X)
        C = t.center
        S, T = pair(X)
        require((S, T) == pair(C))
        for mult, U in (
            (1 << 50, t.unique(1 << 50)),
            (1 << 50, t.small_ratio(1 << 50)),
            (1, t.small_ratio()),
        ):
            require((S, T) == pair(U))
            require(gcd(U.a, U.b) == 1 and (max(U.W, U.H) * mult) < U.a * U.b)
            for F, w in zip((S, T), U[:2]):
                require(sum(i * U.a + j * U.b == w for i, j in F) == 1)
        if not t.excluded:
            require(C.waste <= wk.normalize(*X).waste)
        for c in range(1, 14):
            for d in range(c, 16):
                A = shortest(S, c, d)
                if A is None:
                    continue
                B = shortest(T, c, d)
                if B is None:
                    continue
                require(c >= C.a and d >= C.b and A >= C.W and B >= C.H)
                x = t.right.b * c - t.right.a * d
                y = t.left.a * d - t.left.b * c
                require(min(x, y) >= 1)
                P = t.left if x > y else t.right
                s, u = min(x, y), abs(x - y)
                require(A == s * C.W + u * P.W and B == s * C.H + u * P.H)
                k, m1, k1, m2, k2 = t.coefficients
                m, p = (m1, k1) if x > y else (m2, k2)
                require(A * B - n * c * d == s * s * k + u * u * p + s * u * m)
                if not t.excluded:
                    require(A * B - n * c * d >= k)
                stats["representatives"] += 1
        stats["profiles"] += 1


def wheels(stats):
    raw = bytes.fromhex(Path(__file__).with_name("least-wheel.hex").read_text("ascii"))
    for h, m in [(3, 2), (3, 5), (17, 44), (144, 233), (2**4096, 2**4096)]:
        X = lw.family(h, m)
        t = lw.reduce(*X)
        C = t.center
        require(C == (2 * h * h - 1, 2 * h * h - 1, h, h + 1, 4 * h * (h - 1)))
        require(C.waste == 1 and X.waste == (m - 1) ** 2 and not t.excluded)
        z = wk.reduce_pallet(*C).core
        require(z == (17, 17, 3, 4, 24))
        numbers = Counter()
        require(plain.encode(*C, lw.wheel(z.a, z.b), numbers) == raw)
        require(numbers["data bits"] == 92)
        for scale in (1, 2**131 + 1):
            W, H, a, b, n = X
            Y = (W * scale + scale // 2, H * scale + scale - 1, b * scale, a * scale, n)
            out = lw.decode(*Y, raw)
            require(out and len(out) == 4)
            footprint(Y, out)
            for bad in [raw[:-1], raw + b"\0", raw[:-1] + b"\1", b"", bytearray(raw)]:
                require(not lw.verify(*Y, bad))
                stats["rejections"] += 1
            stats["wheels"] += 1
        print(
            "wheel",
            tuple(v.bit_length() for v in X),
            "bits, waste bits",
            X.waste.bit_length(),
            flush=True,
        )
    for k in (2, 3, 4, 9, 17, 512, 2**4096):
        a, b = 3 * k + 1, 4 * k + 1
        X = wk.Instance(3 * k * b + 1, 4 * k * a - 1, a, b, 12 * k * k)
        t = lw.reduce(*X)
        require((t.center.a, t.center.b, t.center.waste) == (a - 3, b - 4, k - 1))
        require(t.coefficients == (k - 1, 2 * k - 2, k - 1, 0, 0))
        stats["isolated"] += 1


if __name__ == "__main__":
    stats = Counter()
    wheels(stats)
    equivalences(stats)
    print("profiles", dict(stats), flush=True)
    small(stats)
    print("PASS", dict(stats))
