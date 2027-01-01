"""Verify both first-column lower families against the kernel and physical grids."""

from itertools import combinations
from math import comb, gcd, isqrt

from waste_kernel import (
    Grid,
    Instance,
    check_grids,
    deficit,
    reduce_pallet,
    width_threshold,
)

from sample_columns import need


def audit(a, b, tail, enumerate_orders=False):
    P = a * b
    M = 2 * (isqrt(a) // 2)
    u, v = M * b // 2 + int(tail == a), M * a // 2 + int(tail == b)
    W, H = (M + 1) * P + 1, M * P + tail
    n, K = divmod(W * H, P)
    z = Instance(W, H, a, b, n)
    need(K == tail and gcd(a, b) == 1)
    need(deficit(z, a) <= K and deficit(z, b) <= K)
    need(width_threshold(H, a, b, K) > (K + 1) * P > W)
    answer = reduce_pallet(*z)
    need(answer.core == z and answer.reason == "core", answer)
    mult = pow(a, -1, b)
    rem = (M * P + 1 - a * mult) // b
    need(mult * a + rem * b == M * P + 1 and min(mult, rem) >= 0)
    suffix = [
        Grid(P, 0, a, b, mult, M * a),
        Grid(P + a * mult, 0, b, a, rem, M * b),
        Grid(P, M * P, P // tail, tail, M * tail, 1),
    ]
    if not enumerate_orders:
        rows = [Grid(0, 0, b, a, a, u), Grid(0, a * u, a, b, b, v)]
        need(check_grids(z, rows + suffix))
        return 0
    seen = set()
    for slots in combinations(range(u + v), v):
        bottom, prefix, reservations = 0, [], []
        for i in range(u + v):
            w, h = (a, b) if i in slots else (b, a)
            prefix.append(Grid(0, bottom, w, h, P // w, 1))
            reservations.append((bottom, h, w - 1))
            bottom += h
        need(check_grids(z, prefix + suffix))
        seen.add(tuple(reservations))
    need(len(seen) == comb(u + v, v))
    return len(seen)


if __name__ == "__main__":
    total = 0
    for a in range(5, 100, 2):
        audit(a, a + 2, a)
        total += 1
    for a in range(5, 52):
        for b in (a + 1, a + 2, a * isqrt(a) + 1, a**3 + 1):
            if gcd(a, b) == 1:
                audit(a, b, b)
                total += 1
    for a in (10**25 + 1, 10**150 + 1):
        audit(a, a + 2, a)
        audit(a, a**2 + 1, a**2 + 1)
        total += 2
    print("large and small checked cores", total)
    print("all explicit raw first-cut states, paper family (5,7,5)", audit(5, 7, 5, True))
    print("all explicit first-column records, variant (5,7,7)", audit(5, 7, 7, True))
