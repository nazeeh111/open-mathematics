"""Integer checks of the area corollary and its two-parameter contraction.

All lower-bound tests use necessary inequalities. They do not try to list
the excluded tiles.
"""

from math import isqrt

from test_waste_kernel import arithmetic_instances
from waste_kernel import Instance, change_sides, deficit, large_wall_bound


def inverse(a, b):
    x = pow(a, -1, b)
    return min(x, b - x)


def crossed(h, k, Q, m, n):
    a = h * Q + 1
    b = h * (Q + 1) + 1
    p = a * b
    W = m * p + (1 + (k - 1) * a * pow(a, -1, b)) % p
    H = n * p + (k + (1 - k) * a * pow(a, -1, b)) % p
    z = Instance(W, H, a, b, (W * H - k) // p)
    assert z.waste == k
    assert (W % a, H % a) == (1, k) and (W % b, H % b) == (k, 1)
    assert deficit(z, a) == deficit(z, b) == k
    return z


def check(z):
    t = change_sides(z).new
    j = inverse(z.a, z.b)
    j2 = inverse(t.a, t.b)
    assert j2 <= j
    assert j2 * z.b < 6 * z.waste * j + 3 * z.b
    for h, r in zip(z[:2], t[:2]):
        assert h // (z.a * z.b) == r // (t.a * t.b)
    return t


def main():
    total = 0
    for z in arithmetic_instances(20):
        check(z)
        total += 1
    print("verified inverse distance and period counts", total)
    lower = 0
    for h in (4, 5, 10, 97, 1111, 10**8, 2**60, 2**300):
        for k in (100 * h, 324 * h, 100 * h * h, 100 * h**4):
            m = isqrt(k // h) // 10
            seed = None
            for Q in (k, k + 1, k * k, 2**1000 * k, k**3):
                z = crossed(h, k, Q, m, m)
                t = check(z)
                if seed is not None:
                    assert seed == t
                seed = t
                W, H, a, b, n = z
                p = a * b
                j = Q + 1
                assert j == inverse(a, b)
                assert a * j <= (p + 1) // 2
                assert (k - 1) * a * j * p > 6 * W * H
                assert k * j > b
                assert (h + 1) * j > b > h * j
                assert min(a * b, j * b) > k * j and p * b > k * k * j
                lower += 1
    print("sharpness examples and constant cores", lower)
    c = 2 * 10**23
    h = 10**82
    k = 100 * h**2
    Q = k * k
    j = Q + 1
    p = (h * Q + 1) * (h * (Q + 1) + 1)
    b = h * (Q + 1) + 1
    m = c
    # Both walls have nonzero remainders, so locate the adjacent
    # threshold with their exact values before comparing the two boards.
    W, H0, *_ = crossed(h, k, Q, m, 0)
    n = (c * c * p * p * k * j - b * W * H0 + b * W * p - 1) // (b * W * p)
    fitting = crossed(h, k, Q, m, n)
    below = crossed(h, k, Q, m, n - 1)
    assert large_wall_bound(*fitting) is True
    assert large_wall_bound(*below) is None
    W, H, a, b, _ = fitting
    assert W * H < min(j, p // k, k, a) * (10**10 * p) ** 2
    assert W * H * b >= c * c * p * p * k * j
    print("isolated KJ/b test", tuple(x.bit_length() for x in fitting))
    for z, expected in [
        ((1, 1, 1, 1, 2), False),
        ((1, 1, 1, 1, 1), True),
        ((5, 5, 2, 3, 4), None),
        ((12, 12, 4, 6, 6), True),
        ((26, 18, 2, 10, 23), True),
        ((8, 8, 3, 5, 4), None),
    ]:
        assert large_wall_bound(*z) == expected, (z, large_wall_bound(*z))
    print("small branch checks", 6)


if __name__ == "__main__":
    main()
