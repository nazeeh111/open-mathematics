"""Test the adaptive-cut obstruction on the original boards and two faithful images."""

from math import comb, gcd
from chain_barrier import example
from cyclic import Grid, verify_grids

if not __debug__:
    raise RuntimeError("Enable Python assertions for this audit")


def profile(D, a, b):
    return tuple((D - j * b) // a for j in range(D // b + 1))


def image(D, a, b, c, e):
    return max(i * c + j * e for j, i in enumerate(profile(D, a, b)))


def lift(W, H, a, b, c, e, G, n):
    U, V = (image(t, a, b, c, e) for t in (W, H))
    assert profile(U, c, e) == profile(W, a, b)
    assert profile(V, c, e) == profile(H, a, b)
    P = [
        Grid(
            image(t.x, a, b, c, e),
            image(t.y, a, b, c, e),
            c if t.w == a else e,
            e if t.w == a else c,
            t.columns,
            t.rows,
        )
        for t in G
    ]
    assert verify_grids(U, V, c, e, n, P)
    return U, V, P


def check(d):
    b = 3 * d + 1
    W, H = 6 * b + 1, 3 * b + 5
    n = 2 * H + 1
    for restricted in [False, True]:
        G = example(d, 2, 5, restricted=restricted)
        N = n - int(restricted)
        assert verify_grids(W, H, 3, b, N, G)
        for sign in [-1, 1]:
            s = 3 * (W + H + 10)
            c, e = 3 * s, b * s + sign
            U, V, P = lift(W, H, 3, b, c, e, G, N)
            assert gcd(c, e) == 1 and max(U, V) < c * e
            for D in [U, V]:
                assert (
                    sum(i * c + j * e == D for j, i in enumerate(profile(D, c, e))) == 1
                )
            assert lift(U, V, c, e, 3, b, P, N)[:2] == (W, H)

    def piece(x, y, u, v):
        # Capacity at any loss <=5 must have this exact number of vacancies.
        k = u * v % (3 * b)
        if k > 5:
            return -1
        if u > k and not any((v - j * b) % 3 == 0 for j in range(v // b + 1)):
            return -1
        if v > k and not any((u - j * b) % 3 == 0 for j in range(u // b + 1)):
            return -1
        if (u, v) in {(3 * b + 1, 3 * b + 2), (3 * b + 1, H), (W, 3 * b + 2)}:
            return -1  # The unrestricted smaller-board exclusion in Section 9.
        r, s = u % b, v % b
        if not r * s:
            return 0 if k == 0 else -1
        if r == 1 and x % b == 0 and s == k:
            j = y % b
        elif r == b - 1 and x % b == 1 and b - s == k:
            j = (y + v) % b
        else:
            return -1
        return ((1 << k) - 1) << j if j + k <= 5 else -1

    def allowed(*parts):
        seen = 0
        for p in parts:
            k = piece(*p)
            if k < 0 or seen & k:
                return False
            seen |= k
        return seen == 31

    for x in range(1, W):
        assert not allowed((0, 0, x, H), (x, 0, W - x, H))
    for y in range(1, H):
        assert not allowed((0, 0, W, y), (0, y, W, H - y))
    count = 0
    for x in range(1, W - 1):
        for c in range(2, H):
            if piece(0, 0, x, c) < 0:
                continue
            for t in range(1, c):
                if piece(x, 0, W - x, t) < 0:
                    continue
                for u in range(x + 1, W):
                    count += 1
                    assert not allowed(
                        (0, 0, x, c),
                        (x, 0, W - x, t),
                        (0, c, u, H - c),
                        (u, t, W - u, H - t),
                        (x, t, u - x, c - t),
                    )
    print(
        d,
        (W, H, 3, b, n),
        "straight",
        W + H - 2,
        "pinwheels",
        comb(W - 1, 2) * comb(H - 1, 2),
        "after bottom tests",
        count,
        flush=True,
    )


if __name__ == "__main__":
    for d in [2, 3, 4, 5, 7]:
        check(d)
    print("PASS")
