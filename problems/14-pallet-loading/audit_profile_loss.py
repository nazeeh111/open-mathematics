"""Direct certificates for strict fractional loss at the real profile bound.

The finite audit computes capacities by enumerating fitting sums in the
original units. A second calculation eliminates the split using the two
inequalities alone. The last two families use direct arithmetic at large
binary sizes without a loop through possible placements.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product

from profile_loss import excludes, strict_certificate, upper_bound
from sharp_profiles import analyze

if not __debug__:
    raise RuntimeError("Run this audit with assertions enabled")


@lru_cache(None)
def fitting(D, a, b):
    return [
        (i, j)
        for i in range(1 + D // a)
        for j in range(1 + D // b)
        if i * a + j * b <= D
    ]


def literal(W, H, a, b, tests):
    lines = []
    for q, p, r, s, mode in tests:
        W1 = max(q * i + p * j for i, j in fitting(W, a, b))
        H1 = max(r * i + s * j for i, j in fitting(H, b, a))
        area = W1 * H1
        if mode:
            x, y = (q, s) if mode == 1 else (p, r)
            # After scaling, count cells of a least frequent diagonal
            # color in the common-denominator rectangle.
            X, Y = W1 * y, H1 * x
            modulus = x * y
            u, v = divmod(X, modulus)
            w, t = divmod(Y, modulus)
            area = u * Y + w * v + max(0, v + t - modulus)
        lines.append((q * r, p * s, area))
    if len(lines) == 1:
        x, y, z = lines[0]
        assert x == y > 0
        return Fraction(z, x)
    (x, y, z), (u, v, w) = lines
    assert (x - y) * (u - v) < 0
    return Fraction(z * (v - u) + w * (x - y), x * v - y * u)


def verify(W, H, a, b, stats):
    inputs = W, H, a, b
    result = analyze(*inputs)
    word = strict_certificate(*inputs)
    stats["boards"] += 1
    stats[result.reason] += 1
    if word is None:
        assert result.sharp and result.packing.count == result.value
        seen = set()
        for index in range(result.packing.count):
            x, y, w, h = result.packing.tile(index)
            assert sorted((w, h)) == sorted((a, b))
            assert 0 <= x <= W - w and 0 <= y <= H - h
            for cell in product(range(x, x + w), range(y, y + h)):
                assert cell not in seen
                seen.add(cell)
        return
    assert not result.sharp
    value = upper_bound(*inputs, word)
    assert value == literal(*inputs, word)
    D = max(result.board.W, result.board.H) + 2
    assert result.value - value >= Fraction(1, D**6)
    assert value.denominator <= D**4 and result.value.denominator <= D**2
    assert all(max(test[:4]) <= D**2 for test in word)
    n = value.numerator // value.denominator
    assert not excludes(*inputs, n, word)
    assert excludes(*inputs, n + 1, word)
    stats["single inequality" if len(word) == 1 else "opposed pair"] += 1
    stats["integral profile missed"] += int(result.value.denominator == 1)


def small():
    stats = Counter()
    for W, H, a, b in product(range(1, 11), range(1, 11), range(1, 6), range(1, 6)):
        verify(W, H, a, b, stats)
    for W, H, a, b in product(range(11, 21), range(11, 21), range(2, 8), range(3, 9)):
        if a < b:
            verify(W, H, a, b, stats)
    for case in [(30, 63, 8, 11), (10, 19, 3, 7), (63, 30, 8, 11), (14, 13, 5, 3)]:
        verify(*case, stats)
    print("Finite replay", dict(stats), flush=True)


def malformed():
    X = 13, 14, 3, 5
    test = (2, 3, 5, 3, 2)
    other = (3, 5, 1, 1, 0)
    assert upper_bound(*X, (test, other)) == Fraction(274, 23)
    assert excludes(*X, 12, (test, other))
    invalid = (
        None,
        (),
        [test, other],
        (test, other, test),
        (test,),
        (test, test),
        ((1, 1, 1, 1, 3),),
        ((1, 1, 1, 1, True),),
        ((0, 0, 1, 1, 0),),
        ((1, 1, 0, 0, 0),),
        ((1, -1, 1, 1, 0),),
        ((1, 2, 3, 4),),
        ((1, 1, 0, 1, 2), other),
        ((0, 0, 0, 0, 0),),
        ((1, 2, Fraction(1), 1, 1), other),
        ((1, 1, 1, 1, 0), other),
    )
    for candidate in invalid:
        assert not excludes(*X, 12, candidate)
        try:
            upper_bound(*X, candidate)
        except ValueError:
            continue
        raise AssertionError(candidate)
    for n in (0, -1, True, 12.0):
        assert not excludes(*X, n, (test, other))
    print(
        "Rejected",
        len(invalid),
        "malformed tests and four invalid requests",
        flush=True,
    )


def binary_families():
    # Gcd and compaction have to preserve both the verdict and the witness.
    g = 1 << 16384
    X = (14 * g - 1, 15 * g - 1, 3 * g, 5 * g)
    word = strict_certificate(*X)
    assert word == strict_certificate(13, 14, 3, 5)
    assert excludes(*X, 12, word)
    print("Scaled example", word, upper_bound(*X, word), flush=True)

    # Both orientations fit, and the maximizing split is integral.
    # Each row and column has at most t tiles. The real profile maximum
    # is t^2+1 whereas the t-by-t grid is optimal by the anchor bound.
    t = (1 << 2048) + 1
    a = (t * t - 1) // 2
    b = a + 1
    W = b * t
    instance = W, W, a, b
    result = analyze(*instance)
    n = t * t + 1
    assert W // a == W // b == t
    assert result.value == n and result.split == (n // 2, n // 2)
    word = strict_certificate(*instance)
    assert excludes(*instance, n, word)
    assert not excludes(*instance, n - 1, word)
    assert Fraction(1, (W + 2) ** 6) <= n - upper_bound(*instance, word) <= 1
    print(
        "Rejected request bit length",
        n.bit_length(),
        "wall bits",
        W.bit_length(),
        flush=True,
    )

    # Compare a weighted array with two tiles per grid to an independent
    # direct formula for the first, middle and last tile coordinates.
    a = t
    b = 2 * a - 1
    d = a - 1
    W = d * b + d // 2
    instance = W, W, a, b
    n = 2 * d * d
    result = analyze(*instance)
    assert result.sharp and result.value == n
    assert strict_certificate(*instance) is None
    for index in (0, 1, n // 2 - 1, n // 2, n - 2, n - 1):
        cell, offset = divmod(index, 2)
        j, i = divmod(cell, d)
        x = i * b + (i + j) // 2 - j // 2
        y = j * b + (i + j + 1) // 2 - (i + 1) // 2
        if (i + j) % 2:
            expected = x + offset * a, y, a, b
        else:
            expected = x, y + offset * a, b, a
        assert result.packing.tile(index) == expected
    print(
        "Accepted tile count bits",
        n.bit_length(),
        "wall bits",
        W.bit_length(),
        flush=True,
    )


if __name__ == "__main__":
    malformed()
    binary_families()
    small()
