"""One or two price inequalities certifying a strict loss in pallet loading.

A test (q, p, r, s, mode) assigns horizontal prices q, p and vertical
prices r, s to an a by b tile and its rotation. Mode zero compares areas.
Modes one and two subtract the modular loss using q, s or p, r as moduli.

The verifier needs only the original dimensions and tests. It requires
neither the maximizing split nor a proof of which prices are active.
"""

from fractions import Fraction

from three import floor_hull

from sharp_profiles import analyze, normalized, prices


def _capacity(D, a, b, q, p):
    return max(q * i + p * j for i, j in floor_hull(-a, D, b, D // a))


def _bound(board, test):
    if (
        type(test) is not tuple
        or len(test) != 5
        or any(type(x) is not int or x < 0 for x in test)
    ):
        raise ValueError("Expected five nonnegative integers")
    q, p, r, s, mode = test
    if q + p == 0 or r + s == 0 or mode > 2:
        raise ValueError("Invalid price directions or mode")
    W, H, a, b = board.W, board.H, board.a, board.b
    M = _capacity(W, a, b, q, p)
    N = _capacity(H, b, a, r, s)
    loss = 0
    if mode:
        if min(q, p, r, s) == 0:
            raise ValueError("The modular tests require positive prices")
        x, y = (q, s) if mode == 1 else (p, r)
        u, v = M % x, N % y
        loss = min(u * v, (x - u) * (y - v))
    return q * r, p * s, M * N - loss


def upper_bound(W, H, a, b, tests):
    """Read a certificate and return a valid rational upper bound.

    Raise ValueError for a malformed test or an unsupported combination.
    Every returned bound holds for arbitrary finite fractional packings.
    """
    board = normalized(W, H, a, b)
    if type(tests) is not tuple or not 1 <= len(tests) <= 2:
        raise ValueError("Supply one or two tests")
    x, y, z = _bound(board, tests[0])
    if len(tests) == 1:
        if x != y or not x:
            raise ValueError("One test must bound both counts equally")
        return Fraction(z, x)
    u, v, w = _bound(board, tests[1])
    if (x - y) * (u - v) >= 0:
        raise ValueError("The two tests must favor opposite orientations")
    A, B = abs(u - v), abs(x - y)
    return Fraction(A * z + B * w, A * x + B * u)


def excludes(W, H, a, b, n, tests):
    """Accept only a strict upper bound below the positive request."""
    if type(n) is not int or n <= 0:
        return False
    try:
        return upper_bound(W, H, a, b, tests) < n
    except ValueError:
        return False


def _tilts(a, b, L, first, positive):
    # Among full-length fillings, reward either the first or second count.
    # Apply both modular tests on the side preferred by the active normal.
    for i in (0, 1):
        x, y = L * a + int(i == 0), L * b + int(i == 1)
        if positive and first == (i == 0):
            yield x, y, 1
            yield x, y, 2
        else:
            yield x, y, 0


def _candidates(board, k, l, active):
    W, H, a, b = board.W, board.H, board.a, board.b
    if (k + l) * a * b == W * H:
        yield a, b, b, a, 1
        yield a, b, b, a, 2
    elif not k:
        yield 0, 1, 0, 1, 0
    elif not l:
        yield 1, 0, 1, 0, 0
    else:
        row = next(f for f in active if f.row)
        col = next(f for f in active if not f.row)
        q, p = row.first, row.second
        r, s = col.first, col.second
        for u, v, m in _tilts(b, a, H + 1, col.x > col.y, q * p > 0):
            yield q, p, u, v, m
        for u, v, m in _tilts(a, b, W + 1, row.x > row.y, r * s > 0):
            yield u, v, r, s, m


def strict_certificate(W, H, a, b):
    """Return None at attainment. Otherwise give tests proving a strict gap."""
    result = analyze(W, H, a, b)
    if result.sharp:
        return None
    B = result.board
    k, l = result.split
    active = tuple(f for f in prices(B) if f.tight(k, l))
    for test in _candidates(B, k, l, active):
        x, y, z = _bound(B, test)
        if x * k + y * l <= z:
            continue
        if x == y:
            return (test,)
        for f in active:
            if (x - y) * (f.x - f.y) < 0:
                if f.row:
                    other = f.first, f.second, B.b, B.a, 0
                else:
                    other = B.a, B.b, f.first, f.second, 0
                return test, other
    raise ArithmeticError("Missing strict upper certificate")
