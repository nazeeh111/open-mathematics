"""One-integer proofs of modular exclusion, compatible with Lean Support.Code.

The radix uses the original dimensions and the original order of the
tile sides. Each test rescales the two axes independently. The check is
complete for rejection by this family. Other infeasible inputs can pass.
"""
from math import lcm

from cyclic import normalized
from scale_bounds import Scale, positive_pair, verify_pair


def _limit(A, B, u, v):
    return A*B + int(max(u, v) > min(A, B))


def _digit(s, N, swap):
    m = lcm(s.dx, s.dy)
    z, w = s.x*(m//s.dx), s.y*(m//s.dy)
    if not (1 <= min(m,z,w) and max(m,z,w) <= N):
        raise ValueError("test outside field bound")
    return (m-1) + N*((z-1) + N*((w-1) + N*int(s.reverse != swap)))


def encode(A, B, u, v, pair):
    """Pack one or two positive tests. Their validity is checked separately."""
    normalized(A, B, u, v, 1)
    if type(pair) is not tuple or not 1 <= len(pair) <= 2:
        raise ValueError("expected one or two tests")
    N = _limit(A, B, u, v)
    for s in pair:
        if (type(s) is not Scale or type(s.reverse) is not bool or
                not all(type(x) is int and x > 0 for x in (s.x,s.dx,s.y,s.dy))):
            raise ValueError("expected a positive test")
    return _digit(pair[0], N, u>v) + 2*N**3*_digit(pair[-1], N, u>v)


def decode(A, B, u, v, c):
    """Return two Scale objects with their denominators left unreduced."""
    normalized(A, B, u, v, 1)
    N = _limit(A, B, u, v)
    T = 2*N**3
    if type(c) is not int or not 0 <= c < T*T:
        raise ValueError("code out of range")

    def probe(i):
        i, m = divmod(i, N)
        i, x = divmod(i, N)
        bit, y = divmod(i, N)
        return Scale(bool(bit) != (u>v), x+1, m+1, y+1, m+1)
    return probe(c % T), probe(c // T)


def check(A, B, u, v, n, c):
    """True disproves the original real-coordinate packing request."""
    normalized(A, B, u, v, n)
    try:
        pair = decode(A, B, u, v, c)
    except ValueError:
        return False
    return verify_pair(A, B, u, v, n, pair)


def certificate(A, B, u, v, n):
    """Return a proof of modular rejection, or None if the test passes."""
    args = A, B, u, v, n
    normalized(*args)
    if min(A, B) < max(u, v):
        N = A*B + 1
        pair = (Scale(False, N, 1, 1, 1), Scale(False, 1, 1, N, 1))
        if not verify_pair(*args, pair):
            return None
    else:
        pair = positive_pair(*args)
        if pair is None:
            return None
    c = encode(A, B, u, v, pair)
    if not check(*args, c):
        raise ArithmeticError("generated certificate failed")
    return c
