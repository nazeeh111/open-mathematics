"""Order neutral strip removals in polynomial bit time.

One entry (axis, n) represents n removals of thickness a, without
expanding them. A vertical removal (axis 0) shortens the width.
"""

from fractions import Fraction
from math import gcd

from chain_records import Move, Node, Reader
from chain_reduction import pure


def _minimum(n, a, b, d, p, q):
    """First minimizer of p*t+q*((a*t+d)//b), 0 <= t <= n.

    On a plateau it suffices to keep the first or last point. The
    plateaus are indexed by another floor function with the next
    Euclidean denominator. A stack handles arbitrarily long inputs.
    """
    stack = []
    while True:
        k, a = divmod(a, b)
        p += k * q
        d %= b
        height = (a * n + d) // b
        endpoint = n if p < 0 else 0
        if height == 0:
            t = endpoint
            break
        # For p<0 the last plateau contributes n, consider levels
        # 0,...,height-1. Otherwise the first contributes 0 and
        # the remaining levels are indexed by their value minus one.
        offset = b - 1 - d if p < 0 else b + a - 1 - d
        stack.append((a, b, d, p, q, endpoint, offset))
        n, a, b, d, p, q = height - 1, b, a, offset, q, p
    while stack:
        a, b, d, p, q, endpoint, offset = stack.pop()
        x = (b * t + offset) // a
        cost_x = p * x + q * ((a * x + d) // b)
        cost_end = p * endpoint + q * ((a * endpoint + d) // b)
        t = min((cost_x, x), (cost_end, endpoint))[1]
    return t


def _blocks(a, b, i, n):
    """Lower hull of cumulative costs, in order of increasing slope."""
    if not n:
        return
    d = b - 1 - i * a % b
    work = [(0, n)]
    while work:
        left, right = work.pop()
        run = right - left
        level = (a * left + d) // b
        rise = (a * right + d) // b - level
        t = _minimum(run, a, b, a * left + d, -rise, run)
        if t == 0:
            yield Fraction(rise, run), run
        else:
            middle = left + t
            work.extend(((middle, right), (left, middle)))


def order(a, b, i, j, final_i, final_j):
    """An optimal order of unit strips from (i,j) to (final_i,final_j)."""
    if (
        not all(type(z) is int for z in (a, b, i, j, final_i, final_j))
        or not (a > 0 and 0 <= final_i <= i < b and 0 <= final_j <= j < b)
        or gcd(a, b) != 1
    ):
        raise ValueError("expected coprime sides and decreasing remainders")
    blocks = [
        (slope, axis, n)
        for axis, (start, end) in enumerate(((i, final_i), (j, final_j)))
        for slope, n in _blocks(a, b, start, start - end)
    ]
    out = []
    for _, axis, n in sorted(blocks):
        if out and out[-1][0] == axis:
            n += out.pop()[1]
        out.append((axis, n))
    return tuple(out)


def surround(a, b, W, H, program):
    """Add optimally ordered strips around the last node of program.

    Work in reduced units. Both old and new walls must be multiples
    of a and have the same positive period counts on each axis.
    The result is an ordinary program for chain_records.Reader.
    """
    if not all(type(z) is int and z > 0 for z in (a, b, W, H)) or gcd(a, b) != 1:
        raise ValueError("expected positive dimensions and coprime sides")
    if not (type(program) is tuple and program and type(program[-1]) is Node):
        raise ValueError("a nonempty program is required")
    x, y = program[-1].width, program[-1].height
    Reader(x, y, a, b, program)
    if any(z % a for z in (W, H, x, y)):
        raise ValueError("all walls must be multiples of a")
    p, i = divmod(W // a, b)
    q, j = divmod(H // a, b)
    P, I = divmod(x // a, b)
    Q, J = divmod(y // a, b)
    if (p, q) != (P, Q) or min(p, q) < 1:
        raise ValueError("positive period counts must be unchanged")
    rows = list(program)
    for axis, n in reversed(order(a, b, i, j, I, J)):
        child = len(rows) - 1
        side = len(rows)
        if axis == 0:
            rows.append(pure(a, b, n, y))
            cuts = (Move(n, -q * a, child=side), Move(x // a, -q * a, child=child))
            x += n * a
            rows.append(Node(x, y, cuts, a > b))
        else:
            strip = pure(a, b, n, x)
            rows.append(
                Node(
                    x,
                    n * a,
                    tuple(Move(m.v, m.u, m.copies) for m in strip.moves),
                    a < b,
                )
            )
            cuts = (Move(-p * a, n, child=side), Move(-p * a, y // a, child=child))
            y += n * a
            rows.append(Node(x, y, cuts, a < b))
    return tuple(rows)
