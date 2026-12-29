"""The family separating cuts and chains from unrestricted packings."""

from cyclic import Grid


def _parameters(d, J, r):
    if type(d) is not int or type(J) is not int or d < 2 or J < 1:
        raise ValueError("expected d >= 2, J >= 1")
    b = 3 * d + 1
    r = b - 2 if r is None else r
    if type(r) is not int or not 2 <= r <= b - 2 or r % 3 != 2:
        raise ValueError("expected 2 <= r <= b-2 with r = 2 mod 3")
    return b, r


def capacity(d, J, r=None, *, restricted=False):
    """Exact optimum. Restriction means the enlarged five-block rule."""
    b, r = _parameters(d, J, r)
    return J * (3 * b + r) + int(not restricted and J >= 2 and r >= 5)


def example(d, J, r=None, *, restricted=False):
    """An optimal packing on (3*J*b+1) by (3*b+r) for 3 by b tiles.

    Here b=3*d+1. By default r=b-2. Use restricted=True to construct
    the two strips that are best under the enlarged five-block rule.
    """
    b, r = _parameters(d, J, r)

    def V(x, y, c, r):
        return Grid(x, y, 3, b, c, r)

    def H(x, y, c, r):
        return Grid(x, y, b, 3, c, r)

    def strips(x, periods):
        return [V(x, 0, periods * b, 2), H(x, 2 * b, 3 * periods, (b + r) // 3)]

    if restricted or J == 1 or r == 2:
        return tuple(strips(0, J))
    blocks = [
        H(0, 0, 2, d + 2),
        V(0, b + 5, 2 * d + 1, 2),
        V(2 * b, 0, 2 * d + 1, 1),
        H(2 * b, b, 2, 1),
        V(2 * b + 1, b + 3, d, 1),
        H(2 * b + 1, 2 * b + 3, 1, d),
        H(3 * b, b + 3, 1, d),
        H(4 * b + 1, 0, 2, d + 1),
        V(4 * b, b + 2, 2 * d + 1, 1),
        V(3 * b + 1, 2 * b + 2, b, 1),
        H(2 * b + 1, 3 * b + 2, 4, 1),
    ]
    if r > 5:
        blocks.append(H(0, 3 * b + 5, 6, (r - 5) // 3))
    if J > 2:
        blocks += strips(6 * b + 1, J - 2)
    return tuple(blocks)
