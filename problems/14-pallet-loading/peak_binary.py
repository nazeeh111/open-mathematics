"""Fixed-width certificates for up to 26 separated grids.

Positive inputs A, B, a, b, n have their original meanings in TOPP 55.
A certificate is an ASCII string of bits, most significant first. There
are five bits for the number of records, then x, y, width, height in
physical units. The x and width fields have A.bit_length() bits.
The y and height fields have B.bit_length() bits. A and B are supplied
separately. The Lean checker uses these same fields as BitVec values.
"""

from itertools import combinations
from math import gcd


def maximum_length(A, B):
    """Maximum number of bits on this physical board."""
    if any(type(v) is not int or v < 1 for v in (A, B)):
        raise ValueError("positive integer walls required")
    return 5 + 52 * (A.bit_length() + B.bit_length())


def encode(A, B, grids):
    """Pack a list of (x, y, tile width, tile height, columns, rows)."""
    maximum_length(A, B)
    w, h = A.bit_length(), B.bit_length()
    pieces = []
    for piece in grids:
        if len(pieces) == 26:
            raise ValueError("at most 26 grids")
        x, y, u, v, columns, rows = piece
        if any(type(j) is not int or j < 0 for j in (x, y, u, v, columns, rows)):
            raise ValueError("nonnegative integer grid fields required")
        span, rise = u * columns, v * rows
        if x + span > A or y + rise > B:
            raise ValueError("grid outside the board")
        pieces.append(f"{x:0{w}b}{y:0{h}b}{span:0{w}b}{rise:0{h}b}")
    return f"{len(pieces):05b}" + "".join(pieces)


def decode(A, B, code):
    """Recover the list of grid rectangles. Coordinates start at zero."""
    bound = maximum_length(A, B)
    if type(code) is not str or not 5 <= len(code) <= bound or set(code) - {"0", "1"}:
        raise ValueError("invalid bit string")
    size = int(code[:5], 2)
    lengths = (A.bit_length(), B.bit_length()) * 2
    if size > 26 or len(code) != 5 + size * sum(lengths):
        raise ValueError("count and bit length disagree")
    offset = 5
    rects = []
    for _ in range(size):
        fields = []
        for k in lengths:
            fields.append(int(code[offset:offset+k], 2))
            offset += k
        rects.append(tuple(fields))
    return tuple(rects)


def verify(A, B, a, b, n, code):
    """Return True only for a verified packing of at least n tiles."""
    if any(type(v) is not int or v < 1 for v in (A, B, a, b, n)):
        return False
    try:
        boxes = decode(A, B, code)
    except ValueError:
        return False
    area = 0
    for x, y, w, h in boxes:
        if x + w > A or y + h > B:
            return False
        if not ((w % a == h % b == 0) or (w % b == h % a == 0)):
            return False
        area += w * h
    for (x, y, w, h), (r, s, u, v) in combinations(boxes, 2):
        if not (x + w <= r or r + u <= x or y + h <= s or s + v <= y):
            return False
    return n * a * b <= area


def decide(A, B, a, b, n):
    """Decide the short-side-19 family. Other boards return None."""
    if any(type(v) is not int or v < 1 for v in (A, B, a, b, n)):
        raise ValueError("positive integer instance required")
    g = gcd(a, b)
    short, long = sorted((a // g, b // g))
    H, W = sorted((A // g, B // g))
    d = long // 19
    Q = (W + 30) // long
    if (short != 19 or long != 19*d + 2 or d < 3 or Q < 128 or Q % 19 != 14
            or W != Q*long - 30 or H != 15*long - 7):
        return None
    return n <= (W*H - 210 - 6*long) // (19*long)


def witness(A, B, a, b, n):
    """Build a physical bit string for every True answer of decide."""
    if decide(A, B, a, b, n) is not True:
        return None
    from central_hits import grids26

    g = gcd(a, b)
    normalized = grids26(A, B, a, b)
    code = encode(A, B, ((g*x, g*y, g*u, g*v, c, r)
                         for x, y, u, v, c, r in normalized))
    if not verify(A, B, a, b, n, code):
        raise ArithmeticError("grid certificate failed")
    return code
