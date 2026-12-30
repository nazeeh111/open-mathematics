"""A one-bit axis choice followed by K,s,h,t,p,q in equal-width fields.

This codec checks exactly the sufficient layered bound. A reader using
the separate circular guarantee may also recognize shorter widths.
"""

from track_bounds import Plan, Rectangle, check_positive

from track_stretch import _layer_tile


def read(A, B, a, b, n, code):
    """Return the layered plan certified by these bits, or None."""
    check_positive(A, B, a, b, n)
    size = (max(A, B) + 1).bit_length()
    if type(code) is not str or len(code) != 1 + 6 * size or set(code) - {"0", "1"}:
        return None
    transpose = code[0] == "1"
    k, s, h, t, p, q = (
        int(code[start : start + size], 2) for start in range(1, len(code), size)
    )
    W, H = (B, A) if transpose else (A, B)
    a, b = sorted((a, b))
    if max(k - 1, s, h, t, p, q) > max(A, B):
        return None
    try:
        plan = Plan(k, s, h, t, a, b, p, q, transpose)
    except ValueError:
        return None
    if plan.height > H or plan.count < n:
        return None
    if plan.base + plan.layered * plan.delta > W:
        return None
    return plan


def write(A, B, a, b, n, plan):
    """Serialize an accepted layered description."""
    check_positive(A, B, a, b, n)
    if type(plan) is not Plan:
        raise ValueError("expected a layered plan")
    try:
        Plan.__post_init__(plan)
    except (TypeError, ValueError, AttributeError) as e:
        raise ValueError("malformed plan") from e
    size = (max(A, B) + 1).bit_length()
    vals = (plan.k, plan.s, plan.h, plan.t, plan.p, plan.q)
    if any(v.bit_length() > size for v in vals):
        raise ValueError("field out of range")
    code = str(int(plan.transpose)) + "".join(f"{v:0{size}b}" for v in vals)
    if read(A, B, a, b, n, code) != plan:
        raise ValueError("description fails the layered bound")
    return code


def lookup(A, B, a, b, n, code, index):
    """Address a tile in the n-tile prefix promised by an accepted code."""
    plan = read(A, B, a, b, n, code)
    if plan is None:
        raise ValueError("rejected layered certificate")
    if type(index) is not int or not 0 <= index < n:
        raise IndexError("index out of range")
    x, y, w, z = _layer_tile(plan, index)
    return Rectangle(y, x, z, w) if plan.transpose else Rectangle(x, y, w, z)


def plateau(A, B, a, b, n):
    """Decide the exact-count interval or its N-tile threshold, else None.

    A positive decision supplies the certificate for read() and lookup().
    """
    from track_bounds import sharp
    from track_index import ceildiv

    check_positive(A, B, a, b, n)
    a, b = sorted((a, b))
    u = b - a
    if not u:
        return None
    f, rem = divmod(a - 1, u)
    if rem or not f:
        return None
    for W, H, flip in ((A, B, False), (B, A, True)):
        s, rem = divmod(H - f * a, b)
        if rem or s < 2:
            continue
        k = 1 + ceildiv(f, s + 1)
        h = (k - 1) * (s + 1) - f
        if k < 3 or not 0 < h < s or not sharp(k, s, h):
            continue
        size = f * f + s * (f + 1)
        for t in (W // (f * b), n // size):
            if not t:
                continue
            P = Plan(k, s, h, t, a, b, f + 1, f, flip)
            if P.layered > u:
                continue
            if n <= P.count and W >= P.base + P.layered:
                return True, write(A, B, a, b, n, P)
            if (n > P.count and W <= P.base + u) or (
                n >= P.count and W < P.base + P.layered
            ):
                return False, None
    return None


def family(v):
    """Plan of the v-th example with nonintegral stretch, in its native axes."""
    check_positive(v)
    if v < 2:
        raise ValueError("expected v >= 2")
    f = 6 * v + 3
    a = 4 * v * f + 1
    return Plan(3, 4 * v, 2 * v - 1, 5 * v + 3, a, a + 4 * v, f + 1, f)


def deficiency_tile(v, index):
    """Read the N−1 layout at width W0+1 in the example family."""
    P = family(v)
    if type(index) is not int or not 0 <= index < P.count - 1:
        raise IndexError("index out of range")
    a, b, s, f, p, q = P.a, P.b, P.s, P.f, P.p, P.q
    L = s + 1
    U = q * b
    J = 2 * U + 1
    last = P.t - 2
    top = f - L
    # Each grid is x,y,w,h,columns,rows.
    grids = [
        (0, 0, b, a, q, L),
        (0, L * a, a, b, p, s),
        (1, L * a + s * b, b, a, q, top),
        (U, 0, a, b, p, s),
        (U + 1, s * b, b, a, q - 1, f),
        (J - b, s * b, a, b, 1, f - 1),
        (J, 0, b, a, last * q, L),
    ]
    for x, y, w, z, cols, rows in grids:
        if index < cols * rows:
            row, col = divmod(index, cols)
            return Rectangle(x + col * w, y + row * z, w, z)
        index -= cols * rows
    lane, j = divmod(index, top * q + s * p)
    group, which = divmod(lane, 3)
    x0 = J - 4 * v + group * (3 * U + 2) + which * U
    y = L * a
    runs = (
        ((True, s, 0), (False, top, 0)),
        ((True, 2 * v, 1), (False, top, 1), (True, 2 * v, 0)),
        ((False, top, 2), (True, s, 1)),
    )[which]
    for long, rows, off in runs:
        width, height, cols = (a, b, p) if long else (b, a, q)
        if j < cols * rows:
            row, col = divmod(j, cols)
            return Rectangle(x0 + off + col * width, y + row * height, width, height)
        y += rows * height
        j -= rows * cols
    raise ArithmeticError("invalid index")


def exact_family(A, B, a, b, n):
    """Return the proved optimum on W0+1 through W0+4v, else None."""
    check_positive(A, B, a, b, n)
    a, b = sorted((a, b))
    v, r = divmod(b - a, 4)
    if v < 2 or r:
        return None
    P = family(v)
    if P.a != a or P.b != b:
        return None
    for W, H in ((A, B), (B, A)):
        if H == P.height and P.base < W <= P.base + 4 * v:
            return P.count - int(W < P.upper)
    return None


def family_tile(A, B, a, b, n, index):
    """Check the family, test the requested count and read a physical tile."""
    limit = exact_family(A, B, a, b, n)
    if limit is None or limit < n:
        raise ValueError("not a certified family fit")
    if type(index) is not int or not 0 <= index < n:
        raise IndexError("index out of range")
    v = abs(b - a) // 4
    P = family(v)
    rect = (
        deficiency_tile(v, index)
        if limit < P.count
        else Rectangle(*_layer_tile(P, index))
    )
    if A == P.height:
        return Rectangle(rect.y, rect.x, rect.h, rect.w)
    return rect
