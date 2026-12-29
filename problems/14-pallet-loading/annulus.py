"""Tile the rectangular frame around a fixed rectangular hole.

The eight integers are (a, b, w, h, l, r, d, u). Tile sides a and b are
positive and coprime. The w by h hole has positive sides and margins of
at least 2ab to the left, right, bottom and top. A grid is a tuple
(x, y, width, height, s, t), giving its lower left corner, total extent
and oriented tile sides. The outer rectangle starts at (0, 0).

All calculations use integer arithmetic. No list of individual tiles,
residues or unit cells is constructed.
"""

from math import gcd


def _supported(args):
    if type(args) not in (tuple, list) or len(args) != 8:
        return False
    if any(type(v) is not int for v in args):
        return False
    a, b, w, h, *margins = args
    return min(a, b, w, h) > 0 and gcd(a, b) == 1 and min(margins) >= 2 * a * b


def verify(args, boxes):
    """Check a certificate of at most twenty grids by geometry alone.

    Reject malformed records, inputs outside the theorem's domain and
    negative answers. The checker uses no residue test or trimming rule.
    """
    if not _supported(args) or type(boxes) is not tuple or not 1 <= len(boxes) <= 20:
        return False
    a, b, w, h, left, right, down, up = args
    width, height = left + w + right, down + h + up
    occupied = [(left, down, left + w, down + h)]
    area = w * h
    for box in boxes:
        if type(box) is not tuple or len(box) != 6 or any(type(v) is not int for v in box):
            return False
        x, y, dx, dy, s, t = box
        if (s, t) not in ((a, b), (b, a)) or dx % s or dy % t:
            return False
        if not (0 <= x < x + dx <= width and 0 <= y < y + dy <= height):
            return False
        for x0, y0, x1, y1 in occupied:
            if x < x1 and x0 < x + dx and y < y1 and y0 < y + dy:
                return False
        occupied.append((x, y, x + dx, y + dy))
        area += dx * dy
    return area == width * height


def annulus(a, b, w, h, l, r, d, u):
    """Return a tuple of grids, or None exactly when tiling is impossible.

    Raise ValueError on inputs outside the hypotheses stated above.
    """
    args = (a, b, w, h, l, r, d, u)
    if not _supported(args):
        raise ValueError("expected positive integer sides, coprime a,b and margins >= 2ab")
    p = a * b
    margins = [l, r, d, u]
    dimensions = (w, h)
    origin = [0, 0]

    def span(axis):
        return dimensions[axis] + sum(margins[2 * axis : 2 * axis + 2])

    # A zero row is processed even if a sign would also work. The signs
    # + and - are encoded as 0 and 1 in the formula z + sign * q_z.
    signs = {}
    zero = []
    for m in sorted({a, b}):
        if (span(0) % m == 0 or span(1) % m == 0) and (w % m == 0 or h % m == 0):
            zero.append(m)
        elif all(v % m == 0 for v in margins):
            signs[m] = 0
        elif all((v + dimensions[i // 2]) % m == 0 for i, v in enumerate(margins)):
            signs[m] = 1
        else:
            return None

    both_zero = not signs
    # With just one zero row, make its sign opposite to the given sign.
    target = 0 if both_zero else 1 - next(iter(signs.values()))
    boxes = []
    inverse_a = pow(a, -1, b)

    def a_part(length):
        """Least possible total length contributed by a in a filling."""
        return (length * inverse_a % b) * a

    def add(x, y, width, height):
        """Fill a rectangle with one grid or with two parallel grids."""
        if not width or not height:
            return
        for s, t in ((a, b), (b, a)):
            if width % s == height % t == 0:
                boxes.append((x, y, width, height, s, t))
                return
        if width % p == 0 and a_part(height) <= height:
            cut = a_part(height)
            boxes.append((x, y, width, cut, b, a))
            boxes.append((x, y + cut, width, height - cut, a, b))
        elif height % p == 0 and a_part(width) <= width:
            cut = a_part(width)
            boxes.append((x, y, cut, height, a, b))
            boxes.append((x + cut, y, width - cut, height, b, a))
        else:
            raise ArithmeticError("unfillable strip")

    charged = set()

    def make_sign(m):
        """Trim in units of n, preserving all residues modulo n."""
        n = p // m
        inverse = pow(n, -1, m)
        counts = [
            (v + target * dimensions[i // 2]) * inverse % m for i, v in enumerate(margins)
        ]
        # Axis x currently has divisible outer span. Axis y is transverse.
        x = 0 if span(0) % m == 0 else 1
        y = 1 - x

        def trim(i, count):
            if not count:
                return
            axis = i // 2
            lengths = [span(0), span(1)]
            coords = origin.copy()
            amount = count * n
            if lengths[1 - axis] % m or count > counts[i] or amount > margins[i]:
                raise ArithmeticError("invalid trim")
            if i % 2:
                coords[axis] += lengths[axis] - amount
            else:
                origin[axis] += amount
            lengths[axis] = amount
            counts[i] -= count
            margins[i] -= amount
            add(*coords, *lengths)

        first = 2 * y
        if dimensions[y] % m == 0:
            trim(first, counts[first])
            trim(first + 1, counts[first + 1])
        else:
            # Trim only enough to make the other outer span divisible.
            tau = span(y) * inverse % m
            if counts[first] + counts[first + 1] < tau:
                # Charge any extra period to a previously unused margin.
                i = first if first not in charged else first + 1
                charged.add(i)
                counts[i] += m
            take = min(tau, counts[first])
            trim(first, take)
            trim(first + 1, tau - take)
        trim(2 * x, counts[2 * x])
        trim(2 * x + 1, counts[2 * x + 1])
        trim(first, counts[first])
        trim(first + 1, counts[first + 1])

    for m in zero:
        make_sign(m)

    left, right, down, up = margins
    x, y = origin
    if both_zero and a_part(h) > h:
        # Full-height side strips avoid having to fill h in isolation.
        add(x, y, left, span(1))
        add(l + w, y, right, span(1))
        add(l, y, w, down)
        add(l, d + h, w, up)
    elif both_zero and a_part(w) > w:
        add(x, y, span(0), down)
        add(x, d + h, span(0), up)
        add(x, d, left, h)
        add(l + w, d, right, h)
    else:
        # The four arms in cyclic order, beginning at the bottom.
        add(x, y, left + w, down)
        add(l + w, y, right, down + h)
        add(l, d + h, w + right, up)
        add(x, d, left, h + up)

    result = tuple(boxes)
    if not verify(args, result):
        raise ArithmeticError("frame construction failed its geometry check")
    return result
