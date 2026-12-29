"""Arithmetic bounds and a recursive layout for matching vacancy areas.

Use classify(), decide() or three_witness() with the five original positive
integers. Lower-level arithmetic uses integral, gcd-reduced lengths. The
geometric replay of the outer panels is a separate, deliberately finite test.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import gcd

C = 10**19
PANEL = 10**17


def _positive(*values):
    return all(type(x) is int and x > 0 for x in values)


def normalize(A, B, a, b, n):
    if not _positive(A, B, a, b, n):
        raise ValueError("expected five positive integers")
    g = gcd(a, b)
    return A // g, B // g, min(a, b) // g, max(a, b) // g, n


def product(W, H, m):
    x, y = W % m, H % m
    return min(x * y, (m - x) * (m - y))


def waste(W, H, a, b):
    D = max(product(W, H, a), product(W, H, b))
    return D + (W * H - D) % (a * b)


def inverse_data(a, b):
    """Return the negative modulus, positive modulus, inverse distance and cap."""
    if not _positive(a, b) or not 2 <= a < b or gcd(a, b) != 1:
        raise ValueError("expected coprime 2 <= a < b")
    A, B = pow(a, -1, b), pow(b, -1, a)
    negative, positive, inv = (a, b, A) if a * A <= b * B else (b, a, B)
    d = positive // (2 * inv)
    D = 1 << (d.bit_length() - 1)
    return negative, positive, min(A, b - A), D


def uniform(W, H, a, b):
    """Sufficient for attaining the rounded bar bound for every residue pair."""
    _, _, J, _ = inverse_data(a, b)
    base = C * a * b
    return min(W, H) >= base and W * H >= base**2 * (a.bit_length() + J)


def collections(W, H, m, k, b):
    """Primary rectangle and a bounded list of neutral rectangles."""
    x, y = W % m, H % m
    sig = 1
    if x + y > m:
        x, y, sig = m - x, m - y, -1
    z, rem = divmod(k - x * y, m)
    if rem or z < 0:
        raise ValueError("inconsistent vacancy area")
    if b < m or k >= b * b * 5 // 4 + 1:
        raise ValueError("bad container limit")
    wide, extra = divmod(z, b // m)
    qty, last = divmod(wide, b)
    M = m * (b // m)
    boxes = [(x, y)] + [(M, b)] * qty
    if last:
        boxes.append((M, last))
    if extra:
        boxes.append((extra * m, 1))
    return tuple(boxes), sig


def packets(x, y, D):
    """Count the dyadic-width rectangles used in one residual container."""
    if min(x, y) <= 0:
        return 0
    q, r = divmod(x, D)
    return q * ((y + D - 1) // D) + (y // D if r else 0) + (
        r.bit_count() if y % D else 0
    )


def direct_runs(rectangles, D):
    """A list of (repetition count, vertical length) for full-width strips."""
    return tuple((x // D, y) for x, y in rectangles if x >= D and y > 0)


def residual_boxes(rectangles, D, cut):
    """Residues after matching 'cut' units along the full-width strips."""
    for x, y in rectangles:
        if not x * y:
            continue
        advance = min(cut, (x // D) * y)
        cut -= advance
        q, r = divmod(advance, y)
        x -= q * D
        if r:
            yield D, y - r
            x -= D
        if x:
            yield x, y


def area_budget(W, H, a, b):
    """Upper bound on the scheduled moves in this wall order, including padding."""
    _, _, _, D = inverse_data(a, b)
    k = waste(W, H, a, b)
    rects = [collections(W, H, m, k, b)[0] for m in (a, b)]
    stages = [direct_runs(lst, D) for lst in rects]
    cut = min(sum(q * h for q, h in rows) for rows in stages)
    direct = sum(q for rows in stages for q, h in rows) if cut else 0
    N = sum(packets(x, y, D) for r in rects for x, y in residual_boxes(r, D, cut))
    return max(1, direct + 10 * max(0, N - 1))


def dissection_order(W, H, a, b):
    """Return the reading width, reading height and a bound on the step count.

    Keep the longer wall first unless only the other order meets the area
    test. In that case the panel proof transposes the resulting steps.
    """
    W, H = max(W, H), min(W, H)
    cost = area_budget(W, H, a, b)
    base = PANEL * a * b
    if H >= base and W > H and W * H < cost * base**2:
        other = area_budget(H, W, a, b)
        if W * H >= other * base**2:
            return H, W, other
    return W, H, cost


def assured(W, H, a, b):
    if uniform(W, H, a, b):
        return True
    base = PANEL * a * b
    return min(W, H) >= base and W * H >= base**2 * dissection_order(W, H, a, b)[2]


def slopes(m, c, h):
    """Minimum of [±j/c]_m / j for 1 <= j <= h, by Farey neighbors."""
    if not 1 <= h < m:
        raise ValueError("invalid denominator limit")
    J = pow(c, -1, m)
    lo_n, lo_d, hi_n, hi_d = 0, 1, 1, 1
    while lo_d + hi_d <= h:
        dl, dh = J * lo_d - m * lo_n, m * hi_n - J * hi_d
        if dl > dh:
            count = min((dl - 1) // dh, (h - lo_d) // hi_d)
            lo_n += count * hi_n
            lo_d += count * hi_d
        else:
            count = min((dh - 1) // dl, (h - hi_d) // lo_d)
            hi_n += count * lo_n
            hi_d += count * lo_d
    return Fraction(J * lo_d - m * lo_n, lo_d), Fraction(m * hi_n - J * hi_d, hi_d)


def _ceiling(rational):
    return -(-rational.numerator // rational.denominator)


def prefix_bound(W, H, a, b, sigma, tau):
    """Necessary width-b count for single signed vacancy rectangles.

    Each side must be positive and strictly below its modulus. In particular
    a zero wall residue cannot stand for a full side of a low-low rectangle.
    """
    r, s = sigma * W % a, sigma * H % a
    u, v = tau * W % b, tau * H % b
    if not r * s or r * s != u * v or sigma not in (-1, 1) or tau not in (-1, 1):
        raise ValueError("expected equal products of nonzero signed residues")
    f = pow(b, -1, a) * r % a
    pos, neg = slopes(b, a, v)
    best = 0
    for offset in (f, f - a):
        # a times the total signed prefix in one residue.
        N = tau * v * ((W - tau * u) // b) + (s - sigma * tau * v) * offset
        correction = (sigma * H - s) // a * offset
        best = max(best, _ceiling(max(pos * N, -neg * N)) + correction)
    return best


def forced_counts(W, H, a, b, k):
    """Necessary orientation counts, retaining every tied sign pair."""
    if not 0 < k == product(W, H, a) == product(W, H, b):
        raise ValueError("requires two tight products")
    result = {}
    for sig in (1, -1):
        if (sig * W % a) * (sig * H % a) != k:
            continue
        for tau in (1, -1):
            if (tau * W % b) * (tau * H % b) != k:
                continue
            nb = max(prefix_bound(W, H, a, b, sig, tau),
                     prefix_bound(H, W, b, a, tau, sig))
            na = max(prefix_bound(W, H, b, a, tau, sig),
                     prefix_bound(H, W, a, b, sig, tau))
            result[sig, tau] = nb, na
    if not result:
        raise ArithmeticError("missing sign assignment")
    return result


def _case(W, H, a, b):
    if a <= 1 or b % a != 1:
        return None
    r, s, u, v = W % a, H % a, W % b, H % b
    if not (0 < r < u and 0 < s < v and u * v == a + r * s):
        return None
    p = a * b
    J = (W - (p - (b - 1) * u + r * b)) // p
    L = (H - (p - (b - 1) * v + s * b)) // p
    return r, s, u, v, (b - 1) // a, J, L


def _three_lower(r, s, u, v, d, J, L):
    return (0 <= J <= 1 and 0 <= L <= 1 and min(u, v) >= 7
            and u > r * (s + 1) and v > s * (r + 1))


def three_witness(A, B, a, b, n):
    """Normalized outer boxes and three local instructions, or None."""
    W, H, a, b, n = normalize(A, B, a, b, n)
    c = _case(W, H, a, b)
    if c is None or min(c[-2:]) < 2 or n > W * H // (a * b):
        return None
    return rectangular_areas(*c)


def classify(A, B, a, b, n):
    """Return a decision and its mathematical basis. None means undecided."""
    W, H, a, b, n = normalize(A, B, a, b, n)
    k = W * H - n * a * b
    minimum = waste(W, H, a, b)
    if k < minimum:
        return False, "bar lower bound on waste"
    if a == 1:
        if min(W, H) >= b:
            return True, "unit bars"
        return n <= max(W * (H // b), H * (W // b)), "single orientation"
    c = _case(W, H, a, b)
    if c is not None:
        if min(c[-2:]) >= 2:
            return True, "three matched areas"
        if _three_lower(*c) and k == c[2] * c[3]:
            return False, "descending vacancy columns"
    if assured(W, H, a, b):
        return True, "matching vacancy areas"
    # A one-row packing realizes the area floor. Discard any surplus
    # tiles for a smaller request, retaining k for the exclusion below.
    if one_row_sufficient(W, H, a, b, minimum):
        return True, "one row of vacant residues"
    if 0 < k == product(W, H, a) == product(W, H, b):
        if all(x + y > n for x, y in forced_counts(W, H, a, b, k).values()):
            return False, "vacancy prefixes in the other modulus"
    return None, "no applicable decision"


def decide(A, B, a, b, n):
    """True or False is a proof. None leaves the case undecided."""
    return classify(A, B, a, b, n)[0]


@dataclass(frozen=True)
class Layout:
    """A cyclic array size, with a nested rectangular alternative."""
    R: int
    T: int
    N: int
    D: int
    M: int
    C: int
    neg: int
    pos: int

    def dimensions(self, r, t):
        return (r * self.D + t * self.N, r * self.M + t * self.C)

    @property
    def size(self):
        return self.dimensions(self.R, self.T)

    @property
    def loss(self):
        return self.R * self.T * (self.N - self.D) * (self.M - self.C)

    def valid(self):
        return (type(self.R) is int and type(self.T) is int
                and min(self.R, self.T) >= 0 and self.R + self.T > 0
                and _positive(self.N, self.D, self.M, self.C, self.neg, self.pos)
                and self.N > self.D and self.M > self.C
                and self.N % self.neg == self.M % self.neg == 0
                and self.D % self.pos == self.C % self.pos == 0)


def pair_layout(a, b, first, second):
    """Match equal areas with the two input rectangles in modulus order a, b."""
    neg, pos, _, _ = inverse_data(a, b)
    (r, s), (u, v) = (first, second) if neg == a else (second, first)
    if not _positive(r, s, u, v) or r * s != u * v or max(r, s) >= neg or max(u, v) >= pos:
        raise ValueError("expected positive equal areas within each modulus")
    d, e = gcd(r, u), gcd(s, v)
    inv = pow(neg, -1, pos)
    N = neg * (d * inv % pos)
    M = neg * (e * inv % pos)
    z = Layout(r // d, u // d, N, N - d, M, M - e, neg, pos)
    X, Y = z.size
    if not z.valid() or z.loss != r * s or max(X, Y) >= a * b:
        raise ValueError("outside the single-move capacity")
    return z


@dataclass(frozen=True)
class Item:
    """A nonnegative child index, -1 for empty, -2 for a by b, -3 for b by a."""
    tag: int
    x: int
    y: int
    w: int
    h: int


@dataclass(frozen=True)
class Node:
    w: int
    h: int
    items: tuple


def _split(r, t):
    if min(r, t) == 0:
        return ()
    if r < t:
        return tuple((y, x) for x, y in _split(t, r))
    q, z = divmod(r, t)
    return (((q - 1) // 2 * t + z, t), (q // 2 * t, t))


def make_dag(z):
    """Use logarithmically many split sizes, including for binary multiplicities."""
    if not z.valid():
        raise ValueError("bad layout")
    seen = set()
    todo = [(z.R, z.T)]
    while todo:
        key = todo.pop()
        if key not in seen:
            seen.add(key)
            todo.extend(_split(*key))
    index, nodes = {}, []
    for r, t in sorted(seen, key=sum):
        W, H = z.dimensions(r, t)
        if r == 0 or t == 0:
            pieces = (Item(-2 if not r else -3, 0, 0, W, H),)
        else:
            first, last = _split(r, t)
            w1, h1 = z.dimensions(*first)
            w2, h2 = z.dimensions(*last)
            l, d = W - w2, H - h2
            tile = -3 if r >= t else -2
            pieces = (Item(index[first], 0, 0, w1, h1),
                      Item(index[last], l, d, w2, h2),
                      Item(-1, min(l, w1), min(d, h1), abs(l - w1), abs(d - h1)),
                      Item(tile, 0, h1, l, H - h1),
                      Item(tile, w1, 0, W - w1, d))
        index[r, t] = len(nodes)
        nodes.append(Node(W, H, pieces))
    return tuple(nodes)


def check_dag(W, H, a, b, loss, dag):
    """Independent local test. The split algorithm is not used in the test."""
    if not _positive(W, H, a, b) or type(loss) is not int or loss < 0:
        return False
    if type(dag) is not tuple or not dag:
        return False
    losses = []
    for idx, node in enumerate(dag):
        if (type(node) is not Node or not _positive(node.w, node.h)
                or node.w > W or node.h > H or type(node.items) is not tuple
                or not 1 <= len(node.items) <= 5):
            return False
        area, holes = 0, 0
        for item in node.items:
            if (type(item) is not Item or type(item.tag) is not int
                    or not _positive(item.w, item.h)
                    or type(item.x) is not int or type(item.y) is not int
                    or not 0 <= item.x <= node.w - item.w
                    or not 0 <= item.y <= node.h - item.h):
                return False
            area += item.w * item.h
            if item.tag == -1:
                holes += item.w * item.h
            elif item.tag in (-2, -3):
                w, h = (a, b) if item.tag == -2 else (b, a)
                if item.w % w or item.h % h:
                    return False
            elif 0 <= item.tag < idx:
                child = dag[item.tag]
                if ((item.w, item.h) != (child.w, child.h)
                        or item.w * item.h >= node.w * node.h):
                    return False
                holes += losses[item.tag]
            else:
                return False
        for i, j in combinations(node.items, 2):
            if (max(i.x, j.x) < min(i.x + i.w, j.x + j.w)
                    and max(i.y, j.y) < min(i.y + i.h, j.y + j.h)):
                return False
        if area != node.w * node.h:
            return False
        losses.append(holes)
    return (dag[-1].w, dag[-1].h, losses[-1]) == (W, H, loss)


def walk(dag, limit=10000):
    """Literal expansion, only for testing small examples. Yields all terminal boxes."""
    todo = [(len(dag) - 1, 0, 0)]
    used = 0
    while todo:
        ref, x, y = todo.pop()
        for item in dag[ref].items:
            if item.tag >= 0:
                todo.append((item.tag, x + item.x, y + item.y))
            else:
                used += 1
                if used > limit:
                    raise ValueError("use the recursive verifier for a large layout")
                yield Item(item.tag, x + item.x, y + item.y, item.w, item.h)


def rectangular_areas(r, s, u, v, d=2, J=2, L=2):
    """Construct the three-subrectangle packing on reduced lengths.

    The result consists of (a, b, W, H, count, grids, children). Local layouts
    use the order (b, a), whereas outer grid tags use the order (a, b).
    """
    if (not _positive(r, s, u, v, d, J, L) or u <= r or v <= s
            or min(J, L) < 2):
        raise ValueError("requires 0 < r < u, 0 < s < v, d >= 1 and J,L >= 2")
    a = u * v - r * s
    b = d * a + 1
    p = a * b
    f = b - 1
    w, h = p - f * u, p - f * v
    w0, h0 = w + r * b, h + s * b
    W, H = w0 + J * p, h0 + L * p
    X, Y = w + r * f + p, h0
    U, Z, K = w + r * f + b, w + r * f + r * b, h + s * f + s * b
    B, F = 2 * p + b, 2 * p + s * b
    S = (u - r) * v * b
    T = K + S
    R = T + (v - s) * f
    P = w0 + p
    grids = [
        Item(-2, 0, 0, w, F),
        Item(-3, 0, F, B, h),
        Item(-3, w, 0, p + r * b, h),
        Item(-2, w, K, p + r * f, S),
        Item(-3, U, T, p - b, (v - s) * f),
        Item(-2, U, R, p + (u - r) * f, r * (v - s) * b),
        Item(-2, Z, h, p - r * f, s * b),
        Item(-3, Z, h0, p - r * b, s * f),
        Item(-2, P, 0, p, s * b),
        Item(-3, P, s * b, p, h),
        Item(-2, B, h0, w, 2 * p),
    ]
    if r > 1:
        grids.append(Item(-3, B + w, h0, (r - 1) * b, 2 * p))
    if J > 2:
        grids += [Item(-3, w0 + 2 * p, 0, (J - 2) * p, h),
                  Item(-2, w0 + 2 * p, h, (J - 2) * p, F)]
    if L > 2:
        grids += [Item(-2, 0, h0 + 2 * p, w + J * p, (L - 2) * p),
                  Item(-3, w + J * p, h0 + 2 * p, r * b, (L - 2) * p)]
    children = (
        (X, Y, Layout(u - r, 1, b, f, v * b, v * f, b, a)),
        (w, T, Layout(r, 1, b, f, (v - s) * b, (v - s) * f, b, a)),
        (w, h, Layout(1, 1, r * b, r * f, s * b, s * f, b, a)),
    )
    return a, b, W, H, (W * H - u * v) // p, tuple(grids), children


def three_areas(m, J=2, L=2):
    """The square specialization with residue 2 and b = 2a + 1."""
    return rectangular_areas(2, 2, m, m, 2, J, L)


def three_check(a, b, W, H, n, grids, children):
    """Check the outer boxes and the nested fillings by area and separation."""
    if (not _positive(a, b, W, H, n) or type(grids) is not tuple or len(grids) > 16
            or type(children) is not tuple or len(children) != 3
            or any(type(item) is not tuple or len(item) != 3 for item in children)):
        return False
    rectangles = list(grids)
    lost = 0
    for X, Y, layout in children:
        if (type(layout) is not Layout or not layout.valid()
                or {layout.neg, layout.pos} != {a, b}):
            return False
        dag = make_dag(layout)
        if not check_dag(*layout.size, layout.neg, layout.pos, layout.loss, dag):
            return False
        rectangles.append(Item(-1, X, Y, *layout.size))
        lost += layout.loss
    for t in rectangles:
        if (type(t) is not Item or type(t.tag) is not int or t.tag not in (-1, -2, -3)
                or not _positive(t.w, t.h) or type(t.x) is not int or type(t.y) is not int
                or not 0 <= t.x <= W - t.w or not 0 <= t.y <= H - t.h):
            return False
        if t.tag == -2 and (t.w % a or t.h % b):
            return False
        if t.tag == -3 and (t.w % b or t.h % a):
            return False
    if any(t.tag == -1 for t in grids):
        return False
    for i, j in combinations(rectangles, 2):
        if (max(i.x, j.x) < min(i.x + i.w, j.x + j.w)
                and max(i.y, j.y) < min(i.y + i.h, j.y + j.h)):
            return False
    return (sum(t.w * t.h for t in rectangles) == W * H and
            W * H - lost == n * a * b)


def verify_three(A, B, a, b, n, plan):
    """Bind a three-rectangle certificate to the original board and requested count."""
    W, H, a, b, n = normalize(A, B, a, b, n)
    return (type(plan) is tuple and len(plan) == 7
            and _positive(*plan[:5]) and plan[:4] == (a, b, W, H)
            and plan[4] >= n and three_check(*plan))


def one_row_sufficient(W, H, a, b, k):
    """The one-row test with nonzero signed residues below their moduli."""
    base = PANEL * a * b
    if k <= 0 or min(W, H) < base:
        return False
    for x, y in ((W, H), (H, W)):
        for m, c in ((a, b), (b, a)):
            for sig in (1, -1):
                r, s = sig * x % m, sig * y % m
                if r * s != k:
                    continue
                if not any(t * x % c == k and t * y % c == 1 for t in (1, -1)):
                    continue
                f = pow(c, -1, m) * r % m
                alpha = Fraction(m - f, m)
                beta = Fraction(pow(m, -1, c), c)
                omega = min(max(alpha, beta), max(1 - alpha, 1 - beta))
                if W * H >= base**2 * (1 + 4 * s * omega):
                    return True
    return False


def _grid_tile(item, index, x0, y0, a, b):
    w, h = (a, b) if item.tag == -2 else (b, a)
    row, col = divmod(index, item.w // w)
    return x0 + item.x + col * w, y0 + item.y + row * h, w, h


class ThreeReader:
    """Read one tile of an independently verified three-subrectangle certificate."""
    def __init__(self, plan):
        if type(plan) is not tuple or len(plan) != 7 or not three_check(*plan):
            raise ValueError("invalid three-rectangle certificate")
        self.a, self.b, self.W, self.H, self.count, self.outer, children = plan
        self.nodes = []
        p = self.a * self.b
        for X, Y, z in children:
            dag, totals = make_dag(z), []
            for node in dag:
                totals.append(sum(totals[i.tag] if i.tag >= 0 else
                                  0 if i.tag == -1 else i.w * i.h // p
                                  for i in node.items))
            self.nodes.append((X, Y, z.neg, z.pos, dag, totals))

    def tile_at(self, index):
        """Return (x, y, width, height) in normalized coordinates, starting at zero."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        p = self.a * self.b
        for grid in self.outer:
            q = grid.w * grid.h // p
            if index < q:
                return _grid_tile(grid, index, 0, 0, self.a, self.b)
            index -= q
        for x, y, a, b, dag, totals in self.nodes:
            if index >= totals[-1]:
                index -= totals[-1]
                continue
            slot = len(dag) - 1
            while True:
                for item in dag[slot].items:
                    if item.tag == -1:
                        continue
                    q = totals[item.tag] if item.tag >= 0 else item.w * item.h // p
                    if index >= q:
                        index -= q
                    elif item.tag < 0:
                        return _grid_tile(item, index, x, y, a, b)
                    else:
                        x, y = x + item.x, y + item.y
                        slot = item.tag
                        break
                else:
                    raise ArithmeticError("incorrect local count")
        raise ArithmeticError("incorrect outer count")


def main():
    from argparse import ArgumentParser
    from json import dumps
    import sys

    parser = ArgumentParser(description=__doc__)
    for name in ("A", "B", "a", "b", "n"):
        parser.add_argument(name, type=lambda t: int(t, 0),
                            help="positive decimal, binary (0b) or hexadecimal integer")
    parser.add_argument("--tile", type=lambda t: int(t, 0),
                        help="zero-based tile index in a three-rectangle construction")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    args = parser.parse_args()
    inputs = (args.A, args.B, args.a, args.b, args.n)
    try:
        W, H, a, b, _ = normalize(*inputs)
        answer, basis = classify(*inputs)
        report = dict(result={None: "UNKNOWN", True: "YES", False: "NO"}[answer],
                      proof=basis, normalized_board=[W, H], normalized_tile=[a, b])
        if args.tile is not None:
            plan = three_witness(*inputs)
            if plan is None:
                parser.error("this input is outside the three-rectangle construction")
            if not 0 <= args.tile < args.n:
                parser.error("tile index outside the requested count")
            scale = gcd(args.a, args.b)
            if not verify_three(*inputs, plan):
                raise ArithmeticError("certificate does not match the requested input")
            report["tile"] = [scale * v for v in ThreeReader(plan).tile_at(args.tile)]
        print(dumps(report))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
