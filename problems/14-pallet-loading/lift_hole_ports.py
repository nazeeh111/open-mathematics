"""Construct actual rectangular grids from a checked hole record in binary time.

Each character in the short phase lists becomes a run of rows. A one-spare
passage can temporarily contain two copies of that character, so multiplying
the displayed occurrences by their multiplicities alone would be incorrect.
We use periodic rank weights instead.
"""

from itertools import accumulate, pairwise, product

from comparable_rows import Span, _ends, _path, _pins, _project
from opposed_rows import opposed_spans
from phase_strands import Layout, check_layout
from single_spare import accepts, word
from waste_kernel import Grid

from hole_ports import _need, _process


def _anchored(a, b, D, A, B, I, J, pins, upper):
    """Extend upper retirement pins to suffixes and lower births to prefixes."""
    P = a * b
    # Exterior indices are -1 and D. Prefix stop is exclusive.
    keys = tuple(product(I, reversed(J)))
    prefix = {k: -1 for k in keys}
    suffix = {k: D + 1 for k in keys}
    for key, t, val in pins:
        if val:
            if t == -1 or (not upper and t < D):
                prefix[key] = max(prefix[key], t + 1)
            else:
                suffix[key] = min(suffix[key], t)
    cuts = {0, D}
    for i, j in keys:
        k = i, j
        c = A[i] + b * (((B[j] - A[i]) * pow(b, -1, a)) % a)
        p = max(prefix[k], prefix.get((i - 1, j), -1), prefix.get((i, j + 1), -1))
        s = min(suffix[k], suffix.get((i - 1, j), D + 1), suffix.get((i, j + 1), D + 1))
        if p >= 0:
            p = min(D + 1, p + (c - p) % P)
        if s <= D:
            s = max(-1, s - (s - c) % P)
        prefix[k], suffix[k] = p, s
        if 0 < p < D:
            cuts.add(p)
        if 0 < s < D:
            cuts.add(s)

    def truth(k, t):
        return t < prefix[k] or t >= suffix[k]

    for key, t, val in pins:
        lo = t if t in (-1, D) or upper else -1
        hi = t if t in (-1, D) or not upper else D
        if val:
            _need(hi < prefix[key] or lo >= suffix[key] or prefix[key] >= suffix[key])
        else:
            _need(prefix[key] <= lo and hi < suffix[key])

    def order(t, U, V):
        ans = []
        k = 0
        V = list(V)
        for i in U:
            while k < len(V) and truth((i, V[k]), t):
                ans.append(~B[V[k]])
                k += 1
            ans.append(A[i])
        ans.extend(~B[j] for j in V[k:])
        return tuple(ans)

    return cuts, order


def _comparable(a, b, D, left, right, start, end):
    p, q = start
    r, s = end
    A, B = _project(left)
    u, v = len(A), len(B)
    _need(_project(right) == (A, B))
    _need(u < b and v < a and max(A, default=0) < b and max(B, default=0) < a)
    for row, i, j in ((left, p, q), (right, r, s)):
        _need(0 <= i <= u and 0 <= j <= v)
        _need(_project(row[: i + j]) == (A[:i], B[:j]))
    if p > r or q > s:
        _need(p >= r and q >= s)
        other = _comparable(
            a, b, D, left[::-1], right[::-1], (u - p, v - q), (u - r, v - s)
        )
        return [
            Span(z.lo, z.hi, z.top[::-1], z.label, z.copies, z.bottom[::-1])
            for z in other
        ]

    vertices, F, G, ta, tb = _path(a, b, D, A, B, left, right, p, q, r, s)
    up, down = [], []
    _ends(up, left, -1, range(p, u), range(q, v))
    _ends(up, right, D, range(r, u), range(s, v))
    _ends(down, left, -1, range(p), range(q))
    _ends(down, right, D, range(r), range(s))
    _pins(q, s, v, F, G, ta, up, down)
    _pins(p, r, u, G, F, tb, up, down, True)
    top_cuts, top = _anchored(a, b, D, A, B, range(p, u), range(q, v), up, True)
    low_cuts, low = _anchored(a, b, D, A, B, range(r), range(s), down, False)

    changes = top_cuts | low_cuts
    out = []
    for (x, y), (z, w) in pairwise(vertices):
        lo, hi = x + y, z + w
        I = [i for i in range(r) if i < p or x >= F[i]]
        J = [j for j in range(s) if j < q or y >= G[j]]
        K = [i for i in range(p, u) if i >= r or z <= F[i]]
        L = [j for j in range(q, v) if j >= s or w <= G[j]]
        if x == z:
            phase = x % b
            count = b - sum(f == x for f in F.values())
        else:
            phase = ~(y % a)
            count = a - sum(g == y for g in G.values())
        cuts = sorted({lo, hi, *(c for c in changes if lo < c < hi)})
        for i, j in pairwise(cuts):
            out.append(Span(i, j, low(i, I, J), phase, count, top(i, K, L)))
    return out


def _spans(a, b, A, B, X, Y, d, L, R):
    """Construct a passage with at most two changes per ordinary comparison."""
    _need(accepts(a, b, A, B, X, Y, d, L, R))
    method = _comparable if (X[0] - Y[0]) * (X[1] - Y[1]) >= 0 else opposed_spans
    return method(a, b, d, word(A, B, L), word(A, B, R), X, Y)


def _size(R, group):
    token, first = group
    return min(i for i in R.tokens[token][2] if i > first) - first


def _prefix(width, sizes):
    """Weights by projection rank, with total weight width per cycle."""
    prefix = tuple(accumulate(sizes, initial=0))
    used = prefix[-1]
    _need(len(sizes) < width and all(n >= 0 for n in sizes) and used < width)

    def weight(rank):
        cycles, rest = divmod(rank, width)
        spare = max(0, rest - len(sizes)) * (width - used) // (width - len(sizes))
        return cycles * width + prefix[min(rest, len(sizes))] + spare

    return weight


def _lift(passage, weights):
    """Give (phase, copies) pairs without expanding the middle run."""
    ranks = [0, 0]
    runs = (
        [(c, 1) for c in passage.bottom]
        + [(passage.label, passage.copies)]
        + [(c, 1) for c in passage.top]
    )
    for c, amount in runs:
        kind = int(c < 0)
        old = ranks[kind]
        ranks[kind] += amount
        count = weights[kind](ranks[kind]) - weights[kind](old)
        if count > 0:
            yield c, count


def _central(R, port):
    left, right, core, pre, post, L, U, low, high = port
    a, b = R.z.a, R.z.b
    A, B = R._expand(core)
    pa = tuple((R.phase(token) - L) % b for token, _ in A)
    pb = tuple((R.phase(token) - L) % a for token, _ in B)
    ranks = [tuple(map(len, R._expand(face))) for face in (pre, post)]
    orders = [
        tuple(sum((x, i, j) in R.truth for j in B) for i in A) for x in (left, right)
    ]
    pieces = _spans(a, b, pa, pb, *ranks, U - L, *orders)
    _need(pieces is not None)
    weights = (
        _prefix(b, tuple(_size(R, g) for g in A)),
        _prefix(a, tuple(_size(R, g) for g in B)),
    )
    for piece in pieces:
        yield L + piece.lo, L + piece.hi, low, high, L, _lift(piece, weights)


def _ordinary(R, strip):
    """Extend endpoint comparisons across the strip by directed reachability."""
    first, last, L, U, low, high = strip
    A, B = R.atomic[first]
    a, b = R.z.a, R.z.b
    P = a * b
    inverse = pow(b, -1, a)
    left, right = {}, {}
    cuts = {L, U}
    for i, j in product(range(len(A)), range(len(B) - 1, -1, -1)):
        p, q = R.phase(A[i][0]), R.phase(B[j][0])
        renewal = p + b * ((q - p) * inverse % a)
        d = max(left.get((i - 1, j), L), left.get((i, j + 1), L))
        if (first, A[i], B[j]) in R.truth:
            d = max(d, L + 1)
        if d > L:
            d = min(U, d + (renewal - d) % P)
        left[i, j] = d
        cuts.add(d)
        d = min(right.get((i - 1, j), U), right.get((i, j + 1), U))
        if (last, A[i], B[j]) in R.truth:
            d = min(d, U - 1)
        if d < U:
            d = max(L, d - (d - renewal) % P)
        right[i, j] = d
        cuts.add(d)

    def order(x):
        j = 0
        word = []
        for i, g in enumerate(A):
            while j < len(B) and (x < left[i, j] or x >= right[i, j]):
                word.append((~R.phase(B[j][0]), _size(R, B[j])))
                j += 1
            word.append((R.phase(g[0]), _size(R, g)))
        word.extend((~R.phase(g[0]), _size(R, g)) for g in B[j:])
        return word

    for x, y in pairwise(sorted(cuts)):
        yield x, y, low, high, 0, order(x)


def _starts(z, pieces):
    """Keep each row run open until its phase, level or size changes."""
    active = {}
    end = None

    def close(key, stop):
        y, code, count = key
        w, h, r = (z.b, z.a, code) if code >= 0 else (z.a, z.b, ~code)
        start = active.pop(key)
        first = start + (r - start) % w
        if first < stop:
            yield Grid(first, y, w, h, 1 + (stop - 1 - first) // w, count)

    for x, end, y, top, offset, rows in pieces:
        current = set()
        for c, count in rows:
            if c >= 0:
                h, code = z.a, (c + offset) % z.b
            else:
                h, code = z.b, ~((~c + offset) % z.a)
            key = y, code, count
            current.add(key)
            active.setdefault(key, x)
            y += h * count
        _need(y == top)
        for key in sorted(active.keys() - current):
            yield from close(key, x)
    for key in sorted(active):
        yield from close(key, end)


def reconstruct(z, specs, bits, *, budget=None):
    """Return checked grids, or None if the hole record is rejected."""
    try:
        _, report, machine = _process(z, specs, bits, budget)
    except (TypeError, ValueError):
        return None
    R = machine.rel
    grids = []
    for source, build in ((R.ordinary, _ordinary), (R.ports, _central)):
        for strip in source:
            grids.extend(_starts(z, build(R, strip)))
    result = Layout(tuple(grids), report.holes)
    if not check_layout(z, result):
        raise ArithmeticError("grid reconstruction failed")
    return result
