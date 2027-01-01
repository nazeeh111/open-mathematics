"""Join two comparable openings with one spare period of height.

A nonnegative token p is a tile of width b and height a, phase p.
Token ~q is a tile of width a and height b, phase q. Use phases relative
to cut zero. Exterior orders read from bottom to top. Each port gives
the two counts below the opening. comparable_spans does not expand any
numerical dimension. comparable_rows is for explicit boards only.
"""

from bisect import bisect_right
from itertools import pairwise
from math import gcd
from typing import NamedTuple


class Span(NamedTuple):
    """In each column of [lo,hi) read bottom, copies of label, then top."""

    lo: int
    hi: int
    bottom: tuple[int, ...]
    label: int
    copies: int
    top: tuple[int, ...]


def _need(test):
    if not test:
        raise ValueError("incompatible port data")


def _residue(a, b, p, q):
    return p + b * (((q - p) * pow(b, -1, a)) % a)


def _clocks(w, h, labels, positions):
    t = 0
    out = {}
    for i in positions:
        t += h * (((labels[i] - t) * pow(h, -1, w)) % w)
        out[i] = t
    return out


def _lookup(order):
    result = []
    j = 0
    for token in order:
        if token >= 0:
            result.append(j)
        else:
            j += 1
    return result


def _bounds(a, b, D, A, B, L, R, p, q, r, s, F, G):
    """Last and first visit requirements at the clocks F, in width units."""
    P = a * b
    tail = _clocks(a, b, B, reversed(range(len(B))))
    last, first = {}, {}
    outside = False
    for i in F:
        late = 0
        for j in range(q, len(B)):
            # True left anchors. B_j before A_i must be abandoned before
            # A_i retires, unless B_j has already reached its own clock.
            e = max(
                (_residue(a, b, A[h], B[k]) - F[h] + tail[j] - tail[k]
                 for h in range(p, i + 1) for k in range(j, L[h])),
                default=0,
            )
            if j >= s:
                outside |= e > 0
            else:
                e = min(e, G[j])
            late = max(late, e)
        last[i] = late
        early = D
        for j in range(s):
            # False right anchors. Force A_i to enter before the last
            # possible change if B_j is already strictly below the packet.
            t = min(
                (D - (D - _residue(a, b, A[h], B[k])) % P
                 - F[h] - (tail[k] - tail[j])
                 for h in range(i, r) for k in range(R[h], j + 1)),
                default=D,
            )
            if j >= q:
                t = max(t, G[j])
            early = min(early, t)
        first[i] = early
    return last, first, outside


def _visits(vertices, clocks):
    return {
        i: (c + min(y for x, y in vertices if x == c),
            c + max(y for x, y in vertices if x == c))
        for i, c in clocks.items()
    }


def _path(a, b, D, A, B, left, right, p, q, r, s):
    F = _clocks(b, a, A, range(p, r))
    G = _clocks(a, b, B, range(q, s))
    X = max(F.values(), default=0)
    Y = max(G.values(), default=0)
    X += a * (((D - X) * pow(a, -1, b)) % b)
    Y += b * (((D - Y) * pow(b, -1, a)) % a)
    spare = D - X - Y
    _need(spare >= 0 and spare % (a*b) == 0)
    m, M, move_y = _bounds(a, b, D, A, B, _lookup(left), _lookup(right),
                            p, q, r, s, F, G)
    n, N, move_x = _bounds(b, a, D, B, A, _lookup(~x for x in left),
                            _lookup(~x for x in right), q, p, s, r, G, F)
    _need(not (move_x and move_y))
    if move_x:
        X += spare
    else:
        Y += spare
    above = [(F[i], m[i]) for i in F] + [(min(X, N[j]), G[j]) for j in G]
    below = [(F[i], min(Y, M[i])) for i in F] + [(n[j], G[j]) for j in G]
    _need(all(0 <= x <= X and 0 <= y <= Y and x % a == 0 and y % b == 0
              for x, y in above + below))

    # Rise as late as possible. Split long steps only at active clocks.
    vertices = [(0, 0)]
    ys = sorted(set(G.values()))
    for x in sorted({0, X, *(u for u, v in above + below)}):
        old, y = vertices[-1]
        if old < x:
            vertices.append((x, y))
        _need(all(y <= hi for u, hi in below if x == u))
        hi = Y if x == X else max([y] + [v for u, v in above if u == x])
        if hi > y:
            vertices.extend((x, h) for h in ys if y < h < hi)
            vertices.append((x, hi))
    visits_a = _visits(vertices, F)
    visits_b = _visits([(y, x) for x, y in vertices], G)
    return vertices, F, G, visits_a, visits_b


def _pins(q, s, v, F, G, visits, upper, lower, flip=False):
    def emit(data, i, j, t, value):
        key = (j, i) if flip else (i, j)
        data.append((key, t, value != flip))
    for i, (birth, death) in visits.items():
        for j in range(q, v):
            if j >= s or death - F[i] < G[j]:
                emit(upper, i, j, death, False)
        for j in range(s):
            if j < q or birth - F[i] > G[j]:
                emit(lower, i, j, birth - 1, True)


def _ordinary(a, b, D, A, B, I, J, pins):
    """Compute orders by propagating time intervals, independent of width."""
    P = a * b
    cuts = {(i, j): _residue(a, b, A[i], B[j]) for i in I for j in J}
    changes = {-1, 0, D}
    starts = {k: [] for k in cuts}
    stops = {k: [] for k in cuts}
    for (h, k), t, val in pins:
        if not val:
            continue
        reached = {}
        for i in range(h, I.stop):
            for j in range(k, J.start - 1, -1):
                key = i, j
                if key == (h, k):
                    lo = hi = t
                else:
                    # All incoming intervals contain the same source time.
                    prev = [reached[e] for e in ((i-1, j), (i, j+1)) if e in reached]
                    lo = min(x for x, y in prev)
                    hi = max(y for x, y in prev)
                c = cuts[key]
                lo = max(-1, lo - (lo-c) % P)
                hi = min(D, hi + P - 1 - (hi-c) % P)
                reached[key] = lo, hi
                starts[key].append(lo)
                stops[key].append(hi+1)
                changes.update((lo, hi+1))
    for key in cuts:
        starts[key].sort()
        stops[key].sort()

    def true(key, x):
        return bisect_right(starts[key], x) > bisect_right(stops[key], x)

    _need(all(true(key, t) == val for key, t, val in pins))

    def order(t, ix, jx):
        jj = list(jx)
        pos = 0
        ans = []
        for i in ix:
            while pos < len(jj) and true((i, jj[pos]), t):
                ans.append(~B[jj[pos]])
                pos += 1
            ans.append(A[i])
        ans.extend(~B[j] for j in jj[pos:])
        return tuple(ans)
    return changes, order


def _ends(data, order, t, ix, jx):
    counts = _lookup(order)
    data.extend(((i, j), t, j < counts[i]) for i in ix for j in jx)


def _project(word):
    return (tuple(c for c in word if c >= 0),
            tuple(~c for c in word if c < 0))


def _connect(a, b, D, left, right, start, end):
    p, q = start
    r, s = end
    A, B = _project(left)
    u, v = len(A), len(B)
    _need(_project(right) == (A, B))
    _need(u < b and v < a and max(A, default=0) < b and max(B, default=0) < a)
    for word, i, j in ((left, p, q), (right, r, s)):
        _need(0 <= i <= u and 0 <= j <= v)
        _need(_project(word[:i+j]) == (A[:i], B[:j]))
    if p > r or q > s:
        _need(p >= r and q >= s)
        other = _connect(a, b, D, left[::-1], right[::-1],
                         (u-p, v-q), (u-r, v-s))
        return [Span(z.lo, z.hi, z.top[::-1], z.label, z.copies, z.bottom[::-1])
                for z in other]

    vertices, F, G, ta, tb = _path(a, b, D, A, B, left, right, p, q, r, s)
    up, down = [], []
    _ends(up, left, -1, range(p, u), range(q, v))
    _ends(up, right, D, range(r, u), range(s, v))
    _ends(down, left, -1, range(p), range(q))
    _ends(down, right, D, range(r), range(s))
    _pins(q, s, v, F, G, ta, up, down)
    _pins(p, r, u, G, F, tb, up, down, True)
    top_cuts, top = _ordinary(a, b, D, A, B, range(p, u), range(q, v), up)
    low_cuts, low = _ordinary(a, b, D, A, B, range(r), range(s), down)

    changes = top_cuts | low_cuts
    out = []
    for (x, y), (z, w) in pairwise(vertices):
        lo, hi = x+y, z+w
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


def comparable_spans(a, b, D, left, right, start, end):
    """Return compressed cross sections or None for inconsistent data."""
    try:
        _need(all(type(c) is int for c in (a, b, D)) and 2 <= a < b
              and gcd(a, b) == 1 and D >= 0)
        for seq in left, right, start, end:
            _need(type(seq) in (tuple, list) and all(type(c) is int for c in seq))
        _need(len(start) == len(end) == 2)
        return _connect(a, b, D, tuple(left), tuple(right), start, end)
    except ValueError:
        return None


def comparable_rows(a, b, D, left, right, start, end):
    """Expand a solution into D column words for explicit-size boards."""
    spans = comparable_spans(a, b, D, left, right, start, end)
    if spans is None:
        return None
    out = []
    for z in spans:
        row = z.bottom + (z.label,) * z.copies + z.top
        out.extend([row] * (z.hi - z.lo))
    return out
