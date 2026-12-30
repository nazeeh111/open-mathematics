"""Necessary pallet-loading tests from saturated columns and rows.

fits(A,B,a,b,n,k) tests two rounds with k long-horizontal tiles.
partition_fits applies a partition with singletons through cutoff-1 and
one final interval. split searches for a surviving count for that test.
A surviving count alone is never a packing certificate.
"""
from fractions import Fraction
from functools import lru_cache

from cyclic import normalized
from three import floor_hull


@lru_cache(512)
def _lines(H, u, v, g, h):
    """Upper hull of (degree, residual capacity) for g <= degree <= h."""
    return tuple((d+g, c) for d, c in floor_hull(-v, H-v*g, u, h-g))


@lru_cache(512)
def _edges(H, u, v, g):
    """Support of restricted and unrestricted columns at all their bends."""
    q = H//v
    unrestricted = _lines(H, u, v, g, q)
    restricted = _lines(H, u, v, g, q-1)
    slopes = {(0, 1)}
    for points in (unrestricted, restricted):
        for (d, a), (e, b) in zip(points, points[1:]):
            slopes.add((a-b, e-d))
    out = []
    for w, den in sorted(slopes):
        R = max(c*den+d*w for d, c in restricted)
        U = max(c*den+d*w for d, c in unrestricted)
        out.append((w, den, R, U-R))
    return tuple(out)


def _bounds(H, u, v, p, f, g):
    """Rows w*J + den*c <= rhs, assuming p*g <= J <= p*(Q-1)+f."""
    q = H//v
    if g == q:
        return ((0, 1, p*((H-v*q)//u)),)
    return tuple((w, den, p*R+f*diff)
                 for w, den, R, diff in _edges(H, u, v, g))


def _capacity(H, u, v, p, J, f, g):
    """Maximum unmarked incidences, or -1 if no degree list exists."""
    if not p*g <= J <= p*(H//v-1)+f:
        return -1
    return min((rhs-w*J)//den for w, den, rhs in _bounds(H, u, v, p, f, g))


@lru_cache(512)
def _probes(W, u, v):
    """Rows z*K <= r*c + s*e through the first unit interval."""
    P = W//u
    hull = _lines(W, u, v, 0, W//v)
    probes = []
    for (j, i), (b, a) in zip(hull, hull[1:]):
        z, d = i-a, b-j
        t = (i-P)*d+j*z
        if t >= d:
            break
        if z:
            probes.append((z, d-t, t))
    z, d = min(((P+1-i, j) for j, i in hull if j),
               key=lambda pair: Fraction(*pair))
    probes.append((z, 0, d))
    return tuple(probes)


def _test(W, H, u, v, K, J, f, g):
    P = W//u
    c = _capacity(H, u, v, P, J, f, g)
    e = _capacity(H, u, v, P+1, J, f, 0)
    return min(c, e) >= 0 and all(
        z*K <= r*c+s*e for z, r, s in _probes(W, u, v))


def _forced(W, H, u, v, K, J, g):
    """At least this many columns must saturate in some sample."""
    lo, hi = -1, W//u
    if not _test(W, H, u, v, K, J, hi, g):
        return None
    while hi-lo > 1:
        mid = (hi+lo)//2
        if _test(W, H, u, v, K, J, mid, g):
            hi = mid
        else:
            lo = mid
    return hi


def _marking(W, H, u, v, K, J, rounds, cutoff):
    f = g = 0
    for i in range(rounds):
        if i+1 == rounds:
            return (_test(W, H, u, v, K, J, W//u, g)
                    and _test(H, W, v, u, K, J, H//v, f))
        x = _forced(W, H, u, v, K, J, g)
        if x is None:
            return False
        y = _forced(H, W, v, u, K, J, f)
        if y is None:
            return False
        if cutoff is not None:
            x, y = min(cutoff, x), min(cutoff, y)
        if (x, y) == (f, g):
            return True
        f, g = x, y
    raise ArithmeticError("expected a positive iteration count")


def _dims(A, B, a, b, n):
    W, H, u, v, _ = normalized(A, B, a, b, n)
    return W, H, min(u, v), max(u, v)


def _test_split(dims, n, k, rounds, cutoff):
    W, H, a, b = dims
    if type(k) is not int or not 0 <= k <= n:
        raise ValueError("expected a long-horizontal count in [0,n]")
    l = n-k
    if a == b:
        return n <= W*H
    if k > W//b*(H//a) or l > W//a*(H//b):
        return False
    if not k or not l:
        return True
    return (_marking(W, H, a, b, k, l, rounds, cutoff)
            and _marking(W, H, b, a, l, k, rounds, cutoff))


def fits(A, B, a, b, n, k, rounds=2):
    """Test a given number of rounds with both markings."""
    if type(rounds) is not int or rounds < 1:
        raise ValueError("expected a positive number of rounds")
    return _test_split(_dims(A, B, a, b, n), n, k, rounds, None)


def _check_cutoff(cutoff):
    if type(cutoff) is not int or cutoff < 0:
        raise ValueError("expected a nonnegative integer cutoff")


def partition_fits(A, B, a, b, n, k, cutoff=32):
    """Use the partition {0},...,{cutoff-1},[cutoff,end], omitting empty sets."""
    _check_cutoff(cutoff)
    return _test_split(_dims(A, B, a, b, n), n, k, 2*cutoff+1, cutoff)


def _axes(W, H, a, b):
    # Perpendicular axes for one marking are adjacent. The last Boolean
    # says whether K (the unmarked count) equals n-k instead of k.
    return ((W, H, a, b, False), (H, W, b, a, False),
            (W, H, b, a, True), (H, W, a, b, True))


def _local_rows(W, H, u, v, n, f, g):
    """Rows a*K+b*c+d*e <= rhs with K the unmarked count."""
    P, Q = W//u, H//v
    yield 1, 0, 0, n-P*g
    yield -1, 0, 0, P*(Q-1)+f-n
    yield 0, -1, 0, 0
    yield 0, 0, -1, 0
    for w, den, rhs in _bounds(H, u, v, P, f, g):
        yield -w, den, 0, rhs-w*n
    for w, den, rhs in _bounds(H, u, v, P+1, f, 0):
        yield -w, 0, den, rhs-w*n
    for z, r, s in _probes(W, u, v):
        yield z, -r, -s, 0


def _project(rows, index):
    """Eliminate one real height only for the preliminary interval bound."""
    upper = [r for r in rows if r[index] > 0]
    lower = [r for r in rows if r[index] < 0]
    yield from (r for r in rows if r[index] == 0)
    for r in upper:
        for s in lower:
            yield tuple(r[index]*y-s[index]*x for x, y in zip(r, s))


def _system(axes, n, box, lo, hi):
    """Necessary system on a box of saturation counts, or None if empty."""
    rows = []
    for j, (W, H, u, v, rev) in enumerate(axes):
        f, g = box[j][1], box[j ^ 1][0]
        local = list(_local_rows(W, H, u, v, n, f, g))
        if rev:
            local = [(-a, b, c, d-a*n) for a, b, c, d in local]
        for a, _, _, d in _project(list(_project(local, 1)), 2):
            if a > 0:
                hi = min(hi, d//a)
            elif a < 0:
                lo = max(lo, -(-d//a))
            elif d < 0:
                return None
        if lo > hi:
            return None
        for a, b, c, d in local:
            rows.append((a, *(0,)*(2*j), b, c, *(0,)*(6-2*j), d))
    rows.extend([(1, *(0,)*8, hi), (-1, *(0,)*8, -lo)])
    return lo, hi, rows


def split(A, B, a, b, n, cutoff=32):
    """Return one split passing the partition test, or None if none pass.

    For short intervals check each remaining count directly. Otherwise use
    the integer program and refine a box of possible saturation counts if
    its witness does not pass the full partition test.
    """
    _check_cutoff(cutoff)
    dims = W, H, a, b = _dims(A, B, a, b, n)
    h, v = W//b*(H//a), W//a*(H//b)
    if n <= h:
        return n
    if n <= v:
        return 0
    if a == b or n > min(h+v, W*H//(a*b)):
        return None

    def passes(k):
        return _test_split(dims, n, k, 2*cutoff+1, cutoff)

    axes = _axes(*dims)
    box = tuple((0, w//u) for w, _, u, _, _ in axes)
    stack = [(box, n-v, h)]
    while stack:
        box, lo, hi = stack.pop()
        system = _system(axes, n, box, lo, hi)
        if system is None:
            continue
        lo, hi, rows = system
        if hi-lo < 192:
            for k in range(lo, hi+1):
                if passes(k):
                    return k
            continue
        for k in dict.fromkeys((lo, hi, (lo+hi)//2)):
            if passes(k):
                return k
        from sample_lattice import lattice_point
        point = lattice_point(rows)
        if point is None:
            continue
        if passes(point[0]):
            return point[0]
        width, j = max((min(right, cutoff)-left, i)
                       for i, (left, right) in enumerate(box))
        if not width:
            raise ArithmeticError("integer program disagrees with partition test")
        left, right = box[j]
        mid = left+width//2
        for bounds in ((left, mid), (mid+1, right)):
            child = box[:j]+(bounds,)+box[j+1:]
            stack.append((child, lo, hi))
    return None
