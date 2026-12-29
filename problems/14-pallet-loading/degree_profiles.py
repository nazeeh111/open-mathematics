"""Degree lists for the finite Gale--Ryser test in saturated-lines.tex.

A list is a tuple of (degree, multiplicity) pairs in increasing degree
order. For fixed length, total degree and required integral capacity,
canonical() finds a most balanced list using polynomial bit operations.
The finite search uses the smaller sample range for each marking. The
verifiers take either eight capacities or two with a prescribed split.
"""
from saturated_lines import _axes, _dims, _lines, _probes


def _best(H, u, v, p, J, left, right):
    """Maximal unmarked incidences for p degrees restricted to [left,right]."""
    if not p*left <= J <= p*right:
        return -1
    hull = _lines(H, u, v, left, right)
    if len(hull) == 1:
        return p*hull[0][1]
    for (d, c), (e, b) in zip(hull, hull[1:]):
        if J <= p*e:
            return ((p*e-J)*c+(J-p*d)*b)//(e-d)
    raise ArithmeticError("missing hull edge")


def cost(H, u, v, profile):
    return sum(n*((H-d*v)//u) for d, n in profile)


def canonical(H, u, v, p, J, C):
    """A universal minimum-spread profile for a prescribed capacity, or None.

    There are p lines of length H. Marked tiles use v per line, unmarked
    tiles use u. Require J marked hits and room for C unmarked hits.
    """
    if (any(type(z) is not int for z in (H, u, v, p, J, C))
            or min(H, u, v, p) < 1 or min(J, C) < 0):
        raise ValueError("expected positive dimensions and nonnegative counts")
    Q = H//v
    if _best(H, u, v, p, J, 0, Q) < C:
        return None
    # The largest feasible minimum and smallest feasible maximum occur
    # together, since all improving exchanges stay within the old range.
    x, hi = 0, J//p+1
    while hi-x > 1:
        mid = (x+hi)//2
        if _best(H, u, v, p, J, mid, Q) >= C:
            x = mid
        else:
            hi = mid
    lo, z = (J-1)//p, Q
    while z-lo > 1:
        mid = (lo+z)//2
        if _best(H, u, v, p, J, 0, mid) >= C:
            z = mid
        else:
            lo = mid
    if x == z:
        return ((x, p),)
    if z == x+1:
        return ((x, z*p-J), (z, J-x*p))
    # A possible middle degree uniquely minimizes the interior residue.
    # A linear functional of the truncated hull finds such a minimizer.
    y, hy = max(_lines(H, u, v, x+1, z-1), key=lambda r: v*r[0]+u*r[1])
    hx, hz = (H-x*v)//u, (H-z*v)//u
    det = (y-x)*(hz-hx)-(z-x)*(hy-hx)
    if det <= 0:
        raise ArithmeticError("interior point is not below the chord")
    ny, r = divmod((J-p*x)*(hz-hx)-(C-p*hx)*(z-x), det)
    nz, s = divmod(J-p*x-ny*(y-x), z-x)
    nx = p-ny-nz
    if r or s or nx <= 0 or ny < 0 or nz <= 0:
        raise ArithmeticError("nonintegral or invalid terminal list")
    result = tuple((d, n) for d, n in ((x, nx), (y, ny), (z, nz)) if n)
    if cost(H, u, v, result) != C:
        raise ArithmeticError("wrong capacity")
    return result


def compatible(columns, rows):
    """Gale--Ryser inequalities for the two margins, without expansion."""
    if sum(d*n for d, n in columns) != sum(d*n for d, n in rows):
        return False
    q = sum(n for d, n in rows)
    if any(d > q for d, n in columns):
        return False
    total = s = 0
    for degree, n in rows:
        s += n
        total += degree*n
        if total < sum(max(0, d-q+s)*r for d, r in columns):
            return False
    return True


def _covers(W, u, v, K, c, e):
    return all(r*c+s*e >= z*K for z, r, s in _probes(W, u, v))


def _case(A, B, a, b, n, k):
    dims = W, H, a, b = _dims(A, B, a, b, n)
    if type(k) is not int or not 0 <= k <= n:
        raise ValueError("expected a long-horizontal count in [0,n]")
    if a == b:
        return () if n <= W*H else None
    if k > W//b*(H//a) or n-k > W//a*(H//b):
        return None
    if k in (0, n):
        return ()
    return _axes(*dims)


def verify(A, B, a, b, n, k, proof):
    """Verify passage of the profile test. A success need not be a packing."""
    axes = _case(A, B, a, b, n, k)
    if axes is None or type(proof) is not tuple or len(proof) != 2*len(axes):
        return False
    if any(type(c) is not int or c < 0 or c > 2*A*B for c in proof):
        return False
    if not axes:
        return True
    lists = []
    for j, (W, H, u, v, rev) in enumerate(axes):
        K, J = (n-k, k) if rev else (k, n-k)
        c, e = proof[2*j:2*j+2]
        if not _covers(W, u, v, K, c, e):
            return False
        for i, cap in enumerate((c, e)):
            profile = canonical(H, u, v, W//u+i, J, cap)
            if profile is None:
                return False
            lists.append(profile)
    return all(compatible(lists[i+r], lists[i+2+s])
               for i in (0, 4) for r in (0, 1) for s in (0, 1))


def _candidate_range(W, H, u, v, K, J):
    """Inclusive low-capacity range after a length bound and balancing."""
    p, q = W//u, H//v
    best = _best(H, u, v, p, J, 0, q)
    other = _best(H, u, v, p+1, J, 0, q)
    d, rem = divmod(J, p)
    least = (p-rem)*((H-d*v)//u)+rem*((H-(d+1)*v)//u)
    for z, r, s in _probes(W, u, v):
        if r:
            least = max(least, (z*K-s*other+r-1)//r)
        elif s*other < z*K:
            return 1, 0
    return least, best


def _column_pair(W, H, u, v, K, J, c):
    """Canonical lists at c and the least sufficient high capacity."""
    e = 0
    for z, r, s in _probes(W, u, v):
        if s:
            e = max(e, (z*K-r*c+s-1)//s)
        elif r*c < z*K:
            return None
    P = W//u
    d = canonical(H, u, v, P, J, c)
    high = canonical(H, u, v, P+1, J, e)
    if d is None or high is None:
        return None
    return d, high


def _row_maximum(W, u, v, q, J, columns):
    """Largest row target compatible with all supplied column lists."""
    def feasible(c):
        rows = canonical(W, v, u, q, J, c)
        return rows is not None and all(compatible(d, rows) for d in columns)

    lo, hi = -1, _best(W, v, u, q, J, 0, W//u)
    if hi < 0 or feasible(hi):
        return hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if feasible(mid):
            lo = mid
        else:
            hi = mid
    return lo


def _complete(W, H, u, v, K, J, c):
    pair = _column_pair(W, H, u, v, K, J, c)
    if pair is None:
        return None
    q = H//v
    rows = [_row_maximum(W, u, v, p, J, pair) for p in (q, q+1)]
    if min(rows) < 0 or not _covers(H, v, u, K, *rows):
        return None
    return tuple(cost(H, u, v, d) for d in pair) + tuple(rows)


def _ordered(axes, n, k):
    """Use the smaller sample range first in each marking, breaking ties at x."""
    for i in (0, 2):
        W, H, u, v, rev = axes[i]
        transpose = W//u > H//v
        K, J = (n-k, k) if rev else (k, n-k)
        yield (*axes[i+transpose][:4], K, J), transpose


def verify_short(A, B, a, b, n, k, proof):
    """Verify a split and just one low capacity per marking, in polynomial time."""
    axes = _case(A, B, a, b, n, k)
    if axes is None or type(proof) is not tuple or len(proof) != len(axes)//2:
        return False
    if any(type(c) is not int or not 0 <= c <= 2*A*B for c in proof):
        return False
    if not axes:
        return True
    return all(_complete(*args, c) is not None
               for (args, _), c in zip(_ordered(axes, n, k), proof))


def finite_witness(A, B, a, b, n, k, *, short=False):
    """Search the low targets on the smaller axis in each marking.

    This can take exponentially many trials for binary input. Both returned
    formats have polynomial-time verifiers. The default is the eight-tuple
    accepted by verify. With short=True, verify_short checks the two-tuple.
    """
    axes = _case(A, B, a, b, n, k)
    if not axes:
        return axes
    proof = ()
    for args, transpose in _ordered(axes, n, k):
        lo, hi = _candidate_range(*args)
        for c in range(hi, lo-1, -1):
            values = _complete(*args, c)
            if values is not None:
                if short:
                    proof += (c,)
                elif transpose:
                    proof += values[2:]+values[:2]
                else:
                    proof += values
                break
        else:
            return None
    check = verify_short if short else verify
    if not check(A, B, a, b, n, k, proof):
        raise ArithmeticError("profile witness failed verification")
    return proof
