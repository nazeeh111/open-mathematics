"""Prescribed orientation counts on triangular widths. Standard library, Python 3.10+.

For 0 < a < b <= min(W,H), k is the number of b by a tiles and l
the number of a by b tiles. solve() gives an exact compact packing or None
on a covered class. NotImplementedError means this test does not apply.
verify() accepts arbitrary well-formed grid runs using the original input.
Each next grid in a run moves up by b. Origins are lower left corners.
"""
from math import gcd
from typing import NamedTuple


class Run(NamedTuple):
    times: int
    x: int
    y: int
    width: int
    height: int
    columns: int
    rows: int
    dx: int = 0
    dcolumns: int = 0


def _integer(x):
    return type(x) is int


def _ceil(x, y):
    return -(-x // y)


def _floor_sum(n, m, d, e):
    """Sum floor((d*i+e)/m) for 0 <= i < n by Euclidean division."""
    ans = 0
    while True:
        x, d = divmod(d, m)
        y, e = divmod(e, m)
        ans += n*(n-1)//2*x + n*y
        n, e = divmod(n*d+e, m)
        if not n:
            return ans
        m, d = d, m


def _cost(P, R, x):
    return _ceil(P*x, R)


def _record(P, R, cap):
    """Reduced best lower approximation X/d to R/P with d <= cap."""
    g = gcd(P, R)
    if cap >= P//g:
        return P//g, R//g
    L = R//P
    A, B, C, D = L, 1, L+1, 1
    while B+D <= cap:
        low, high = R*B-P*A, P*C-R*D
        if low > high:
            h = min((low-1)//high, (cap-B)//D)
            A, B = A+h*C, B+h*D
        else:
            h = min((high-1)//low, (cap-D)//B)
            C, D = C+h*A, D+h*B
    return B, A


def _levels(P, R, n, l, M):
    """Minimum cost L_n(M) and a descending tuple of (value, multiplicity)."""
    if l == 0:
        return 0, ((0, n),)
    if n*(R*M//P) < l:
        raise ValueError("insufficient capacity")
    base = 0
    while True:
        d, X = _record(P, R, M)
        delta = (M//d)*X
        if n*delta >= l:
            count, rem = divmod(l, delta)
            entries = ((base+delta, count), (base+rem, int(rem > 0)),
                       (base, n-count-int(rem > 0)))
            parts = tuple((u, c) for u, c in entries if c)
            return sum(c*_cost(P, R, u) for u, c in parts), parts
        l -= n*delta
        M %= d
        base += delta


def _minimum(P, R, U, m, j, l):
    """Minimize M+(m-j)L_U(M)+jL_{U+1}(M) by locating all relevant drops."""
    low = _cost(P, R, _ceil(l, U))
    if not l:
        return 0, 0

    def total(M):
        return sum(weight*_levels(P, R, n, l, M)[0]
                   for n, weight in ((U, m-j), (U+1, j)) if weight)

    value = total(low)
    best = (low+value, low)
    high = min(P, best[0]-m*_cost(P, R, l))
    last = total(high)
    while value > last:
        a, b = low+1, high
        while a < b:
            mid = (a+b)//2
            if total(mid) < value:
                b = mid
            else:
                a = mid+1
        low = a
        value = total(low)
        best = min(best, (low+value, low))
    return best


def _parity_height(H, a, b, r):
    """Check equality with the profile r*i+2*j<=Q at both ends of each parity."""
    U = H//b
    for Q in (2*(H//a), 2*(H//a)+1):
        if Q//r == U and all((H-i*b)//a == (Q-i*r)//2 for i in (0, 1, U-1, U)):
            return Q
    return None


def _data(W, H, a, b):
    if not all(map(_integer, (W, H, a, b))) or not 0 < a < b <= min(W, H):
        raise ValueError("expected integer sides 0 < a < b <= min(W,H)")
    P, R, U, J, m = W//b, W//a, H//b, H//a, b//a
    # Every point of the intercept triangle already fits the width.
    if _floor_sum(P+1, a, -b, W) != _floor_sum(P+1, P, R, 0):
        raise NotImplementedError("width is not triangular")
    j = (H-U*b)//a
    e = J-m*U-j
    if (H-(U-e)*b)//a == J-m*(U-e):
        return P, R, U, J, m, j, "concave", 0
    if e == 1 and (H-b)//a == J-m-1:
        return P, R, U, J, m, j, "one", 0
    g = gcd(P, R)
    if P == 2*g:
        Q = _parity_height(H, a, b, R//g)
        if Q is not None:
            return P, R, U, J, m, j, "parity", Q
    raise NotImplementedError("height profile outside the covered cases")


def _add(out, x, y, w, h, c, rows, times=1, dx=0, dc=0, step=0):
    if not times or not rows or (not c and not dc):
        return
    if c == 0:
        x, y, c, times = x+dx, y+step, dc, times-1
    if times and c+(times-1)*dc == 0:
        times -= 1
    if times:
        out.append(Run(times, x, y, w, h, c, rows, dx, dc))


def _stacks(P, R, H, a, b, types):
    """Lane values increase from left to right. types = [(value,multiplicity),...]."""
    out = []
    z = prev = 0
    for i, count in types:
        if not count:
            continue
        _add(out, z*b, i*b, b, a, count, (H-i*b)//a)
        _add(out, z*b, prev*b, a, b, (P-z)*R//P, i-prev)
        z += count
        prev = i
    return out


def _parity(P, R, Q, l):
    """At most three adjacent heights for equivalent 2 by r tiles."""
    g = P//2
    r = R//g
    U = Q//r
    T = _ceil(2*l, r)
    f = r*T-2*l
    L = Q % 2
    V = U-(U-Q) % 2
    if T < P*L or T > P*V:
        x, t = divmod(T, P)
        return ((x, P-t), (x+1, t))
    x = L+2*((T-P*L)//(2*P))
    t, u = divmod(T-P*x, 2)
    if not f and t % 2:
        return ((x, P-t-1), (x+1, 2), (x+2, t-1))
    return ((x, P-t-u), (x+1, u), (x+2, t))


def _bridge(W, H, a, b, data, l):
    P, R, U, J, m, j, kind, Q = data
    M = _minimum(P, R, U, m, j, l)[1]
    A = _levels(P, R, U, l, M)[1]
    B = _levels(P, R, U+1, l, M)[1]
    base = (P-M)*b
    out = []
    _add(out, 0, 0, b, a, P-M, J)
    # For the next U bands let z be the difference of prefix sums B-A.
    t = z = i = h = 0
    endA, endB = A[0][1], B[0][1]
    while t < U:
        v, w = A[i][0], B[h][0]
        end = min(endA, endB)
        n, shift = end-t, w-v
        left = z+w
        right = v-left
        _add(out, base, t*b, a, b, left, 1, n, 0, shift, b)
        _add(out, W-a*right, t*b+j*a, a, b, right, 1, n, a*shift, -shift, b)
        _add(out, base+a*left, t*b, b, a, M-_cost(P, R, w), j,
             n, a*shift, 0, b)
        _add(out, base+a*left, t*b+j*a, b, a, M-_cost(P, R, v), m-j,
             n, a*shift, 0, b)
        z += n*shift
        t = end
        if endA == t and t < U:
            i += 1
            endA += A[i][1]
        if endB == t:
            h += 1
            endB += B[h][1]
    _add(out, base, U*b, b, a, M-_cost(P, R, B[h][0]), j)
    return out


def _sum(G, n):
    return G.rows*(G.columns*n+G.dcolumns*n*(n-1)//2)


def _grid(G, i, b):
    return Run(1, G.x+i*G.dx, G.y+i*b, G.width, G.height,
               G.columns+i*G.dcolumns, G.rows)


def _prefix(G, b, count):
    """All complete grids that fit the count, plus the start of the next."""
    if count == _sum(G, G.times):
        return [G]
    lo, hi = 0, G.times
    while lo+1 < hi:
        mid = (lo+hi)//2
        if _sum(G, mid) <= count:
            lo = mid
        else:
            hi = mid
    out = [G._replace(times=lo)] if lo else []
    A = _grid(G, lo, b)
    full, rem = divmod(count-_sum(G, lo), A.columns)
    if full:
        out.append(A._replace(rows=full))
    if rem:
        out.append(A._replace(y=A.y+full*A.height, columns=rem, rows=1))
    return out


def _counts(k, l):
    if not all(_integer(z) and z >= 0 for z in (k, l)):
        raise ValueError("expected nonnegative integer counts")


def maximum(W, H, a, b, l):
    """Exact largest horizontal count given l verticals, or -1 for an excess."""
    _counts(0, l)
    P, R, U, J, m, j, kind, Q = _data(W, H, a, b)
    if l > R*U:
        return -1
    if kind == "one":
        return P*J-_minimum(P, R, U, m, j, l)[0]
    if kind == "parity":
        types = _parity(P, R, Q, l)
    else:
        i, t = divmod(_cost(P, R, l), P)
        types = ((i, P-t), (i+1, t))
    return sum(c*((H-i*b)//a) for i, c in types)


def solve(W, H, a, b, k, l):
    """Exact compact placement, or None for impossibility on a covered board."""
    _counts(k, l)
    data = _data(W, H, a, b)
    P, R, U, J, m, j, kind, Q = data
    if l > R*U:
        return None
    if kind == "one":
        runs = _bridge(W, H, a, b, data, l)
    else:
        if kind == "parity":
            types = _parity(P, R, Q, l)
        else:
            i, t = divmod(_cost(P, R, l), P)
            types = ((i, P-t), (i+1, t))
        runs = _stacks(P, R, H, a, b, types)
    want = {a:l, b:k}
    out = []
    for G in runs:
        take = min(want[G.width], _sum(G, G.times))
        if take:
            out.extend(_prefix(G, b, take))
            want[G.width] -= take
    if want[b]:
        return None
    if want[a] or not verify(W, H, a, b, k, l, out):
        raise ArithmeticError("invalid compact witness")
    return tuple(out)


def _feasible(lo, hi, expressions):
    """Is there an integer t in [lo,hi] making c+d*t positive in every pair?"""
    for c, d in expressions:
        if d > 0:
            lo = max(lo, _ceil(1-c, d))
        elif d < 0:
            hi = min(hi, (c-1)//(-d))
        elif c <= 0:
            return False
    return lo <= hi


def _overlap(G, A, b):
    def relations(delta, step):
        # Compare grid i of G with grid delta+step*i of A.
        return ((A.x+delta*A.dx+(A.columns+delta*A.dcolumns)*A.width-G.x,
                 step*(A.dx+A.dcolumns*A.width)-G.dx),
                (G.x+G.columns*G.width-A.x-delta*A.dx,
                 G.dx+G.dcolumns*G.width-step*A.dx))
    if G.times == 1 and A.times > 1:
        return _overlap(A, G, b)
    GH, AH = G.height*G.rows, A.height*A.rows
    if A.times == 1:
        return _feasible(0, G.times-1, relations(0, 0)+(
            (A.y+AH-G.y, -b), (G.y+GH-A.y, b)))
    first = (G.y-A.y-AH)//b+1
    last = (G.y+GH-A.y-1)//b
    for delta in range(first, last+1):
        if _feasible(max(0, -delta), min(G.times-1, A.times-1-delta),
                     relations(delta, 1)):
            return True
    return False


def verify(W, H, a, b, k, l, runs):
    """Check all repeated boxes in original units. No profile hypothesis is needed."""
    if (not all(map(_integer, (W,H,a,b,k,l))) or not 0<a<b or min(W,H)<=0
            or min(k,l)<0 or not isinstance(runs, (list,tuple))):
        return False
    checked = []
    want = {a:l, b:k}
    for G in runs:
        if (not isinstance(G, (list,tuple)) or len(G) != 9
                or not all(map(_integer, G))):
            return False
        G = Run(*G)
        if (G.width,G.height) not in ((a,b),(b,a)) or min(G.times,G.rows)<=0:
            return False
        if G.times>1 and G.height*G.rows>b:
            return False
        for i in (0,G.times-1):
            z = _grid(G,i,b)
            if (min(z.x,z.y)<0 or z.columns<=0 or z.y+z.height*z.rows>H
                    or z.x+z.width*z.columns>W):
                return False
        if any(_overlap(G,A,b) for A in checked):
            return False
        checked.append(G)
        want[G.width] -= _sum(G,G.times)
    return not any(want.values())


def tile_at(W, H, a, b, k, l, runs, index):
    """Select one tile by zero-based rank, verifying the runs first."""
    if not verify(W,H,a,b,k,l,runs):
        raise ValueError("expected a valid packing")
    if not _integer(index) or not 0<=index<k+l:
        raise IndexError("rank outside the packing")
    for raw in runs:
        G = Run(*raw)
        total = _sum(G,G.times)
        if index>=total:
            index -= total
            continue
        lo, hi = 0,G.times
        while lo+1 < hi:
            mid = (lo+hi)//2
            if _sum(G,mid)<=index:
                lo = mid
            else:
                hi = mid
        z = _grid(G,lo,b)
        row,col = divmod(index-_sum(G,lo), z.columns)
        return z.x+col*z.width, z.y+row*z.height, z.width, z.height
    raise ArithmeticError("inconsistent tile count")
