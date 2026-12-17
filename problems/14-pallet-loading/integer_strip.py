"""Two-variable integer maximization for the strip bounds.

Given planes (a,b,c,d) with positive denominator d, require
    a*x + b*y + c >= d*target
for every plane.  The region also has xlo <= x <= xhi, 0 <= y <= ymax
and x + step*y <= xhi.  Feasibility uses the lower envelopes of the
bounds on y and -y.  It only counts lattice points in a thin interval
when neither of its endpoints has an integer vertical section.
"""
from fractions import Fraction


def _ceil(a, b):
    return -(-a//b)


def _floor_sum(n, a, b, m):
    """Sum floor((a*i+b)/m) for i from zero to n-1, including signed a,b."""
    total = 0
    while True:
        f, a = divmod(a, m)
        g, b = divmod(b, m)
        total += f*(n*(n-1)//2) + g*n
        n, b = divmod(n*a+b, m)
        if not n:
            return total
        a, m = m, a


def _lower(lines, lo, hi):
    """Nonempty pieces of the minimum of ((a*x+b)/c), c>0."""
    pieces = []
    for a, b, c in lines:  # slopes in descending order
        start = lo
        while pieces:
            at, i, j, k = pieces[-1]
            den = i*c-a*k
            if den == 0:
                if j*c <= b*k:
                    start = hi+1
                    break
                pieces.pop()
                continue
            start = _ceil(b*k-j*c, den)
            if start > at:
                break
            pieces.pop()
        if not pieces:
            start = lo
        if start <= hi:
            pieces.append((start, a, b, c))
    return pieces


def _point(lo, hi, top, bottom):
    """Return one integer point between a top line and a negated bottom."""
    _, a, b, c = top
    _, i, j, k = bottom
    s, t = a*k+i*c, b*k+j*c
    if s > 0:
        lo = max(lo, _ceil(-t, s))
    elif s < 0:
        hi = min(hi, t//-s)
    elif t < 0:
        return None
    if lo > hi:
        return None
    for x in (lo,hi):
        y = (a*x+b)//c
        if y+(i*x+j)//k >= 0:
            return x, y

    # Both rounded bounds give an empty section at the endpoints.
    # Over the *real* feasible interval each summand is nonnegative.
    def count(n):
        return n+_floor_sum(n,a,a*lo+b,c)+_floor_sum(n,i,i*lo+j,k)

    n = hi+1-lo
    if not count(n):
        return None
    l = 0
    while n-l > 1:
        mid = (n+l)//2
        if count(mid):
            n = mid
        else:
            l = mid
    x = lo+n-1
    return x, (a*x+b)//c


def _locate(value, xlo, xhi, flat, sides):
    lo, hi = xlo, xhi
    for a, c, d in flat:
        b = c-value*d
        if a > 0:
            lo = max(lo, _ceil(-b,a))
        elif a < 0:
            hi = min(hi, b//-a)
        elif b < 0:
            return None
    if lo > hi:
        return None
    t, u = (_lower(((a,c-value*d,b) for a,c,b,d in side),lo,hi)
            for side in sides)
    x, i, j = lo, 0, 0
    while x <= hi:
        r = t[i+1][0] if i+1<len(t) else hi+1
        s = u[j+1][0] if j+1<len(u) else hi+1
        point = _point(x,min(r,s)-1,t[i],u[j])
        if point is not None:
            return point
        x = min(r,s)
        i += (x == r)
        j += (x == s)
    return None


def maximize(planes, xlo, xhi, ymax, step, ceiling):
    """Maximize the floor of a concave polyhedral function, value >=0."""
    sides = [[(0, ymax, 1, 0), (-1, xhi, step, 0)], [(0,0,1,0)]]
    flat = []
    for a, b, c, d in planes:
        if not b:
            flat.append((a,c,d))
        else:
            sides[b>0].append((a,c,abs(b),d))
    for side in sides:
        side.sort(key=lambda z: Fraction(z[0],z[2]), reverse=True)

    def locate(value):
        return _locate(value,xlo,xhi,flat,sides)

    lo = 0
    point = locate(lo)
    if point is None:
        raise ValueError("empty domain or negative optimum")
    # The known ceiling is often the exact optimum.
    hi = ceiling
    next_try = locate(hi)
    if next_try is not None:
        return hi, *next_try
    while hi-lo > 1:
        mid = (lo+hi)//2
        hit = locate(mid)
        if hit is not None:
            point = hit
            lo = mid
        else:
            hi = mid
    return lo, *point
