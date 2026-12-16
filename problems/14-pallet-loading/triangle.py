"""Two-grid optimum when the shorter axis has triangular profile hull.

The line test and the extraction of a maximizing pair both use the same
two-variable integer program. No loop is bounded by a physical dimension.
"""
from cyclic import Grid, normalized
from thin import floor_sum


def _first(W, a, b, u, v, n):
    """Least i>=0 with some j>=0, ai+bj<=W and ui+vj>=n, or None."""
    # For 0<=i<=floor(W/a) the upper bound on j is nonnegative.
    # Thus the lower bound can even be negative. On overlap with the
    # real upper bound the integer interval has nonnegative cardinality.
    low, high = 0, W // a
    slope, intercept = a*v-b*u, W*v-b*n
    if slope > 0:
        high = min(high, intercept // slope)
    elif slope < 0:
        low = max(low, -(intercept // -slope))
    elif intercept < 0:
        return None
    if low > high:
        return None

    def count(end):
        length = end-low+1
        return (length + floor_sum(length, b, -a, W-low*a)
                + floor_sum(length, v, u, low*u-n))

    if not count(high):
        return None
    while low < high:
        middle = (low+high)//2
        if count(middle):
            high = middle
        else:
            low = middle+1
    return low


def columns(W, a, b, u, v):
    """Maximize ui+vj over ai+bj<=W for positive coefficients."""
    lo, hi = 0, max(u*(W//a), v*(W//b))*2+1
    while hi-lo > 1:
        mid = (hi+lo)//2
        if _first(W, a, b, u, v, mid) is None:
            hi = mid
        else:
            lo = mid
    i = _first(W, a, b, u, v, lo)
    return i, (W-a*i)//b


def column_grids(A, B, a, b, *, transpose=False, require_triangle=False):
    """Best packed pair of vertical (or transposed) columns of grids.

    With require_triangle this is an exact global solution or raises
    ValueError. Otherwise it always supplies a constructive lower bound.
    """
    W, H, a, b, _ = normalized(A, B, a, b, 1)
    if transpose:
        W, H = H, W
    if require_triangle and (H < max(a,b) or W < H):
        raise ValueError("profile theorem requires W>=H>=max(a,b)")
    u, v = H//b, H//a
    if require_triangle and _first(H, a, b, u, v, u*v+1) is not None:
        raise ValueError("a column profile exceeds the triangle")
    if u and v:
        i, j = columns(W, a, b, u, v)
    elif u:
        i, j = W//a, 0
    else:
        i, j = 0, W//b
    grids = []
    if i*u:
        grids.append(Grid(0,0,a,b,i,u))
    if j*v:
        grids.append(Grid(i*a,0,b,a,j,v))
    if transpose:
        grids = [Grid(g.y,g.x,g.h,g.w,g.rows,g.columns) for g in grids]
    return grids
