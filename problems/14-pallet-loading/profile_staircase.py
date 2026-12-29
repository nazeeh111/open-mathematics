"""Five runs of 3d+2 grids. Each run is compatible with interleaved_layers."""
from itertools import combinations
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


def instance(d, g, q, e=1):
    if (not all(type(x) is int for x in (d, g, q, e))
            or not 1 <= e <= d-2 or not 0 <= q < g):
        raise ValueError("expected 1 <= e <= d-2 and 0 <= q < g")
    a, b = (d-1)*g+1, d*g+1
    k = (d+2)*(d-1)*g-(d*d-1)*q-d*e
    return d*g*a, d*b+a, a, b, k, d*d*q+d*e


def plan(d, g, q, e=1):
    """Return the five runs in integer coordinates, or None if infeasible."""
    _, _, a, b, _, _ = instance(d, g, q, e)
    if e > q:
        return None
    X = d*a*(q-e)
    return (Run(1, 0, 0, b, a, e+(d-1)*(q-e), 1),
            Run(d, X+e*a, b, b, a, e, 1, e*a),
            Run(d, 0, a, a, b, d*(q-e)+e, 1, 0, e),
            Run(d, X+e*b, 0, a, b, d*e, 1, e*a, -e),
            Run(1, d*q*a+e*b, 0, b, a, (d-1)*(g-q)-e, d+2))


def frontier(d, g, l):
    """For every l return (board, maximum horizontal count, plan).
    A negative maximum means l verticals alone do not fit.
    """
    if (not all(type(x) is int for x in (d, g, l))
            or d < 3 or g < 1 or l < 0):
        raise ValueError("expected d >= 3, g >= 1 and l >= 0")
    a, b = (d-1)*g+1, d*g+1
    board = d*g*a, d*b+a, a, b
    if l > g*d*d:
        return board, -1, None
    q, j = divmod(l, d*d)
    e, r = divmod(j, d)
    p = d-1
    left, right = p-e, max(e-q, 0)+int(r > 0)
    k = (d+2)*p*g-(d*d-1)*q-j-min(left, right)
    records = []

    def add(x, y, w, h, c, rows):
        if c and rows:
            records.append(Run(1, x, y, w, h, c, rows))

    # If e=p the full-row construction is always optimal, including ties.
    use_stair = right <= left and e < p
    initial = min(q, e) if use_stair else 0
    x = d*q*a
    if initial:
        records.extend(plan(d, g, q, initial)[:-1])
        x += initial*b
    elif q:
        add(0, 0, a, b, d*q, d)
        add(0, d*b, b, a, p*q, 1)
    if use_stair:
        remaining = p*(g-q)-initial
        for count, levels in ((e-initial, d), (int(r > 0), r)):
            if count:
                add(x, 0, a, b, count, levels)
                add(x, levels*b, b, a, count, d+1-levels)
                x += count*b
                remaining -= count
    else:
        add(x, 0, a, b, d, e)
        add(x, e*b, a, b, r, 1)
        add(x, (e+1)*b, b, a, r, d-e)
        add(x+r*b, e*b, b, a, p-r, d+1-e)
        x += d*a
        remaining = p*(g-q-1)
    add(x, 0, b, a, remaining, d+2)
    return board, k, tuple(records)


def grid_at(b, runs, index):
    """Read one zero-based grid index from the concatenation of the runs."""
    if type(index) is not int or index < 0:
        raise IndexError(index)
    for raw in runs:
        r = Run(*raw)
        if index < r.times:
            return (r.x+index*r.dx, r.y+index*b, r.width, r.height,
                    r.columns+index*r.dcolumns, r.rows)
        index -= r.times
    raise IndexError(index)


def _possible(lo, hi, forms):
    """Does some integer in [lo,hi] make every affine form strictly positive?"""
    for c, slope in forms:
        if slope > 0:
            lo = max(lo, (-c)//slope+1)
        elif slope < 0:
            hi = min(hi, (c-1)//(-slope))
        elif c <= 0:
            return False
    return lo <= hi


def _collide(b, r, s):
    """Intersect the affine bounds for strict overlap. For two repeated
    records the starting heights restrict the index difference to two values.
    """
    if r.times == 1 and s.times > 1:
        r, s = s, r
    a, c = r.x+r.width*r.columns, r.dx+r.width*r.dcolumns
    A, C = s.x+s.width*s.columns, s.dx+s.width*s.dcolumns
    u, v = r.rows*r.height, s.rows*s.height
    if s.times == 1:
        return _possible(0, r.times-1, (
            (a-s.x, c), (A-r.x, -r.dx),
            (r.y+u-s.y, b), (s.y+v-r.y, -b)))
    # If i and j refer to r and s, put j=i+t.
    low = (r.y-s.y-v)//b+1
    high = (r.y+u-s.y-1)//b
    for t in range(low, high+1):
        if _possible(max(0, -t), min(r.times-1, s.times-1-t),
                     ((a-s.x-t*s.dx, c-s.dx), (A+t*C-r.x, C-r.dx))):
            return True
    return False


def verify_runs(W, H, a, b, k, l, runs):
    """Check any certificate of up to nine runs without expanding it."""
    if (not all(type(x) is int for x in (W, H, a, b, k, l))
            or not 0 < a < b <= min(W, H) or min(k, l) < 0
            or not isinstance(runs, (tuple, list)) or len(runs) > 9):
        return False
    records = []
    for raw in runs:
        if (not isinstance(raw, (tuple, list)) or len(raw) != 9
                or any(type(x) is not int for x in raw)):
            return False
        r = Run(*raw)
        if min(r.times, r.rows) < 1 or (r.width, r.height) not in ((a, b), (b, a)):
            return False
        if r.times > 1 and r.height*r.rows > b:
            return False
        for i in (0, r.times-1):
            x, y, w, h, c, t = grid_at(b, (r,), i)
            if min(x, y) < 0 or c <= 0 or x+w*c > W or y+h*t > H:
                return False
        n = r.times
        count = r.rows*(n*r.columns+r.dcolumns*n*(n-1)//2)
        if r.width == b:
            k -= count
        else:
            l -= count
        records.append(r)
    return k == l == 0 and all(not _collide(b, x, y) for x, y in combinations(records, 2))


if __name__ == "__main__":
    import argparse
    import json
    from profile_splits import prepare_decimal_cli
    prepare_decimal_cli(factors=4)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int)
    parser.add_argument("g", type=int)
    parser.add_argument("q", nargs="?", type=int)
    parser.add_argument("--e", type=int)
    parser.add_argument("--vertical", type=int, metavar="l",
                        help="maximize the horizontal count at vertical count l")
    parser.add_argument("--grid", type=int)
    args = parser.parse_args()
    try:
        if args.vertical is not None:
            if args.q is not None or args.e is not None:
                parser.error("--vertical cannot be combined with q or --e")
            dims, k, runs = frontier(args.d, args.g, args.vertical)
            board = (*dims, k, args.vertical)
            summary = dict(maximum=k, vertical=args.vertical)
        else:
            if args.q is None:
                parser.error("specify q for the theorem or --vertical l for the maximum")
            task = args.d, args.g, args.q, 1 if args.e is None else args.e
            board = instance(*task)
            runs = plan(*task)
            summary = dict(minimum_grids=(3*args.d+2 if runs else None), split=board[4:])
        if runs is not None and not verify_runs(*board, runs):
            raise ArithmeticError("invalid run certificate")
        if runs is None and args.grid is not None:
            parser.error("infeasible split has no grid")
        item = None if args.grid is None else grid_at(board[3], runs, args.grid)
    except (ValueError, IndexError) as exc:
        parser.error(str(exc))
    print(json.dumps(dict(board=board[:2], tile=board[2:4], fits=runs is not None,
                          runs=runs, selected=item, **summary)))
