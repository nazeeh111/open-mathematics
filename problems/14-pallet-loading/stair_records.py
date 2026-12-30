"""Arithmetic records for the sharp family. Python 3.10+, standard library.

Run without arguments to replay the examples. Four integers d g q e give
one sharp instance. The checker examines no individual occurrence beyond
the two ends of a record.
"""
from __future__ import annotations

import argparse
from itertools import combinations
from typing import NamedTuple


class Instance(NamedTuple):
    W: int
    H: int
    a: int
    b: int
    k: int
    ell: int


class Record(NamedTuple):
    vertical: bool
    count: int
    rows: int
    x: int
    dx: int
    y: int
    cols: int
    dc: int


class Grid(NamedTuple):
    x: int
    y: int
    w: int
    h: int
    cols: int
    rows: int


def board(d: int, g: int):
    if type(d) is not int or type(g) is not int or d < 3 or g < 1:
        raise ValueError('expected integers d >= 3, g >= 1')
    a, b = (d-1)*g+1, d*g+1
    return d*g*a, d*b+a, a, b


def sharp(d: int, g: int, q: int, e: int) -> Instance:
    W, H, a, b = board(d, g)
    if type(q) is not int or type(e) is not int or not 1 <= e <= min(q, d-2) or q >= g:
        raise ValueError('expected 1 <= e <= min(q,d-2) and q < g')
    c = (d-1)*(g-q)-e
    return Instance(W, H, a, b, (d+2)*c+(d-1)*q+2*e, d*(d*q+e))


def optimal_count(d: int, g: int) -> int:
    board(d, g)
    return g*(d*d+d-1)


def cut_limit(d: int, g: int, ell: int) -> int:
    """Largest guillotine horizontal count, or -1 if ell verticals cannot fit."""
    board(d, g)
    if type(ell) is not int or ell < 0:
        raise ValueError('expected a nonnegative vertical count')
    if ell > d*d*g:
        return -1
    q, rest = divmod(ell, d*d)
    e, rho = divmod(rest, d)
    base = (d+2)*(d-1)*g+q-ell
    return base-min(d-1-e, e+int(rho > 0))


def shortest(d: int, g: int, q: int, e: int) -> tuple[Record, ...]:
    """Construct a packing attaining both the record and the grid minima."""
    _, _, a, b, _, _ = sharp(d, g, q, e)
    c = (d-1)*(g-q)-e
    n, rem = divmod(q-e, d+1)
    if rem == 0:
        s, t = e+d*n, e+(d-1)*n
        return (
            Record(False, d+1, 1, 0, s*a, 0, t, 0),
            Record(True, d, 1, 0, 0, a, s, s),
            Record(True, d, 1, t*b, s*a, 0, d*s, -s),
            Record(False, 1, d+2, d*s*a+t*b, 0, 0, c, 0),
        )
    X = d*(q-e)*a
    return (
        Record(False, d, 1, X+e*a, e*a, b, e, 0),
        Record(True, d, 1, 0, 0, a, d*(q-e)+e, e),
        Record(True, d, 1, X+e*b, e*a, 0, d*e, -e),
        Record(False, 1, d+2, d*q*a+e*b, 0, 0, c, 0),
        Record(False, 1, 1, 0, 0, 0, e+(d-1)*(q-e), 0),
    )


def two_grids(d: int, g: int, removed: int = 0) -> tuple[Instance, tuple[Record, ...]]:
    """An unrestricted optimum, optionally shortened by removing top-row tiles.

    For the same total as sharp(d,g,q,e), pass removed=g-q. The counts change.
    """
    W, H, a, b = board(d, g)
    if type(removed) is not int or not 0 <= removed < (d-1)*g:
        raise ValueError('the top row must retain at least one tile')
    cols = (d-1)*g-removed
    return (Instance(W, H, a, b, cols, d*d*g),
            (Record(True, 1, d, 0, 0, 0, d*g, 0),
             Record(False, 1, 1, 0, 0, d*b, cols, 0)))


def grid(I: Instance, R: Record, i: int) -> Grid:
    """Return grid i in record R. Indices start at zero."""
    if type(i) is not int or not 0 <= i < R.count:
        raise IndexError(i)
    w, h = (I.a, I.b) if R.vertical else (I.b, I.a)
    return Grid(R.x+i*R.dx, R.y+i*I.b, w, h, R.cols+i*R.dc, R.rows)


def _possible(lo, hi, forms):
    """Intersect an integer interval with c + s*i > 0 for each pair (c,s)."""
    for c, s in forms:
        if s > 0:
            lo = max(lo, (-c)//s+1)
        elif s < 0:
            hi = min(hi, (c-1)//(-s))
        elif c <= 0:
            return False
    return lo <= hi


def _collision(I: Instance, R: Record, S: Record) -> bool:
    if R.count == 1 and S.count > 1:
        R, S = S, R
    X, Y = grid(I, R, 0), grid(I, S, 0)
    a, u = R.x+R.cols*X.w, R.dx+R.dc*X.w
    b, v = S.x+S.cols*Y.w, S.dx+S.dc*Y.w
    top, end = R.y+R.rows*X.h, S.y+S.rows*Y.h
    if S.count == 1:
        return _possible(0, R.count-1, (
            (a-S.x, u), (b-R.x, -R.dx), (top-S.y, I.b), (end-R.y, -I.b)
        ))
    # If j is the index in S and i is the index in R, write j=i+delta.
    lower = (R.y-S.y)//I.b
    for delta in (lower, lower+1):
        if S.y+delta*I.b >= top or end+delta*I.b <= R.y:
            continue
        if _possible(max(0, -delta), min(R.count-1, S.count-1-delta), (
                (a-S.x-delta*S.dx, u-S.dx), (b+delta*v-R.x, v-R.dx))):
            return True
    return False


def check(I: Instance, records: tuple[Record, ...]) -> bool:
    """Test records on any board with 0 < a < b, in the original units."""
    if type(I) is not Instance or len(I) != 6 or not all(type(x) is int for x in I):
        return False
    if not 0 < I.a < I.b or min(I.W, I.H) < 1 or min(I.k, I.ell) < 0:
        return False
    if type(records) not in (tuple, list):
        return False
    records = tuple(records)  # Use the same entries for totals and pair checks.
    total = [0, 0]
    for R in records:
        if type(R) is not Record or len(R) != 8 or type(R.vertical) is not bool:
            return False
        if any(type(x) is not int for x in R[1:]) or min(R.count, R.rows) < 1:
            return False
        for i in (0, R.count-1):
            X = grid(I, R, i)
            if min(X.x, X.y) < 0 or X.cols < 1:
                return False
            if X.x+X.w*X.cols > I.W or X.y+X.h*X.rows > I.H:
                return False
            if R.count > 1 and X.h*X.rows > I.b:
                return False
        total[int(R.vertical)] += R.rows*(R.count*R.cols+R.dc*R.count*(R.count-1)//2)
    if total != [I.k, I.ell]:
        return False
    return not any(_collision(I, R, S) for R, S in combinations(records, 2))


def real_limit(d: int, g: int, ell: int) -> int:
    """Largest unrestricted horizontal count, or -1 if ell verticals cannot fit."""
    board(d, g)
    if type(ell) is not int or ell < 0:
        raise ValueError('expected a nonnegative vertical count')
    if ell > d*d*g:
        return -1
    q, rest = divmod(ell, d*d)
    e, rho = divmod(rest, d)
    return (d+2)*(d-1)*g+q-ell-min(d-1-e, max(0, e-q)+int(rho > 0))


def _endpoint(d: int, g: int, ell: int, guillotine: bool) -> tuple[Record, ...]:
    """Emit all records at the appropriate horizontal maximum."""
    _, _, a, b = board(d, g)
    q, rest = divmod(ell, d*d)
    e, r = divmod(rest, d)
    p = d-1
    result = []

    def place(vertical, cols, rows, x, y):
        if cols > 0 and rows > 0:
            result.append(Record(vertical, 1, rows, x, 0, y, cols, 0))

    full = p-e <= (e if guillotine else max(0, e-q))+int(r > 0)
    s = 0 if guillotine or full else min(q, e)
    if s:
        # Keep the moving grids. Replace the fixed stack by the desired suffix.
        result.extend(R for R in shortest(d, g, q, s) if R.rows != d+2)
    else:
        place(True, d*q, d, 0, 0)
        place(False, p*q, 1, 0, d*b)
    x = d*q*a+s*b
    if full:
        place(True, d, e, x, 0)
        place(True, r, 1, x, e*b)
        place(False, r, d-e, x, (e+1)*b)
        place(False, p-r, d+1-e, x+r*b, e*b)
        place(False, p*(g-q-1), d+2, x+d*a, 0)
    else:
        for count, levels in ((e-s, d), (int(r > 0), r)):
            place(True, count, levels, x, 0)
            place(False, count, d+1-levels, x, b*levels)
            x += count*b
        place(False, p*(g-q)-e-int(r > 0), d+2, x, 0)
    return tuple(result)


def _drop(I: Instance, records: tuple[Record, ...], remove: int) -> tuple[Record, ...]:
    """Shorten horizontal grids. Give priority to a singleton of one row."""
    order = sorted(records, key=lambda R: (R.vertical, R.count != 1 or R.rows != 1))
    out = []
    for R in order:
        if R.vertical or remove == 0:
            out.append(R)
            continue
        # Every repeated horizontal record in the construction has fixed columns.
        assert R.dc == 0
        keep = R.count*R.rows*R.cols-remove
        if keep <= 0:
            remove = -keep
            continue
        if R.count == 1:
            rows, cols = divmod(keep, R.cols)
            if rows:
                out.append(R._replace(rows=rows))
            if cols:
                out.append(R._replace(y=R.y+rows*I.a, rows=1, cols=cols))
        else:
            assert R.rows == 1
            times, cols = divmod(keep, R.cols)
            if times:
                out.append(R._replace(count=times, dx=R.dx if times > 1 else 0))
            if cols:
                out.append(R._replace(count=1, x=R.x+times*R.dx, y=R.y+times*I.b,
                                      cols=cols, dx=0))
        remove = 0
    assert remove == 0
    return tuple(out)


def plan(d: int, g: int, k: int, ell: int, guillotine: bool = False) -> tuple[Record, ...] | None:
    """All splits. Return None for infeasibility and the empty tuple at (0,0).

    A feasible result has at most eight records, or at most seven singleton
    grid records with guillotine=True. Use shortest() for record minimality
    on the sharp family.
    """
    if type(k) is not int or k < 0 or type(guillotine) is not bool:
        raise ValueError('expected a nonnegative horizontal count and a Boolean flag')
    maximum = (cut_limit if guillotine else real_limit)(d, g, ell)
    if k > maximum:
        return None
    I = Instance(*board(d, g), k, ell)
    records = _endpoint(d, g, ell, guillotine)
    if k < maximum:
        records = _drop(I, records, maximum-k)
    if len(records) > (7 if guillotine else 8) or not check(I, records):
        raise ArithmeticError('construction failed verification')
    return records


def encode(records: tuple[Record, ...]) -> str:
    """Serialize field bits for a list of known length."""
    def word(x):
        body = format(abs(x), 'b')
        return str(int(x < 0))+'1'*len(body)+'0'+body
    return ''.join(str(int(R.vertical))+''.join(map(word, R[1:])) for R in records)


def decode(count: int, bits: str) -> tuple[Record, ...]:
    """Read exactly count records. Geometry and counts still require check()."""
    if type(count) is not int or count < 0 or type(bits) is not str or set(bits)-set('01'):
        raise ValueError('invalid count or alphabet')
    pos = 0

    def take(n):
        nonlocal pos
        pos += n
        if pos > len(bits):
            raise ValueError('truncated code')
        return bits[pos-n:pos]

    def word():
        sign = take(1)
        width = 0
        while take(1) == '1':
            width += 1
        body = take(width)
        if width == 0 or (width > 1 and body[0] == '0') or (sign == '1' and body == '0'):
            raise ValueError('noncanonical integer')
        return int(body, 2)*(-1 if sign == '1' else 1)

    out = tuple(Record(take(1) == '1', *(word() for _ in range(7))) for _ in range(count))
    if pos != len(bits):
        raise ValueError('trailing bits')
    return out


EXAMPLES = ((3, 2, 1, 1), (3, 3, 2, 1), (3, 6, 5, 1), (5, 3, 2, 2), (5, 4, 3, 2))


def main():
    parser = argparse.ArgumentParser(description='Replay the examples or build a shortest record list.')
    parser.add_argument('parameters', nargs='*', type=int, help='d g q e')
    args = parser.parse_args()
    if args.parameters and len(args.parameters) != 4:
        parser.error('supply d g q e or no parameters')
    for data in ([args.parameters] if args.parameters else EXAMPLES):
        I = sharp(*data)
        records = shortest(*data)
        bits = encode(records)
        if not check(I, decode(len(records), bits)):
            raise ArithmeticError('replay failed')
        print(*data, '->', *I, 'grids', sum(R.count for R in records),
              'records', len(records), 'bits', len(bits),
              'full-cut maximum', cut_limit(*data[:2], I.ell))
        d, g, q, _ = data
        for removed in (g-q, 0):
            other, layout = two_grids(d, g, removed)
            if not check(other, layout):
                raise ArithmeticError('two-grid replay failed')
            print('  two grids at total', other.k+other.ell,
                  'split', other.k, other.ell)
        if args.parameters:
            for R in records:
                print(R)


if __name__ == '__main__':
    main()
