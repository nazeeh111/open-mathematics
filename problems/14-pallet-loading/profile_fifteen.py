"""Every split of 3 by 5 tiles on 15g by 13. Theorem in profile-splits.tex."""
from typing import NamedTuple

from profile_splits import Grid, prescribed, verify


class Limits(NamedTuple):
    sampled: int
    feasible: int
    guillotine: int


def limits(g, l):
    """Largest horizontal count with l vertical tiles in each of three tests."""
    if type(g) is not int or g < 1 or type(l) is not int or l < 0:
        raise ValueError("expected positive g and nonnegative vertical count")
    if l > 10*g:
        return Limits(-1, -1, -1)
    q, j = divmod(l, 10)
    bound = 12*g - 9*q - (0, 2, 3, 3, 5, 5, 6, 8, 8, 9)[j]
    return Limits(bound, bound-int(j == 3 or (j == 5 and q == 0)),
                  bound-int(j in (3, 5)))


def _exception(g, q):
    left, right = q-1, g-q-1
    d = 15*left
    return (
        Grid(0, 0, 5, 3, 2+3*left, 1),
        Grid(d+10, 0, 3, 5, 5, 1),
        Grid(d+25, 1, 5, 3, 1+3*right, 4),
        Grid(0, 3, 3, 5, 2+5*left, 1),
        Grid(d+6, 5, 5, 3, 2, 1),
        Grid(d+16, 5, 3, 5, 3, 1),
        Grid(0, 8, 3, 5, 5+5*left, 1),
        Grid(d+15, 10, 5, 3, 2, 1),
    )


def _slicing(g, q, j):
    """Keep the single row of horizontals in the perfect group until last."""
    if q:
        yield Grid(0, 3, 3, 5, 5*q, 2)
    if q < g:
        core = prescribed(15, 13, 3, 5, limits(1, j).guillotine, j)
        for box in core:
            yield box._replace(x=box.x+15*q)
    if q+1 < g:
        yield Grid(15*(q+1), 0, 5, 3, 3*(g-q-1), 4)
    if q:
        yield Grid(0, 0, 5, 3, 3*q, 1)


def layout(g, k, l, *, guillotine=False):
    """Return up to eight integer-coordinate grids, or None on failure."""
    if type(k) is not int or k < 0:
        raise ValueError("expected nonnegative horizontal count")
    bound = limits(g, l)
    if k > bound.feasible or (guillotine and k > bound.guillotine):
        return None
    q, j = divmod(l, 10)
    if k > bound.guillotine:
        return _exception(g, q)
    result = []
    for grid in _slicing(g, q, j):
        if grid.width == 3:
            result.append(grid)
            continue
        take = min(k, grid.columns*grid.rows)
        rows, last = divmod(take, grid.columns)
        if rows:
            result.append(grid._replace(rows=rows))
        if last:
            result.append(grid._replace(y=grid.y+3*rows, columns=last, rows=1))
        k -= take
    if k:
        raise ArithmeticError("horizontal count fell short")
    return tuple(result)


def enlarge(g, d, k, l, *, guillotine=False):
    """Transfer the classification to 15gd+3g by 13d+2 with sides 3d and 5d+1."""
    if type(d) is not int or type(g) is not int or d <= 3*g:
        raise ValueError("expected an integer d > 3g")
    plan = layout(g, k, l, guillotine=guillotine)
    if plan is None:
        return None

    def scale(x):
        return d*x+x//5
    return tuple(Grid(scale(x), scale(y), scale(w), scale(h), nx, ny)
                 for x, y, w, h, nx, ny in plan)


if __name__ == "__main__":
    import argparse
    import json
    from profile_splits import prepare_decimal_cli
    prepare_decimal_cli()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("g", type=int)
    parser.add_argument("k", type=int)
    parser.add_argument("l", type=int)
    parser.add_argument("--guillotine", action="store_true")
    parser.add_argument("--enlarge", type=int, metavar="d")
    args = parser.parse_args()
    g, k, l = args.g, args.k, args.l
    try:
        if args.enlarge is None:
            board = 15*g, 13, 3, 5
            plan = layout(g, k, l, guillotine=args.guillotine)
        else:
            d = args.enlarge
            board = 15*g*d+3*g, 13*d+2, 3*d, 5*d+1
            plan = enlarge(g, d, k, l, guillotine=args.guillotine)
    except ValueError as exc:
        parser.error(str(exc))
    if plan is not None and not verify(*board, k, l, plan):
        raise ArithmeticError("invalid certificate")
    print(json.dumps(dict(board=board[:2], tile=board[2:], limits=limits(g,l)._asdict(),
                          split=[k,l], guillotine_required=args.guillotine,
                          fits=plan is not None, grids=plan)))
