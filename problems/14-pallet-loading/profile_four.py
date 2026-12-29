"""The all-split family with P=2g, R=3g and four height profiles."""
from profile_fifteen import Limits
from profile_splits import Grid, verify
from profile_staircase import plan, grid_at


def dimensions(g):
    if type(g) is not int or g < 1:
        raise ValueError("g must be a positive integer")
    a, b = 2*g+1, 3*g+1
    return 3*g*a, 3*b+a, a, b


def limits(g, l):
    """Maxima under the sampled test, packing, and guillotine packing."""
    dimensions(g)
    if type(l) is not int or l < 0:
        raise ValueError("l must be a nonnegative integer")
    if l > 9*g:
        return Limits(-1, -1, -1)
    q, j = divmod(l, 9)
    value = 10*g-8*q-(0, 2, 3, 3, 4, 6, 6, 7, 8)[j]
    return Limits(value, value-int(j == 4 or (j == 3 and not q)),
                  value-int(j in (3, 4)))


def _slicing(a, b, g, q, j):
    """One exact rectangle per complete block type and one residual block."""
    if q:
        yield Grid(0, 0, a, b, 3*q, 3)
        yield Grid(0, 3*b, b, a, 2*q, 1)
    x = 3*q*a
    if j:
        rows, extra = divmod(j, 3)
        if rows:
            yield Grid(x, 0, a, b, 3, rows)
        # Numbers of vertical levels in the two strips above those rows.
        other = [(0, 0), (1, 0), (2, 0), (0, 0), (1, 0),
                 (1, 1), (0, 0), (1, 0), (1, 1)][j]
        assert sum(other) == extra
        for col, i in enumerate(other):
            if i:
                yield Grid(x+b*col, rows*b, a, b, 1, i)
            y = (rows+i)*b
            yield Grid(x+b*col, y, b, a, 1, (3*b+a-y)//a)
        x += 3*a
    remaining = g-q-int(j > 0)
    if remaining:
        yield Grid(x, 0, b, a, 2*remaining, 5)


def layout(g, k, l, *, guillotine=False):
    """Return original integer-coordinate grids, or None on failure."""
    if type(k) is not int or k < 0:
        raise ValueError("k must be a nonnegative integer")
    bound = limits(g, l)
    if k > bound.feasible or (guillotine and k > bound.guillotine):
        return None
    W, H, a, b = dimensions(g)
    q, j = divmod(l, 9)
    if k > bound.guillotine:
        runs = plan(3, g, q)
        return tuple(Grid(*grid_at(b, runs, i)) for i in range(11))
    boxes = []
    for grid in _slicing(a, b, g, q, j):
        if grid.width == a:
            boxes.append(grid)
            continue
        take = min(k, grid.rows*grid.columns)
        rows, extra = divmod(take, grid.columns)
        if rows:
            boxes.append(grid._replace(rows=rows))
        if extra:
            boxes.append(grid._replace(y=grid.y+rows*a, columns=extra, rows=1))
        k -= take
    if k:
        raise ArithmeticError("horizontal count fell short")
    return tuple(boxes)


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
    args = parser.parse_args()
    g, k, l = args.g, args.k, args.l
    try:
        board = dimensions(g)
        plan = layout(g, k, l, guillotine=args.guillotine)
    except ValueError as exc:
        parser.error(str(exc))
    if plan is not None and not verify(*board, k, l, plan):
        raise ArithmeticError("invalid certificate")
    print(json.dumps(dict(board=board[:2], tile=board[2:], limits=limits(g,l)._asdict(),
                          split=[k,l], guillotine_required=args.guillotine,
                          fits=plan is not None, grids=plan)))
