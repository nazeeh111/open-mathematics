"""Transport whole grids under a change of tile lengths.

The 13 grids below regroup Noel Friedrich's 1,038 A10 sheets.
Source: noel-friedrich/paper-packing, revision
409da61bcb9ca1e5a601e90e242a7bf637c44995,
lower-bound/forp_1038s-1189x841-37x26.txt, after a transpose.
"""

from cyclic import Grid, normalized, verify_grids
from three import floor_hull


FRIEDRICH = (
    Grid(0, 0, 37, 26, 30, 4),
    Grid(1110, 0, 26, 37, 3, 3),
    Grid(0, 104, 37, 26, 27, 7),
    Grid(999, 104, 26, 37, 3, 5),
    Grid(1077, 111, 37, 26, 3, 28),
    Grid(0, 286, 26, 37, 38, 5),
    Grid(988, 289, 37, 26, 1, 7),
    Grid(1025, 289, 26, 37, 2, 5),
    Grid(0, 471, 26, 37, 39, 5),
    Grid(1014, 474, 37, 26, 1, 7),
    Grid(1051, 474, 26, 37, 1, 5),
    Grid(0, 656, 26, 37, 40, 5),
    Grid(1040, 659, 37, 26, 1, 7),
)


def paper_class(W, H, u, v):
    """The longer wall and longer tile side come first."""
    return (4*u + 40*v <= W and 23*u + 13*v <= W < 16*u + 23*v
            and 15*u + 11*v <= H < 8*u + 21*v)


def rearrange(grids, a, b, u, v):
    """Map source sides a,b to u,v keeping every grid's two counts."""
    if a == b or any(type(x) is not int or x < 1 for x in (a, b, u, v)):
        raise ValueError("positive lengths and distinct source sides required")

    def point(t):
        return max(i*u + j*v for j, i in floor_hull(-b, t, a, t//b))

    out = []
    for g in grids:
        if (g.w, g.h) not in ((a, b), (b, a)):
            raise ValueError("inconsistent source tile")
        w, h = (u, v) if g.w == a else (v, u)
        out.append(Grid(point(g.x), point(g.y), w, h, g.columns, g.rows))
    return tuple(out)


def paper_grids(A, B, a, b, n):
    """Return a checked witness, or None without any negative conclusion."""
    W, H, u, v, _ = normalized(A, B, a, b, n)
    u, v = max(u, v), min(u, v)
    if n > 1038 or max(W, H) < 30*u or min(W, H) < 11*v + 15*u:
        return None
    out = rearrange(FRIEDRICH, 37, 26, u, v)
    if W < H:
        out = tuple(Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in out)
    return out if verify_grids(A, B, a, b, n, out) else None
