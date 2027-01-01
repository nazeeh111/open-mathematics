"""Integral sharp layouts as binary matrices. See sharp-profiles.tex.

The mechanical array in sharp_profiles uses no explicit matrix.
These functions materialize a proposed matrix for inspection and testing.
"""

from __future__ import annotations

from dataclasses import dataclass

from sharp_profiles import Array, Grid, analyze


@dataclass(frozen=True)
class Geometry:
    grids: tuple[Grid, ...]
    gaps: tuple[tuple[int, int, int, int], ...]


def _prefixes(matrix, d, e, X):
    if len(matrix) != e or any(len(row) != d for row in matrix):
        raise ValueError("wrong matrix dimensions")
    if any(type(v) is not int or v not in (0, 1) for row in matrix for v in row):
        raise ValueError("entries must be bits")
    P, Q = [], [[0] * d]
    for row in matrix:
        prefix = [0]
        for v in row:
            prefix.append(prefix[-1] + v)
        if prefix[-1] != X:
            raise ValueError("wrong row sum")
        P.append(prefix)
        Q.append([v + w for v, w in zip(row, Q[-1])])
    if any(u * d != X * e for u in Q[-1]):
        raise ValueError("wrong column sum")
    return P, Q


def realize(array: Array, matrix) -> Geometry:
    """Apply the local prefix test to a trusted output of analyze.

    Rows start at the bottom, columns at the left. An invalid matrix
    raises ValueError. Access to an arbitrary optimum can cost much
    more than access to the particular one selected by analyze.
    """
    a, b = array.a, array.b
    p, q, r, s = array.p, array.q, array.r, array.s
    d, e, X = array.d, array.e, array.X
    P, Q = _prefixes(matrix, d, e, X)
    D, C = q * b, s * b
    delta, eps = p * a - D, r * a - C
    grids, gaps = [], []
    for j, row in enumerate(matrix):
        for i, v in enumerate(row):
            x = i * D + delta * P[j][i]
            y = j * C + eps * (j - Q[j][i])
            if v:
                grids.append((x, y, a, b, p, s))
            else:
                grids.append((x, y, b, a, q, r))
            if i and j:
                dx = P[j - 1][i] - P[j][i]
                dy = Q[j][i - 1] - Q[j][i]
                if dx * dy < 0:
                    raise ValueError(("opposite prefix signs", i, j))
                if dx * dy > 0:
                    x0 = i * D + delta * min(P[j - 1][i], P[j][i])
                    y0 = j * C + eps * (j - max(Q[j][i - 1], Q[j][i]))
                    gaps.append((x0, y0, delta * abs(dx), eps * abs(dy)))
    return Geometry(tuple(grids), tuple(gaps))


def family(h: int):
    if type(h) is not int or h < 2:
        raise ValueError("expected integer h >= 2")
    a, b = 4 * h + 1, 6 * h + 1
    return 6 * h * h + 3 * h + 1, 12 * h * h + 3 * h - 1, a, b, 3 * h * h + h


def permutation(pi):
    """The input uses the numbers 1 through len(pi)."""
    n = len(pi)
    if any(type(x) is not int for x in pi) or sorted(pi) != list(range(1, n + 1)):
        raise ValueError("not a permutation")
    return tuple(tuple(int(x == i) for i in range(1, n + 1)) for x in pi)


def demonstration():
    from sharp_profiles import decide

    for h in (3, (1 << 4096)):
        W, H, a, b, n = family(h)
        result = analyze(W, H, a, b)
        plan = result.packing
        if not isinstance(plan, Array) or plan.count != n:
            raise ArithmeticError("family rejected")
        if decide(W, H, a, b, n) is not True or decide(W, H, a, b, n + 1) is not False:
            raise ArithmeticError("wrong decision")
        if h == 3:
            print(f"{W} by {H}, {a} by {b} tiles, exact value {n}")
            print("Split", tuple(map(int, result.split)))
            print("Gaps", realize(plan, permutation((3, 2, 1))).gaps)
            print("Last tile", plan.tile(n - 1))
        else:
            for i in (0, 1, n // 2, n - 1):
                x, y, w, z = plan.tile(i)
                if (w, z) not in ((a, b), (b, a)) or min(x, y) < 0 or x + w > W or y + z > H:
                    raise ArithmeticError("bad coordinates")
            print(f"Wall lengths of {W.bit_length()} and {H.bit_length()} bits")
            print(f"Tile count of {n.bit_length()} bits, four requested tiles checked")


if __name__ == "__main__":
    demonstration()
