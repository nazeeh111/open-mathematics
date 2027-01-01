"""Compare the profile theorem with unrounded, rational placement optima.

The implementation uses an integer simplex tableau and then certifies
both sides of the optimum directly on the individual placement cells.
No floating-point solver or external dependency is needed.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd

import sharp_profiles as sp


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def all_rows(D, w, h):
    return [(i, j) for i in range(D // w + 1) for j in range((D - w * i) // h + 1)]


def profile(W, H, a, b):
    """Use explicit fitting pairs, all possible edge slopes and Cramer's rule."""
    g = gcd(a, b)
    a, b = a // g, b // g
    xs, ys = all_rows(W // g, a, b), all_rows(H // g, b, a)
    W = max(a * x + b * y for x, y in xs)
    H = max(b * x + a * y for x, y in ys)
    if min(W, H) == 0:
        return Fraction(0)

    def edges(points):
        axes = [(1, 0, max(x for x, y in points)), (0, 1, max(y for x, y in points))]
        out = set(axes)
        for (x, y), (i, j) in combinations(points, 2):
            if i <= x or j >= y:
                continue
            g = gcd(y - j, i - x)
            u, v = (y - j) // g, (i - x) // g
            z = u * x + v * y
            if all(u * k + v * l <= z for k, l in points):
                out.add((u, v, z))
        return out

    faces = [(x * b, y * a, z * H) for x, y, z in edges(xs)]
    faces += [(x * a, y * b, z * W) for x, y, z in edges(ys)]
    faces.extend([(-1, 0, 0), (0, -1, 0)])
    answer = Fraction(0)
    for (x, y, z), (u, v, t) in combinations(faces, 2):
        den = x * v - y * u
        if not den:
            continue
        left, right = z * v - y * t, x * t - z * u
        if den < 0:
            left, right, den = -left, -right, -den
        if min(left, right) < 0:
            continue
        if all(w * left + h * right <= n * den for w, h, n in faces):
            answer = max(answer, Fraction(left + right, den))
    return answer


def fractional(W, H, a, b):
    """Solve the original finite placement LP; return the common primal/dual value."""
    pieces = []
    for w, h in sorted({(a, b), (b, a)}):
        for x in range(W + 1 - w):
            for y in range(H + 1 - h):
                pieces.append([i + W * j for i in range(x, x + w) for j in range(y, y + h)])
    # Reflect in the horizontal and vertical axes. Work with one variable
    # per orbit, then expand both certificates on the original matrix.
    def reflect(cells, a, b):
        return tuple(sorted((W - 1 - x if a else x) + W * (H - 1 - y if b else y)
                            for y, x in map(lambda i: divmod(i, W), cells)))

    def orbits(items):
        groups = {}
        for i, cells in enumerate(items):
            key = min(reflect(cells, x, y) for x in range(2) for y in range(2))
            groups.setdefault(key, []).append(i)
        return list(groups.values())

    batch = orbits(pieces)
    units = orbits([(i,) for i in range(W * H)])
    n, m = len(batch), len(units)
    A = [[0] * (n + m) + [1] for i in range(m)]
    for i, unit in enumerate(units):
        A[i][n + i] = 1
        for k, part in enumerate(batch):
            A[i][k] = sum(unit[0] in pieces[j] for j in part)
    A.append([-len(part) for part in batch] + [0] * (m + 1))
    basis = list(range(n, n + m))
    den = 1
    steps = 0
    while True:
        k = next((j for j, c in enumerate(A[-1][:-1]) if c < 0), None)
        if k is None:
            break
        # Bland's rule. Every entry represents its value times den.
        i = min(
            (Fraction(A[j][-1], A[j][k]), basis[j], j)
            for j in range(m)
            if A[j][k] > 0
        )[-1]
        pivot, value = A[i], A[i][k]
        for j in range(m + 1):
            if i != j:
                row = A[j]
                c = row[k]
                raw = [x * value - y * c for x, y in zip(row, pivot)]
                require(all(x % den == 0 for x in raw), "nonintegral tableau")
                A[j] = [x // den for x in raw]
        den = value
        basis[i] = k
        steps += 1

    # The sorted placement list and the integer primal and dual vectors
    # suffice to verify the reported optimum without trusting the solver.
    primal = [0] * len(pieces)
    for i, v in enumerate(basis):
        if v < n:
            for j in batch[v]:
                primal[j] = 4 * A[i][-1]
    dual = [0] * (W * H)
    for i, cell_set in enumerate(units):
        for j in cell_set:
            dual[j] = (4 // len(cell_set)) * A[-1][n + i]
    den *= 4
    require(min(primal + dual) >= 0 and sum(primal) == sum(dual), "objectives")
    loads = [0] * (W * H)
    for cells, amount in zip(pieces, primal):
        for cell in cells:
            loads[cell] += amount
        require(sum(dual[cell] for cell in cells) >= den, "dual")
    require(max(loads) <= den, "primal")
    return Fraction(sum(primal), den), steps, len(pieces)


def paint(W, H, a, b, result):
    packed = result.packing
    require(packed.count == result.value, packed)
    seen = set()
    for j in range(packed.count):
        x, y, w, h = packed.tile(j)
        require((w, h) in ((a, b), (b, a)), "tile size")
        require(x >= 0 and x + w <= W and y >= 0 and y + h <= H, packed, j)
        for i in range(x, x + w):
            for k in range(y, y + h):
                require((i, k) not in seen, packed, j)
                seen.add((i, k))
    require(len(seen) == packed.count * a * b, "covered cells")
    for i in (-1, True, packed.count):
        try:
            packed.tile(i)
        except IndexError:
            continue
        raise ArithmeticError(("bad index accepted", i))


def compare(W, H, a, b, stats, exact=True):
    args = W, H, a, b
    R = profile(*args)
    result = sp.analyze(*args)
    stats["profile comparisons"] += 1
    require(R == result.value, args, R, result)
    if result.sharp:
        paint(*args, result)
        stats["sharp"] += 1
        stats["tiles"] += result.value.numerator
        if R > 0:
            require(sp.decide(*args, int(R)), args)
    if exact:
        x, count, placements = fractional(*args)
        require(x <= R and (x == R) == result.sharp, args, R, x, result)
        require(x <= result.upper or x.denominator > 1, args, R, x)
        stats["exact LP comparisons"] += 1
        stats["fractional optima with a denominator"] += int(x.denominator != 1)
        stats["pivots"] += count
        stats["placements"] += placements
    require(sp.decide(*args, result.upper + 1) is False, args)
    stats[result.reason] += 1


def main():
    small = Counter()
    for W in range(1, 8):
        for H in range(1, 8):
            for a in range(1, 6):
                for b in range(a, 6):
                    compare(W, H, a, b, small)
    print("all small instances", dict(small), flush=True)
    extra = Counter()
    for args in [(13, 14, 4, 3), (11, 11, 3, 4), (8, 10, 3, 4), (11, 8, 5, 2)]:
        compare(*args, extra)
        print(args, sp.analyze(*args).reason, flush=True)
    print("additional instances", dict(extra), flush=True)


if __name__ == "__main__":
    main()
