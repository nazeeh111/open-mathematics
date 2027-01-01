"""Unit circles from opposite corners of the unit square.

All coordinate enclosures are integer intervals in units of 2^-300.
Only the first four rounds need exact identification of equal points.
For the fifth we cover all possibilities, including possible duplicates.
"""
from itertools import combinations, product
from math import isqrt
from collections import defaultdict
from pathlib import Path
import argparse
import gzip
import os
import subprocess
import tempfile

U = 1 << 300
M = 1 << 49


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


# Coordinates in the first three rounds have the form
# (a + b sqrt(3) + c sqrt(2 sqrt(3))) / 2.
zero = (0, 0, 0)
one = (2, 0, 0)
half = (1, 0, 0)
root = (0, -1, 0)
shift = (2, -1, 0)
other = (-1, 0, 0)


def diff(z, w):
    return tuple(x - y for x, y in zip(z, w))


def square(t):
    a, b, c = t
    return a*a + 3*b*b, 2*a*b + 2*c*c, 2*a*c, 2*b*c


def squared(p, q):
    x, y = map(square, (diff(p[0], q[0]), diff(p[1], q[1])))
    return tuple(a + b for a, b in zip(x, y))


def opposite(a, b, c):
    return tuple(tuple(x + y - z for x, y, z in zip(u, v, w))
                 for u, v, w in zip(a, b, c))


def trial_points():
    # Representatives under the symmetries of the square.
    reps = [(zero, zero), (root, half), (shift, half), (root, other),
            (other, shift), ((1, -1, 0), (1, -1, 0)), ((1, 0, -1), half)]
    points = set()
    for x, y in reps:
        for a, b in product((x, diff(one, x)), (y, diff(one, y))):
            points.update(((a, b), (b, a)))
    return points


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def minus(x, y):
    return x[0] - y[1], x[1] - y[0]


def times(x, y):
    t = x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1]
    return min(t)//U, -(-max(t)//U)


def halve(t):
    return t[0]//2, -(-t[1]//2)


def root_interval(t):
    return isqrt(max(t[0], 0)*U), isqrt(max(t[1], 0)*U) + 1


R3 = root_interval((3*U, 3*U))
T = root_interval(plus(R3, R3))


def exact_box(p):
    def coordinate(a, b, c):
        r = b*R3[0], b*R3[1]
        t = c*T[0], c*T[1]
        return halve((a*U + min(r) + min(t), a*U + max(r) + max(t)))
    return tuple(coordinate(*v) for v in p)


def length(x, y):
    dx, dy = map(minus, x, y)
    return plus(times(dx, dx), times(dy, dy))


def multiplicity(a, b):
    if squared(a, b) == (16, 0, 0, 0):
        return 1
    lo, hi = length(exact_box(a), exact_box(b))
    check(hi < 4*U or lo > 4*U, (a, b, "ambiguous comparison"))
    return 2 if hi < 4*U else 0


def intersections(x, y):
    lo, hi = length(x, y)
    check(lo > 0, "possible coincident centres")
    if lo > 4*U:
        return
    # sqrt(max(0,4/d^2 - 1)). A straddling interval at a tangency
    # can introduce extra boxes but cannot omit an intersection.
    t = root_interval((4*U*U//hi - U, -(-4*U*U//lo) - U))
    sx, sy = map(plus, x, y)
    dx, dy = map(minus, y, x)
    u, v = times(t, dy), times(t, dx)
    yield halve(minus(sx, u)), halve(plus(sy, v))
    yield halve(plus(sx, u)), halve(minus(sy, v))


def adjacency(old, pool):
    return {p: {q for q in pool if squared(p, q) == (4, 0, 0, 0)}
            for p in old}


def first_four():
    pool = trial_points()
    edges = adjacency(pool, pool)
    old = {(zero, zero), (one, one)}
    orders = [len(old)]
    for _ in range(3):
        new = set(old)
        for a, b in combinations(old, 2):
            both = edges[a] & edges[b]
            check(len(both) == multiplicity(a, b), (a, b))
            new.update(both)
        old = new
        orders.append(len(old))
    check(old == pool, "third round")
    # Reflection in the midpoint recovers the second intersection.
    more = set(old)
    pairs = list(combinations(sorted(old), 2))
    for a, b in pairs:
        for c in edges[a] & edges[b]:
            more.add(opposite(a, b, c))
    adj = adjacency(old, more)
    boxes = [exact_box(p) for p in sorted(more)]
    for a, b in pairs:
        left = multiplicity(a, b) - len(adj[a] & adj[b])
        if left:
            check(left == 2, (a, b, left))
            boxes.extend(intersections(exact_box(a), exact_box(b)))
    # The exact points and remaining pairs must be mutually disjoint.
    for p, q in combinations(boxes, 2):
        check(length(p, q)[0] > 0, "overlap in round four")
    return orders + [len(boxes)], boxes


def grid_point(p):
    def centre(t):
        lo, hi = t
        x = ((lo + hi)*M + U)//(2*U)
        check((x-1)*U <= lo*M and hi*M <= (x+1)*U, "box too wide")
        return x
    return tuple(map(centre, p))


def grid():
    orders, boxes = first_four()
    cells = set(map(grid_point, boxes))
    for a, b in combinations(boxes, 2):
        for p in intersections(a, b):
            cells.add(grid_point(p))
    return orders, sorted(cells)


def verify(cells, labels):
    check(len(cells) == len(labels), "cell count")
    check(all(c < 3 for c in labels), "outside the palette")
    # Floor the scaled coordinates onto a coarser grid. Neighbours
    # have bucket offsets of length between 62 and 66 (see the paper).
    bins = defaultdict(list)
    for (x, y), c in zip(cells, labels):
        bins[x // (M//64), y // (M//64)].append((x, y, c))
    shifts = [(i, j) for i in range(67) for j in range(-66, 67)
              if (i or j > 0) and 62*62 <= i*i+j*j <= 66*66]
    low, high = M*M-9*M, M*M+9*M
    candidates = 0
    for (a, b), row in bins.items():
        for i, j in shifts:
            other_row = bins.get((a+i, b+j))
            if not other_row:
                continue
            for x, y, c in row:
                for v, w, d in other_row:
                    if low <= (x-v)**2+(y-w)**2 <= high:
                        candidates += 1
                        check(c != d, ("equal labels", x, y, v, w))
    return candidates


def second_pass(cells, labels):
    src = Path(__file__).with_name("sweep.cpp")
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / "sweep"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        "-Wall", "-Wextra", "-Werror", str(src), "-o", str(exe)],
                       check=True)

        def rows(colouring):
            return "".join(f"{x} {y} {z}\n" for (x, y), z in zip(cells, colouring))

        data = rows(labels)
        subprocess.run([str(exe)], text=True, input=data, check=True)
        for bad, code in ((data+"1", 6), (rows(bytes(len(labels))), 1)):
            test = subprocess.run([str(exe)], text=True, capture_output=True, input=bad)
            check(test.returncode == code, "sweep failed a negative test")
        print("Rejected incomplete input and a constant colouring")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--both", action="store_true", help="also run the C++ sweep")
    labels = gzip.decompress(Path(__file__).with_name("fifth.bin.gz").read_bytes())
    args = parser.parse_args()
    orders, cells = grid()
    check(orders == [2, 4, 12, 36, 388], "first four rounds")
    check(len(cells) == 82952, "fifth-round cover")
    edges = verify(cells, labels)
    check(edges == 192168, "possible unit edges")
    print("Unit circles", orders, "then", len(cells), "boxes,",
          edges, "candidate edges, three labels", flush=True)
    if args.both:
        second_pass(cells, labels)


if __name__ == "__main__":
    main()
