"""Extend a labeled planar configuration to an inscribed Hamiltonian cone."""
import argparse
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations
import json
from pathlib import Path


def sign(value):
    # The optional Perles fixture uses a+b*phi, where 2*phi = 1+sqrt(5).
    if isinstance(value, (int, Fraction)):
        return (value > 0) - (value < 0)
    a, b = 2 * value.a + value.b, value.b
    if not a or not b or (a > 0) == (b > 0):
        return sign(a + b)
    return sign(a) * sign(a * a - 5 * b * b)


def ordered(values):
    return sorted(values, key=cmp_to_key(lambda a, b: sign(a-b)))


def area(p, q, r):
    return (q[0]-p[0])*(r[1]-p[1]) - (q[1]-p[1])*(r[0]-p[0])


def columns(points):
    n = len(points)
    if n < 3 or not any(sign(area(*tri)) for tri in combinations(points, 3)):
        raise ValueError("expected a planar configuration of rank three")
    if any(a == b for a, b in combinations(points, 2)):
        raise ValueError("expected distinct points")
    for shear in range(n*(n-1)//2 + 1):
        xs = [x + shear*y for x, y in points]
        if all(sign(u-v) for u, v in combinations(xs, 2)):
            break
    indices = sorted(range(n), key=cmp_to_key(lambda i, j: sign(xs[i]-xs[j])))
    lo, hi = xs[indices[0]], xs[indices[-1]]
    ys = ordered(y for x, y in points)
    zero = lo - lo
    cloud = [(zero-1, zero)]
    rows = [[0]]
    original = [None]*n
    for i, label in enumerate(indices, 1):
        x = (xs[label]-lo)/(hi-lo)
        y = (points[label][1]-ys[0])/(ys[-1]-ys[0])
        upper = zero + 8 - x*x/10
        lower = -upper
        heights = [lower, lower+1, y, upper] if i % 2 else [lower, y, upper-1, upper]
        original[label] = len(cloud) + (2 if i % 2 else 1)
        rows.append(list(range(len(cloud), len(cloud) + len(heights))))
        cloud.extend((x, h) for h in heights)
    rows.append([len(cloud)])
    cloud.append((zero+2, zero))
    return cloud, rows, original


def strip(left, right, height):
    i = j = 0
    triangles = []
    while i+1 < len(left) or j+1 < len(right):
        if i+1 == len(left):
            take_left = False
        elif j+1 == len(right):
            take_left = True
        else:
            difference = (height[left[i]] + height[left[i+1]]
                          - height[right[j]] - height[right[j+1]])
            comparison = sign(difference)
            if not comparison:
                return []
            take_left = comparison < 0
        if take_left:
            triangles.append((left[i], right[j], left[i+1]))
            i += 1
        else:
            triangles.append((left[i], right[j], right[j+1]))
            j += 1
    return triangles


def empty_circles(points, path):
    """Check every proposed triangle's strict empty-circle inequalities."""
    norm = [x*x+y*y for x, y in points]
    for i, j, k in path:
        a, b, c = points[i], points[j], points[k]
        det = area(a, b, c)
        if sign(det) <= 0:
            return False
        h = ((norm[j]-norm[i])*(c[1]-a[1]) - (norm[k]-norm[i])*(b[1]-a[1]))
        v = ((b[0]-a[0])*(norm[k]-norm[i]) - (c[0]-a[0])*(norm[j]-norm[i]))
        for t, (x, y) in enumerate(points):
            if t not in (i, j, k) and sign(det*(norm[t]-norm[i])-h*(x-a[0])-v*(y-a[1])) <= 0:
                return False
    return True


def construct(points):
    cloud, rows, original = columns(points)
    n = len(points)
    hull = [rows[0][0]] + [r[0] for r in rows[1:-1]] + [rows[-1][0]] + [
        r[-1] for r in reversed(rows[1:-1])]
    for e, f in zip(hull, hull[1:]+hull[:1]):
        if any(sign(area(cloud[e], cloud[f], p)) <= 0
               for j, p in enumerate(cloud) if j not in (e, f)):
            raise AssertionError("strict supporting hull edge failed")

    eps = Fraction(1)
    while True:
        eps /= 2
        tilt = eps*eps
        plane = [(x + tilt*eps*y, eps*y) for x, y in cloud]
        height = [tilt*x+y for x, y in plane]
        path = []
        for i, (left, right) in enumerate(zip(rows, rows[1:])):
            triangles = strip(left, right, height)
            if not triangles:
                break
            path.extend(reversed(triangles) if i % 2 == 0 else triangles)
        else:
            if (all(len(set(a) & set(b)) == 2 for a, b in zip(path, path[1:]))
                    and empty_circles(plane, path)):
                break

    zero = plane[0][0]*0
    lifted = [(zero, zero, zero+1)]
    for x, y in plane:
        norm = x*x+y*y
        lifted.append((2*x/(norm+1), 2*y/(norm+1), (norm-1)/(norm+1)))
    assert all(sum(v*v for v in p) == 1 for p in lifted)
    recovered = [(lifted[i+1][0]/(zero+1-lifted[i+1][2]),
                  lifted[i+1][1]/(zero+1-lifted[i+1][2])) for i in original]
    assert all(sign(area(*(points[i] for i in triple))) ==
               sign(area(*(recovered[i] for i in triple)))
               for triple in combinations(range(n), 3))
    cells = [[0, *(v+1 for v in tri)] for tri in path]
    assert len(cells) == len({tuple(sorted(t)) for t in cells}) == 6*n
    assert len(lifted) == 4*n+3 and len(path)+len(hull) == 2*len(lifted)-4
    return eps, lifted, [i+1 for i in original], cells


def encode(value):
    return str(value) if isinstance(value, (Fraction, int)) else value.coefficients()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--points", type=Path, help="JSON pairs of integers or rational strings")
    group.add_argument("--perles", action="store_true", help="use the golden-ratio incidence fixture")
    parser.add_argument("--save", type=Path, help="write algebraic coordinates and ordered cells")
    args = parser.parse_args()
    if args.perles:
        from inscribed import Golden
        from plane import planar_points, verify_incidences
        points = planar_points(Golden(Fraction(0), Fraction(1)))
        verify_incidences(points)
    else:
        data = (json.loads(args.points.read_text()) if args.points else
                [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 2)])
        if any(len(row) != 2 or any(type(x) not in (int, str) for x in row) for row in data):
            raise ValueError("use integers or quoted rational coordinates")
        points = [tuple(map(Fraction, p)) for p in data]
    eps, vertices, original, cells = construct(points)
    summary = {"input_points": len(points), "vertices": len(vertices),
               "tetrahedra": len(cells), "apex": 0, "compression": str(eps),
               "original_labels": original}
    if args.save:
        data = {**summary, "polynomial": [-1, -1, 1] if args.perles else [0, 1],
                "interval": [1, 2] if args.perles else [-1, 1],
                "vertices": [[encode(x) for x in point] for point in vertices],
                "cells_in_path_order": cells}
        args.save.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
