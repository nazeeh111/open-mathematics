"""Round a supplied phase-angle table to unit elements in Q(exp(i*pi/3))."""
from math import cos, isqrt, sin, sqrt
from pathlib import Path
import sys

DENOMINATOR = 7 * 13 * 19 * 31


def grid(d):
    points = set()
    for b in range(-2*d, 2*d + 1):
        discriminant = 4*d*d - 3*b*b
        if discriminant < 0:
            continue
        root = isqrt(discriminant)
        if root*root == discriminant:
            for sign in (-1, 1):
                numerator = sign*root-b
                if numerator % 2 == 0:
                    points.add((numerator//2,b))
    return sorted(points)


def round_angles(path):
    # Floating point only chooses from a finite exact set.
    points = grid(DENOMINATOR)
    directions = [(2*a+b,sqrt(3)*b) for a,b in points]
    rows = []
    for line in Path(path).read_text().splitlines():
        angle = float(line)
        x,y = cos(angle),sin(angle)
        index = max(range(len(points)),key=lambda i:x*directions[i][0]+y*directions[i][1])
        rows.append(points[index])
    assert len(rows)==1296
    return rows


if __name__=='__main__':
    for a,b in round_angles(sys.argv[1]):
        print(a,b)
