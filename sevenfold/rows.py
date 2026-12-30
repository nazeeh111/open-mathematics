"""Exact checks on the two even-level lists of a staircase.

Given odd d,e >= 3, enumerate all ordered factor pairs of 3(de)^2.
For each pair, try every possible center of a half-turn on the
even marks. The checks on the finite lists require no limiting argument
and make no completeness claim at a specific scale.

    python3 -B rows.py 3 5
"""
from math import isqrt


def need(test, msg):
    if not test:
        raise ValueError(msg)


def factors(n):
    for i in range(1, isqrt(n)+1):
        if n % i == 0:
            yield i, n//i
            if i*i != n:
                yield n//i, i


def lists(d, e):
    need(all(isinstance(t, int) and t >= 3 and t % 2 for t in (d, e)),
         "d and e must be odd and at least three")
    h = d*e
    width = 3*h
    left, right = [], []
    for i in range(-(h//2), h//2+1):
        j, t = divmod(i+d//2, d)
        g = j-e*i
        s = j-e*(t-d//2)
        x = 2*width*g
        left.append((x, x+2*i, 1 if s > 0 else -1))
        right.append((x+width-2*i, x+width, 1 if s < 0 else -1))
    return left, right


def permits(A, D, x, y):
    def residues(row):
        return {(i % (2*x), j % (2*y)): s for i, j, s in row}

    def matches(points, u, v):
        for (i, j), s in points.items():
            t = ((2*u-i) % (2*x), (2*v-j) % (2*y))
            if t == (i, j):
                if s != -1:
                    return False
            elif points.get(t) != -s:
                return False
        return True

    a, b = residues(A), residues(D)
    if len(a) != len(A) or len(b) != len(D):
        return False
    # Both lists have odd size. A center modulo (x,y) must name
    # a fixed negative entry of each of them.
    centers = {(i % x, j % y) for i, j, s in A if s == -1}
    centers.intersection_update((i % x, j % y) for i, j, s in D if s == -1)
    return any(matches(a, u, v) and matches(b, u, v) for u, v in centers)


def check(d, e):
    A, D = lists(d, e)
    h = d*e
    n = 3*h*h
    trials = list(factors(n))
    valid = sorted((x, y) for x, y in trials if permits(A, D, x, y))
    expected = sorted((x, n//x) for x in (1, d, h, 3*h, n//d, n))
    need(valid == expected, "unexpected even-level period pair")
    return len(trials), valid


def shifted(d, e, scale, data):
    """Check the rounded half-vectors by exact rational inequalities."""
    from fractions import Fraction
    h = d*e
    k = 3*h*e
    s = scale
    eps = Fraction(1, (1 << 20)*h*k)
    a, b = data["shift"]
    x0, y0 = Fraction(s*k, 2)+s*eps, s*(k-1)+2*s*eps
    need((a, b) == (2*int(x0)+1, 2*int(y0)+1), "wrong shifted offset")
    need(data["scale"] == [s, 2*s], "wrong scale")
    v = data["vectors"]
    raw = [(2*s*x+a, 4*s*y+b) for x, y in v]
    reduced = []
    for x, y in raw:
        p, q = abs(x)//2, abs(y)//2
        need(x*y > 0 and p > 0 and p <= q <= 3*p, "bad step direction")
        reduced.append((p, q))
    for i, j in ((0, 3), (1, 2)):
        def det(pair):
            return pair[i][0]*pair[j][1]-pair[i][1]*pair[j][0]
        ideal = [(s*x+x0, 2*s*y+y0) for x, y in v]
        need(det(ideal)*det(raw) > 0 and det(raw)*det(reduced) > 0,
             "wrong order within a quadrant")
    bases = [(0, 0), (0, 1), (h, 1), (1-2*h, 0)]
    for i, (x, y) in enumerate(bases):
        for j, (u, w) in enumerate(bases[:i]):
            area = abs((x+eps)*(w-Fraction(1, 2))-(u+eps)*(y-Fraction(1, 2)))
            need(area >= (eps if (i, j) == (1, 0) else Fraction(h-1, 2)-eps),
                 "direction determinant too small")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int)
    parser.add_argument("e", type=int)
    args = parser.parse_args()
    count, result = check(args.d, args.e)
    print(f"Examined {count} ordered pairs. Matching pairs follow.")
    for x, y in result:
        print(x, y)
