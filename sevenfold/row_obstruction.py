"""Seven compatible lattice matchings. Five of the rows have reversed sides.

Run this file with Python 3.10 or later. The calculation uses only integers.
It checks a sharp example for the row test *without* its width hypothesis.
The example fails the width test and cannot certify a common net.

A lattice here has basis (d,0), (e,h). Reduce marks modulo twice this
lattice. The center is (Z,0), and each row chain has to be preserved
by the half-turn about this center. Two full-height tests also use the caps.
"""

from math import gcd

H, C, Q = 45, 5, -31
HALF = H // 2
WIDTH = C * H
AREA = WIDTH * H
INDICES = range(-HALF, HALF + 1)
LEFT = {1, 3, 5, 6, 8, 11, 13, 15, 16, 18, 20, 21}
RIGHT = {2, 3, 5, 8, 11, 12, 14, 17, 20, 21}
# h, e, Z, rectangular periods before doubling
LATTICES = (
    (45, 0, 0, 45, 225),
    (45, 180, 0, 225, 45),
    (15, 135, 225, 675, 15),
    (9, 711, 0, 1125, 9),
    (5, 1170, 225, 2025, 5),
    (3, 987, 0, 375, 27),
    (3, 2862, 2250, 3375, 3),
)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def near(i, m):
    """Nearest integer to i/m for m odd."""
    return (i + m // 2) // m


def f(i):
    block = near(i, 5)
    return H * (5 * near(i, 15) - 4 * block - near(i - 5 * block, 3))


def g(i):
    return H * (5 * near(i, 9) - near(i, 3)) + Q * i


def gap(i):
    return WIDTH + 2 * (g(i) - f(i))


def chains():
    def sign(i, positive):
        return (i in positive) if i >= 0 else (-i not in positive)

    return (
        [(2 * f(i), 2 * i, sign(i, LEFT)) for i in INDICES],
        [(WIDTH + 2 * g(i), 2 * i, sign(i, RIGHT)) for i in INDICES],
    )


def marks_on_caps():
    # An individual central inversion changes a reflection pair to a
    # translation pair, or vice versa. It does not change its sign.
    for j in range(2 * C):
        side = 1 if j < 6 else -1
        yield side * (1080 + H * j), -side * H, j in {0, 3, 5, 8}


def transform(x, y):
    return 59 * x - 36 * y, 41 * x - 25 * y


def verify_table():
    """Use rectangular coordinates, independent of the triangular test in Lean."""
    require(59 * (-25) + 36 * 41 == 1, 'change of basis')
    require(len({(h, e) for h, e, *_ in LATTICES}) == 7, 'repeated basis')
    require(gcd(Q, H) == 1, 'residue step')
    left, right = chains()
    for function, slope in ((f, 0), (g, Q)):
        increments = []
        for i in INDICES:
            require(function(i) == -function(-i), 'oddness')
            require((function(i) - slope * i) % H == 0, 'row congruence')
            if i < HALF:
                increments.append(function(i + 1) - function(i))
        require(max(increments) - min(increments) < 2 * WIDTH, 'step spread')

    fixed = []
    for h, e, z, a, b in LATTICES:
        d, rem = divmod(AREA, h)
        require(not rem and 0 < h <= H and 0 <= e < d, 'triangular basis')
        require(a > 0 and b > 0 and a * b == AREA, 'periods')
        for column in ((d, 0), (e, h)):
            x, y = transform(*column)
            require(x % a == y % b == 0, 'basis image')

        def address(x, y):
            u, v = transform(x - z, y)
            return u % (2 * a), v % (2 * b)

        def negative(point):
            u, v = point
            return -u % (2 * a), -v % (2 * b)

        poles = []
        for chain in (left, right):
            seen = {address(x, y): (y // 2, plus) for x, y, plus in chain}
            require(len(seen) == H, 'collision in a row chain')
            for pos, (index, plus) in seen.items():
                other = negative(pos)
                require(other in seen, 'missing partner')
                if pos == other:
                    require(not plus, 'positive fixed mark')
                    poles.append(index)
                else:
                    require(seen[other][1] != plus, 'row signs')
        require(len(poles) == 2, 'fixed row count')
        fixed.append(tuple(poles))

        if h == H:
            groups = {}
            for j, (x, y, plus) in enumerate(marks_on_caps()):
                pos = address(x, y)
                opposite = negative(pos)
                key = min(pos, opposite)
                groups.setdefault(key, []).append((j, plus, pos == opposite))
            singles = 0
            for group in groups.values():
                if len(group) == 1:
                    _, plus, pole = group[0]
                    require(pole and not plus, 'cap singleton')
                    singles += 1
                else:
                    require(len(group) == 2, 'cap multiplicity')
                    i, si, pi = group[0]
                    j, sj, pj = group[1]
                    require(not pi and not pj and si != sj, 'cap pair')
                    require((i + j) % 10 == (2 if e == 0 else 4), 'cap reflection')
            require(singles == 2, 'fixed cap count')
    return tuple(fixed)


def enumerate_matches():
    """Search independently for all triangular bases and centers in this example.

    An injective chain of odd size preserved by a half-turn has a fixed
    entry. Take one from each chain. Their difference belongs to L, so
    h divides the vertical difference and the horizontal difference is
    e times the vertical quotient modulo d. This determines all possible
    shears, including the case of a zero quotient. Each first-chain mark
    used here also represents the center modulo L.
    """
    left, right = chains()
    caps = list(marks_on_caps())

    def match(chain, cx, cy, d, e, h):
        def reduce(x, y):
            q, r = divmod(y, 2 * h)
            return (x - 2 * e * q) % (2 * d), r

        if chain is caps:
            groups = {}
            for x, y, sign in chain:
                pos, opp = reduce(x - cx, y - cy), reduce(cx - x, cy - y)
                groups.setdefault(min(pos, opp), []).append((sign, pos == opp))
            for group in groups.values():
                total = sum(1 if sign else -1 for sign, _ in group)
                if total > 0 or (total < 0 and not group[0][1]):
                    return False
            return True

        points = {}
        for x, y, sign in chain:
            pos = reduce(x - cx, y - cy)
            if pos in points:
                return False
            points[pos] = sign
        for (x, y), sign in points.items():
            opp = reduce(-x, -y)
            if opp == (x, y):
                if sign:
                    return False
            elif opp not in points or points[opp] == sign:
                return False
        return True

    found = set()
    for h in range(1, H + 1):
        d, rem = divmod(AREA, h)
        if rem:
            continue
        for cx, cy, sp in left:
            if sp:
                continue
            for x, y, sq in right:
                if sq:
                    continue
                t, rem = divmod(y - cy, h)
                if rem:
                    continue
                v = gcd(t, d)
                diff = x - cx
                if diff % v:
                    continue
                step = d // v
                start = (diff // v * pow(t // v, -1, step)) % step if step > 1 else 0
                for e in range(start, d, step):
                    lists = (left, right, caps) if h == H else (left, right)
                    if all(match(row, cx, cy, d, e, h) for row in lists):
                        k, r = divmod(cy, h)
                        found.add((h, e, (cx - e * k) % d, r))
    return found


def main():
    poles = verify_table()
    expected = {(h, e, z, 0) for h, e, z, _, _ in LATTICES}
    require(enumerate_matches() == expected, 'triangular search disagrees')
    print('Seven lattice matchings. Fixed row indices follow.')
    for (h, e, z, a, b), (i, j) in zip(LATTICES, poles):
        print(f'h={h:2} e={e:4} Z={z:4}   periods {a:4} {b:3}   rows {i:3} {j:3}')
    failed = [i for i in INDICES if gap(i) <= 0]
    require(failed == [-7, -6, -5, 11, 12], 'reversed row set')
    four = [gap(i) for i in (-15, -12, -10, -7)]
    require(four == [75, 519, 395, -61], 'four-row sample')
    a, b, c, d = four
    require(a - b - c + d == -4 * WIDTH, 'mixed difference')
    print('Reversed rows', *failed)
    print('Four signed gaps', *four)
    print('Width test failed as expected. This example does not give a disk.')


if __name__ == '__main__':
    main()
