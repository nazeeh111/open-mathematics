from class8_filtered_probe import TrackedAlgebra, remainder, bracket_dimensions
from itertools import combinations
from functools import lru_cache
from unittest.mock import patch
import truncated_upper as upper

a = TrackedAlgebra(4, 8)
with patch.object(upper, "TruncatedAlgebra", return_value=a):
    upper.upper_dimensions(4, 8, 2)


def red(v, cap):
    return remainder(a, v & a.masks[cap]) & a.masks[cap]


def prod(x, y, cap):
    return red(x ^ y ^ a.mul(x, y, cap), cap)


def inv(x, cap):
    result = 0
    power = x
    for _ in range(cap):
        result ^= power
        power = red(a.mul(power, x, cap), cap)
    return result


def comm(x, y, cap):
    return prod(prod(inv(x, cap), inv(y, cap), cap), prod(x, y, cap), cap)


b = {1: a.letters}
for d in range(2, 6):
    rows = {}
    for x in b[d - 1]:
        for y in a.letters:
            g = comm(x, y, 5)
            z = g & a.masks[d]
            while z:
                p = (z & -z).bit_length() - 1
                if p not in rows:
                    rows[p] = g
                    break
                g = prod(g, rows[p], 5)
                z = g & a.masks[d]
    b[d] = list(rows.values())
print("Group prefixes", [len(values) for values in b.values()])


def elim(cols):
    pivots = {}
    kernel = []
    for k, u, v in cols:
        while v:
            p = v.bit_length() - 1
            if p not in pivots:
                pivots[p] = (v, u)
                break
            r, w = pivots[p]
            v ^= r
            u ^= w
        else:
            kernel.append((k, u))
    return pivots, kernel


def solve(u, v, pivots):
    for p, (r, w) in sorted(pivots.items(), reverse=True):
        if v >> p & 1:
            u ^= w
            v ^= r
    return u, v


def sq(x, d):
    return red(a.mul(x, x, d), d)


def directions(x):
    _, small = elim((d, u, sq(prod(x, u, 5), 5)) for d in (4, 3) for u in b[d])
    piv, top = elim((5, u, sq(prod(x, u, 5), 6)) for u in b[5])
    return ([(2, y) for y in a.letters if y != x] + small + top, piv)


info = {x: directions(x) for x in a.letters}
print("Normalized prefix direction counts", [len(v[0]) for v in info.values()])


@lru_cache(None)
def prefix(x, dirs):
    s = 0
    for d, u in dirs:
        if d != 2:
            s ^= u
    s, _ = solve(s, sq(prod(x, s, 5), 6), info[x][1])
    r = prod(x, s, 5)
    for d, u in dirs:
        if d == 2:
            r = red(a.conjugate(r, u), 5)
    return r


def supports(dirs, budget, start=0):
    yield ()
    for i in range(start, len(dirs)):
        d = dirs[i][0]
        if d - 1 > budget:
            break
        for tail in supports(dirs, budget - d + 1, i + 1):
            yield (dirs[i],) + tail


toprows = {}


def add_pair(x, y):
    xy = a.mul(x, y, 6)
    yx = a.mul(y, x, 6)
    r = red(a.mul(xy, xy) ^ a.mul(yx, yx), 8) & ~a.masks[7]
    while r:
        p = (r & -r).bit_length() - 1
        if p not in toprows:
            toprows[p] = r
            return
        r ^= toprows[p]


for i, x in enumerate(a.letters):
    for y in a.letters[i:]:
        dirs = sorted(
            (d, side, u) for side, w in enumerate((x, y)) for d, u in info[w][0]
        )
        for select in supports(dirs, 4):
            add_pair(
                prefix(x, tuple((d, u) for d, side, u in select if not side)),
                prefix(y, tuple((d, u) for d, side, u in select if side)),
            )
        print("nonzero linear pair top rank", len(toprows))
# One linear-zero side, initially degree two.
quadratics = [0]
for u in b[2]:
    quadratics += [prod(q, u, 4) for q in quadratics]
for q in quadratics[1:]:
    if sq(q, 4):
        continue
    piv3, k3 = elim((2, u, sq(q ^ u, 5) ^ sq(q, 5)) for u in b[3])
    q, rem = solve(q, sq(q, 5), piv3)
    if rem:
        continue
    piv4, k4 = elim((3, u, sq(q ^ u, 6) ^ sq(q, 6)) for u in b[4])
    for x in a.letters:
        dirs = sorted(
            [(d, 0, u) for d, u in info[x][0]] + [(d, 1, u) for d, u in k3 + k4]
        )
        for select in supports(dirs, 2):
            y = q
            for _, side, u in select:
                if side:
                    y ^= u
            y, _ = solve(y, sq(y, 6), piv4)
            add_pair(prefix(x, tuple((d, u) for d, side, u in select if not side)), y)
print("mixed top rank", len(toprows))
cubics = [0]
for u in b[3]:
    cubics += [q ^ u for q in cubics]
for y in cubics:
    if not sq(y, 6):
        for x in a.letters:
            add_pair(x, y)
for x, y in combinations((q for q in quadratics if not sq(q, 4)), 2):
    add_pair(x, y)
print("Final added top rank", len(toprows))
for row in toprows.values():
    a.add_ideal_row(row, a.basis)
print("Admissible class-eight dimensions", bracket_dimensions(a))
