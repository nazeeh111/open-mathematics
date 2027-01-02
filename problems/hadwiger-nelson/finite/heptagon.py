"""Exact checks in the power basis of a primitive 42nd root. Python 3.10+."""
from functools import cache


def require(condition):
    if not condition:
        raise ArithmeticError("certificate mismatch")


def reduce_poly(a):
    v = list(a) + [0] * 12
    for n in range(len(v) - 1, 11, -1):
        for j, c in enumerate((1, 1, 0, -1, -1, 0, 1, 0, -1, -1, 0, 1)):
            v[n - 12 + j] -= v[n] * c
    return tuple(v[:12])


@cache
def root(j):
    return reduce_poly([0] * (j % 42) + [1])


def total(terms):
    return tuple(map(sum, zip(*terms)))


def scale(n, a):
    return tuple(n * x for x in a)


def mul(a, b):
    v = [0] * 23
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i + j] += x * y
    return reduce_poly(v)


def conjugate(v):
    return total(scale(x, root(-j)) for j, x in enumerate(v))


def orbit(v):
    return [mul(v, root(j)) for j in range(21)]


def directions():
    # For t^7=1, t != 1, (t-1) sum(j t^j) = 7.
    d = total(scale(s * j, root(a * (2*j + 1) + b))
              for a, b, s in [(6, 14, 1), (24, 0, -1)] for j in range(1, 7))
    require(mul(d, conjugate(d)) == scale(49, root(0)))
    pi = total([root(0), root(27)])
    a, b = [mul(pi, z) for z in [d, conjugate(d)]]
    require(all(x % 7 == 0 for x in a + b))
    a, b = [tuple(x // 7 for x in z) for z in [a, b]]
    require(mul(a, b) == mul(pi, pi))
    levels = [mul(pi, pi), mul(a, pi), mul(b, pi), mul(a, a), mul(b, b)]
    rows = [v for u in levels for v in orbit(u)]
    require(len(set(rows + [scale(-1, v) for v in rows])) == 210)
    return d, rows


def kernel(v, p):
    # Bit x is set iff the base-p digits of x annihilate v modulo p.
    slots = [1] + [0] * (p - 1)
    size = 1
    for a in v:
        slots = [sum(slots[(r - a*j) % p] << (size*j) for j in range(p))
                 for r in range(p)]
        size *= p
    return slots[0]


def eliminate_six(rows):
    # CRT. Given the binary form, the ternary one must avoid every kernel
    # whose row the binary form kills.
    binary = [kernel(v, 2) for v in rows]
    ternary = [kernel(v, 3) for v in rows]
    full = (1 << 3**12) - 1
    for x in range(2**12):
        blocked = 0
        for b, t in zip(binary, ternary):
            if b >> x & 1:
                blocked |= t
                if blocked == full:
                    break
        require(blocked == full)
    # A pair of binary forms is also impossible.
    for x in range(2**12):
        blocked = 0
        for b in binary:
            if b >> x & 1:
                blocked |= b
        require(blocked == (1 << 4096) - 1)


def eliminate_seven(rows):
    # Express rows in the first independent rows, in the given order.
    pivots, base = {}, []
    tests = [[] for _ in range(12)]
    for original in rows:
        v = [x % 7 for x in original]
        w = [0] * 12
        for i, (u, b) in pivots.items():
            f = v[i]
            v = [(x - f*y) % 7 for x, y in zip(v, u)]
            w = [(x + f*y) % 7 for x, y in zip(w, b)]
        if any(v):
            i = next(j for j, x in enumerate(v) if x)
            f = pow(v[i], -1, 7)
            w[len(base)] = -1
            pivots[i] = (scale(f, v), scale(-f, w))
            w = [int(j == len(base)) for j in range(12)]
            base.append(original)
        recon = total(scale(a, u) for a, u in zip(w, base))
        require(all((x-y) % 7 == 0 for x, y in zip(original, recon)))
        i = max(j for j, x in enumerate(w) if x)
        tests[i].append(tuple(a * pow(w[i], -1, 7) % 7 for a in w[:i]))
    require(len(base) == 12)
    counts = [0] * 13

    def extend(x):
        i = len(x)
        counts[i] += 1
        require(i < 12)
        banned = {(-sum(a*b for a, b in zip(x, row))) % 7 for row in tests[i]}
        for c in ([1] if i == 0 else range(1, 7)):
            if c not in banned:
                extend(x + [c])

    extend([])
    print("F7 prefixes after normalizing the first basis value", counts)


def upper(d):
    # The ring in which 7 is inverted still reduces modulo two.
    third = mul(mul(d, d), d)
    require(all((a-b) % 2 == 0 for a, b in zip(third, root(7))))
    binary = (23, 46, 4033)
    for u in [root(0), d, mul(d, d)]:
        for v in orbit(u):
            word = sum((x % 2) << j for j, x in enumerate(v))
            require(any((word & m).bit_count() % 2 for m in binary))
    # Four consecutive powers admit an additive colour map modulo six.
    f = (4, 4, 2, 4, 5, 2, 4, 5, 1, 3, 5, 4)
    u = root(0)
    for _ in range(4):
        for v in orbit(u):
            require(sum(a*b for a, b in zip(f, v)) % 6)
        u = mul(d, u)


def sample(rows):
    # Nonnegative representatives with at most k coordinatewise divisors.
    def small(n, k):
        if n == 0:
            yield ()
        else:
            for j in range(k):
                for t in small(n-1, k // (j+1)):
                    yield (j,) + t
    points = set(small(12, 7))
    require(len(points) == 271)
    for _ in range(2):
        points |= {tuple(x+y for x,y in zip(u, root(j))) for u in points for j in range(12)}
    require(len(points) == 8204)
    for v in rows:
        x = [0]*12
        for j, a in enumerate(v):
            for _ in range(abs(a)):
                x[j] += 1 if a > 0 else -1
                points.add(tuple(x))
    require(len(points) == 9190)
    return points


def ordinary(rows):
    points = sample(rows)
    # Fang's unit-vector classification is used only in this pass.
    adj = {x: set() for x in points}
    for v in rows:
        for x in points:
            y = tuple(a+b for a, b in zip(x, v))
            if y in points:
                adj[x].add(y)
                adj[y].add(x)
    edges = [(x, y) for x in points for y in adj[x] if x < y]
    require(len(edges) == 1594)
    require(sum(len(adj[x] & adj[y]) for x, y in edges) == 3*369)
    todo = [x for x in points if len(adj[x]) <= 2]
    order = []
    while todo:
        x = todo.pop()
        order.append(x)
        for y in adj.pop(x):
            adj[y].remove(x)
            if len(adj[y]) == 2:
                todo.append(y)
    require(len(order) == len(points))
    labels = {}
    remaining = {x: [] for x in points}
    for x, y in edges:
        remaining[x].append(y)
        remaining[y].append(x)
    for x in reversed(order):
        labels[x] = min({0, 1, 2} - {labels.get(y) for y in remaining[x]})
    require(all(labels[x] != labels[y] for x, y in edges))
    print(len(points), "points,", len(edges), "unit pairs, 369 triangles, proper three-colouring")


if __name__ == "__main__":
    delta7, rows = directions()
    ordinary(rows)
    upper(delta7)
    eliminate_six(rows)
    eliminate_seven(rows)
    print("Verified both maps and excluded C2 x C2, C6 and C7 on five levels.")
