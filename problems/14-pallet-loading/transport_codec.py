"""Binary normal coordinates for one of the two transport graphs.

Each coordinate tick is a quarter unit of the board. Vertex squares have
radius 1/(100*N**4) ticks. Decode validates a graph, without asserting
that a tiling realizing the proposed graph exists.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import pairwise
from math import gcd

from transport_normal import along, det, key, triangles


def need(test, why="malformed transport code"):
    if not test:
        raise ValueError(why)


def ordinary(seq, d, h, x_start, x_end):
    """Denormalize a phase word, with horizontal coordinates in board units."""
    stack = []

    def append(kind, power):
        if stack and stack[-1][0] == kind:
            power += stack.pop()[1]
        if power % d:
            stack.append((kind, power % d))

    append(0, -x_start)
    for color, power in seq:
        append(0, color)
        append(1, h * power)
        append(0, -color)
    append(0, x_end)
    return tuple(stack)


def setup(W, H, a, b, d, holes):
    need(all(type(t) is int for t in (W, H, a, b, d)))
    need(W > 0 and H > 0 and 2 <= a < b and gcd(a, b) == 1 and d in (a, b))
    need(
        all(
            type(x) is int and type(y) is int and 0 <= x < W and 0 <= y < H
            for x, y in holes
        )
    )
    need(len(set(holes)) == len(holes))
    N = 10 + W * H + W + H + a + b
    S = min(N, 2 + len(holes) + (H // (a * b)) * len(holes) // d)
    return N, S, (128 * N).bit_length(), F(1, 100 * N**4)


def dumps(W, H, a, b, d, holes, code):
    """Encode the (ports, crossing counts) output of normal.encode as bits."""
    N, S, size, _ = setup(W, H, a, b, d, holes)
    ports, counts = code
    fields = []

    def give(v):
        need(type(v) is int and 0 <= v < 1 << size)
        fields.append(format(v, "0" + str(size) + "b"))

    need(len(ports) <= 16 * S and sum(map(len, ports.values())) <= 48 * S)
    give(len(ports))
    for (x, y), fan in sorted(ports.items()):
        give(x + 2)
        give(y)
        give(len(fan))
        for (s, t), (color, weight) in sorted(fan.items()):
            need(s != x)
            slope = F(t - y, abs(s - x))
            need(slope.denominator == 1)
            give(int(s > x))
            give(2 * H + slope.numerator)
            give(color)
            give(weight)
    for n in counts:
        need(n <= 32 * N)
        give(n)
    return "".join(fields)


def _trace(faces, mult, ports, counts, d):
    """Trace chords by increasing position on each side and keep all checks."""
    internal = sorted(e for e, v in mult.items() if v == 2)
    need(len(counts) == len(internal))
    data = defaultdict(list)
    lookup = {}
    boundary = [e for e, val in mult.items() if val == 1]
    for ctr, pieces in ports.items():
        for z, (color, u) in pieces.items():
            need(z not in lookup)
            hit = [(p, q) for p, q in boundary if p < z < q and det(p, q, z) == 0]
            need(len(hit) == 1 and not data[hit[0]], "missing boundary port")
            data[hit[0]] = [z]
            lookup[z] = (ctr, color, u)
    # Reject an impossible triangle before expanding any high crossing count.
    sizes = {e: len(line) for e, line in data.items()}
    sizes.update(zip(internal, counts))
    for tri in faces:
        values = [sizes.get(key(p, q), 0) for p, q in pairwise(tri + (tri[0],))]
        need(sum(values) % 2 == 0 and 2 * max(values) <= sum(values), "triangle counts")
    for (p, q), n in zip(internal, counts):
        data[p, q] = [along(p, q, F(i + 1, n + 1)) for i in range(n)]
    links = defaultdict(list)
    for tri in faces:
        sides = []
        for p, q in pairwise(tri + (tri[0],)):
            line = data[key(p, q)]
            sides.append(line if p < q else line[::-1])
        for i in range(3):
            L, R, M = sides[i], sides[(i + 1) % 3], sides[(i + 2) % 3]
            n, rem = divmod(len(L) + len(R) - len(M), 2)
            need(not rem and 0 <= n <= min(len(L), len(R)), "triangle counts")
            for k in range(n):
                p, q = L[-1 - k], R[k]
                links[p].append(q)
                links[q].append(p)
    need(all(len(ns) == (1 if p in lookup else 2) for p, ns in links.items()))
    need(set(lookup) <= set(links))
    routed, seen = {}, set()
    for start, (ctr, color, u) in lookup.items():
        if start in seen:
            continue
        prev, here = ctr, start
        path = [ctr, start]
        while True:
            need(here not in seen, "self-intersecting path")
            seen.add(here)
            options = [z for z in links[here] if z != prev]
            need(len(options) == 1)
            q = options[0]
            path.append(q)
            if q in lookup:
                break
            prev, here = here, q
        need(q not in seen)
        seen.add(q)
        last, c, t = lookup[q]
        need(color == c and (u + t) % d == 0, "mismatched arc labels")
        path.append(last)
        for p, q in pairwise(path):
            k = key(p, q)
            need(k not in routed)
            routed[k] = (color, (u if p < q else -u) % d)
    need(set(links) == seen, "arc without a terminal")
    return routed


def loads(W, H, a, b, d, holes, bits):
    """Return the directed segment dictionary for transport_normal.search and word."""
    N, S, size, eps = setup(W, H, a, b, d, holes)
    need(type(bits) is str and len(bits) % size == 0)
    need(len(bits) <= 10000 * S * size and not set(bits) - {"0", "1"})
    cursor = 0

    def get():
        nonlocal cursor
        old = cursor
        cursor += size
        need(cursor <= len(bits), "truncated transport code")
        return int(bits[old:cursor], 2)

    c = pow(a * b // d, -1, d)
    centers = {(4 * x + 2, 4 * y + 2): x for x, y in holes}
    walls = {(-2, 2 * H): (0, 1), (4 * W + 2, 2 * H): (W, -1)}
    ports = {}
    n = get()
    need(n <= 16 * S)
    budget = 48 * S
    previous = None
    for i in range(n):
        x, y, degree = get() - 2, get(), get()
        need(-2 <= x <= 4 * W + 2 and 1 <= y <= 4 * H - 1)
        need(1 <= degree <= budget)
        budget -= degree
        p = (x, y)
        need(previous is None or previous < p)
        previous = p
        fan = ports[p] = {}
        for j in range(degree):
            side, sy, color, weight = get(), get() - 2 * H, get(), get()
            need(side <= 1 and abs(sy) <= 2 * H and sy % 2 == 0)
            need(color < d and weight < d)
            sx = 2 * side - 1
            r = eps / max(1, abs(sy))
            z = x + sx * r, y + sy * r
            need(z not in fan)
            fan[z] = color, weight
        if p in centers:
            l = centers[p]
            expect = {(x - eps, y): (l % d, (-c) % d), (x + eps, y): ((l + 1) % d, c)}
            need(fan == expect, "vacancy terminals")
        elif p in walls:
            coord, sign = walls[p]
            need(
                fan == {(x + sign * eps, y): (coord % d, (sign * H * c) % d)},
                "wall terminal",
            )
        else:
            need(len({v for v, u in fan.values()}) == 1, "mixed colors")
            need(sum(u for v, u in fan.values()) % d == 0, "unbalanced vertex")
    need(set(centers) <= set(ports))
    if H % d:
        need(set(walls) <= set(ports), "missing wall terminal")
    faces, mult = triangles(W, H, ports, eps)
    k = sum(v == 2 for v in mult.values())
    need(len(bits) == cursor + k * size, "incorrect crossing table length")
    counts = [get() for _ in range(k)]
    need(max(counts, default=0) <= 32 * N and sum(counts) <= N**10)
    return _trace(faces, mult, ports, counts, d)
