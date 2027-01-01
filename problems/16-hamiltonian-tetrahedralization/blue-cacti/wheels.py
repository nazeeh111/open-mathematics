"""Geometric checks and the two cell orders when a spoke alignment occurs."""

from collections import Counter, defaultdict
from itertools import combinations, pairwise, product

from profiles import I, P, bits, concat, enc, mirror, six


def build(flags):
    a, b, c = ((flags >> i) & 1 for i in range(3))
    r = [f"r{i}" for i in range(5)]
    g = [f"g{i}" for i in range(3 + a + b + c)]
    ts = []
    j = 0
    for i in range(5):
        if i == 0:
            ts.append(("h", "x", r[i]))
        if (a, 1, b, 1, c)[i]:
            ts += [("p", g[j], g[j + 1]), (r[i], g[j], g[j + 1])]
            j += 1
        if i == 2:
            ts.append(("x", "y", r[i]))
        if i < 4:
            ts += [(r[i], r[i + 1], g[j]), ("x" if i < 2 else "y", r[i], r[i + 1])]
    ts += [("h", "y", r[4]), ("h", "x", "y")]
    return ts, ["p", g[0], r[0], "h", r[4], g[-1]]


def data(ts, rim):
    ends = defaultdict(list)
    for i, f in enumerate(ts):
        for e in combinations(sorted(f), 2):
            ends[e].append(i)
    boundary = {}
    for i, port in enumerate((0, 1, 2, 5, 4, 3)):
        e = tuple(sorted((rim[i], rim[(i + 1) % 6])))
        assert len(ends[e]) == 1
        boundary[e] = port
    assert all(len(a) == (1 if e in boundary else 2) for e, a in ends.items())
    return ends, boundary


def choices(ts, rim):
    ends, boundary = data(ts, rim)
    inside = sorted(set(sum(ts, ())) - set(rim))
    pos = {v: 1 << i for i, v in enumerate(rim + inside)}
    T = len(ts)
    edges = [
        (pos[a] | pos[b], v[0], v[1] if len(v) == 2 else T + boundary[a, b])
        for (a, b), v in ends.items()
    ]
    adjacent = [0] * T
    for _, i, j in edges:
        if j < T:
            adjacent[i] |= 1 << j
            adjacent[j] |= 1 << i
    stars = []
    for v in inside:
        fan = [i for i, f in enumerate(ts) if v in f]
        if len(fan) == 5:
            spokes = [pos[a] | pos[b] for a, b in ends if v in (a, b)]
            stars.append((v, sum(1 << i for i in fan), spokes))
    alternatives = defaultdict(set)
    gaps = defaultdict(set)
    for color in range(0, 1 << len(pos), 2):
        mate = {}
        omit = (1 << T) - 1
        for e, i, j in edges:
            if color & e in (0, e):
                continue
            omit &= ~((1 << i) | (1 << j))
            a, b = mate.pop(i, i), mate.pop(j, j)
            if a == j:
                break
            mate[a] = b
            mate[b] = a
        else:
            if not mate or any(omit & adjacent[i] for i in bits(omit)):
                continue
            assert all(i >= T for i in mate)
            request = "".join(
                str(i - T) + str(j - T) for i, j in sorted(mate.items()) if j > i
            )
            assert request in six
            alternatives[request].add(omit)
            if omit.bit_count() == 1:
                for v, fan, spokes in stars:
                    if omit & fan and sum(color & e not in (0, e) for e in spokes) == 3:
                        gaps[request].add((v, omit.bit_length() - 1))
    return alternatives, gaps, adjacent


def check_orders():
    ts, rim = build(0)
    old = [frozenset(("q",) + f) for f in ts]
    _, ports = data(ts, rim)
    boundary = {k: frozenset(("q",) + e) for e, k in ports.items()}

    def tetra(s):
        out = frozenset(s.split())
        assert len(out) == 4
        return out

    def matches(a, b, start, stop):
        assert start <= a[0] and stop <= a[-1]
        assert all(len(x & y) == 3 for x, y in pairwise(a))
        if b:
            matches(b, [], boundary[1], boundary[2])

    def faces(a):
        mult = Counter(f for c in a for f in combinations(sorted(c), 3))
        assert all(n <= 2 for n in mult.values())
        return {f for f, n in mult.items() if n == 1}

    orders = {
        9: ([3, 10], [1, 4, 5, 8, 11, 12, 13, 14, 15, 7, 6, 2, 0]),
        6: ([3, 4, 5, 8, 9, 7, 15, 14, 13, 12, 11, 10], [1, 2, 0]),
        2: ([3, 10], [1, 4, 5, 6, 7, 9, 8, 11, 12, 13, 14, 15, 0]),
        14: ([3, 4, 5, 8, 9, 13, 12, 11, 10], [1, 2, 6, 7, 15, 0]),
        12: ([3, 4, 5, 6, 7, 15, 14, 13, 9, 8, 11, 10], [1, 2, 0]),
    }
    for t, (a, b) in orders.items():
        assert sorted(a + b + [t]) == list(range(16))
        matches([old[i] for i in a], [old[i] for i in b], boundary[0], boundary[3])
    for v in ("y", "r3"):
        assert [j for j, i in enumerate(orders[9][1]) if v in ts[i]] in (
            [6, 7, 8, 9],
            [3, 4, 5, 6],
        )
    M = tetra("x y h r2")
    chains = [
        [
            tetra("q h r2 r3"),
            old[8],
            old[11],
            old[12],
            tetra("q h r3 r4"),
            tetra("y h r3 r4"),
            tetra("y h r2 r3"),
            M,
        ],
        [
            tetra(x)
            for x in (
                "q h r2 r4",
                "q r4 g2 r2",
                "q r2 g2 g1",
                "r3 r2 g2 g1",
                "r3 r4 g2 r2",
                "y r4 r2 r3",
                "y h r2 r4",
            )
        ]
        + [M],
    ]
    for path in chains:
        for a, b in [("r0 h r2", "r0 r1 r2"), ("r1 h r2", "r0 r1 h")]:
            start = [tetra("q " + a)]
            tail = [tetra(p + " " + t) for p, t in [("x", a), ("x", b), ("q", b)]]
            middle = start + path + tail
            if "r0" in a:
                middle.reverse()
            first = [old[3], old[10]]
            second = [old[i] for i in (1, 4, 5)] + middle
            assert len(set(first + second)) == len(first + second)
            matches(first, second, boundary[0], boundary[3])
            assert faces(first + second) == faces(old)


def five_gap():
    """Tests of all orders used by the degree-five rule, ignoring geometry."""

    def path(text, start, stop):
        steps = list(map(set, text.split()))
        assert set(start) <= steps[0] and set(stop) <= steps[-1]
        assert min(map(len, steps)) == max(map(len, steps)) == 4
        assert all(len(a & b) == 3 for a, b in pairwise(steps))

    path("qikl qijk dijk dikl dilr qilr", "qkl", "qri")
    for a in ("qij", "qjk"):
        path("qijk dijk dikl qikl qdil qdri qdlr", a, "qlr")
        path("qijk qikl dikl qdil qdri qdlr", a, "qlr")
        path("qijk qikl qdil qdri qdlr", a, "qlr")
        for ca, cc in product(["dijk", ""], ["dilr", ""]):
            path(f"qijk {ca} qdik qdkl qdil {cc} qilr", a, "qlr")
        path("qijk qikl dikl dilr qilr", a, "qlr")


def shift(f):
    """The direct exceptional cover and its reflection through end columns."""
    left = P if f & 1 else I
    right = P if f & 4 else I
    q = enc(["0312"])
    assert mirror(q) == enc(["0345"])
    shifted = concat(concat(left, q | mirror(q)), right)
    a = enc(["0412" if f & 4 else "0312", "1345" if f & 1 else "0345"])
    assert a & shifted == a
    return a


def auxiliary():
    # Pure bridge child with three leaf stations.
    ts = []
    for i in range(3):
        r, s, g = f"r{i}", f"r{i + 1}", f"g{i}"
        ts += [(r, s, g), ("x", r, s)]
        if i < 2:
            t = f"g{i + 1}"
            ts += [("p", g, t), (s, g, t)]
    ts += [("h", "x", "r0"), ("h", "x", "r3")]
    rim = ["p", "g0", "r0", "h", "r3", "g2"]
    _, gap, adjacent = choices(ts, rim)
    assert ("x", 10) in gap["0345"] and ("x", 1) in gap["1324"]
    assert adjacent[10] & (1 << 1)
