"""Construct the cycle, free path and (for chains) prescribed path witnesses.

All projected coordinates and heights are rational. A row [X,Y,Z,H]
represents (X/H,Y/H,Z/H) with Z positive except at p, the origin.
The ordered list of sides of a chamber follows its projected boundary.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import accumulate, count, pairwise
from math import lcm


def name(*v):
    return tuple(sorted(v))


def sides(vertices):
    return pairwise(vertices + vertices[:1])


def rows(q, height):
    """A common translation of all heights makes them positive."""
    shift = max(0, 1 - min(height.values()))
    out = {"p": [0, 0, 0, 1]}
    for v, (x, y) in q.items():
        z = height[v] + shift
        den = lcm(x.denominator, y.denominator, z.denominator)
        out[v] = [int(x * den), int(y * den), den, int(z * den)]
    return out


def area(q, a, b, c):
    x, y = q[a]
    u, v = q[b]
    r, s = q[c]
    return (u - x) * (s - y) - (v - y) * (r - x)


def plane(q, height, a, b, c, v):
    """Value of the affine interpolant on the projected site v."""
    return Q(
        height[a] * area(q, v, b, c)
        + height[b] * area(q, a, v, c)
        + height[c] * area(q, a, b, v),
        area(q, a, b, c),
    )


def neighbor(ring, a, b):
    i = ring.index(a)
    w = ring[i - 1]
    return ring[(i + 1) % len(ring)] if w == b else w


def options(q, h, rings, edge, centers):
    """Each eligible choice gives either a three- or a four-cell exchange."""
    for a, b in (edge, edge[::-1]):
        for x, y in (centers, centers[::-1]):
            w = neighbor(rings[x], a, b)
            v = neighbor(rings[y], b, a)
            if area(q, x, y, w) * area(q, x, y, a) <= 0:
                continue
            if h[w] < plane(q, h, x, b, y, w):
                yield 3, (a, w, x, b, y, v)
            elif area(q, x, y, v) * area(q, x, y, b) > 0:
                yield 4, (a, w, x, b, y, v)


def joints(q, h, rings):
    at = defaultdict(list)
    for x, r in rings.items():
        for a, b in sides(r):
            at[name(a, b)].append(x)
    return {e: min(options(q, h, rings, e, cs)) for e, cs in at.items() if len(cs) == 2}


def exchange(cost, labels):
    a, w, x, b, y, v = labels

    def group(s):
        return [
            name(*(labels[int(c)] if c != "p" else "p" for c in word))
            for word in s.split()
        ]

    old = group("012p 023p 034p")
    if cost == 3:
        return old, [
            (name("p", x, b), group("234p"), name("p", b, y)),
            (name("p", w, x), group("124p 1234 0123 0134 014p"), name("p", a, y)),
        ]
    assert cost == 4
    return old + group("345p"), [
        (name("p", w, x), group("124p 245p"), name("p", v, y)),
        (name("p", a, y), group("014p 0124 0234 2345 235p"), name("p", b, x)),
    ]


def routes(rings, choices, omit=None):
    """Match the two occurrences of each radial contact."""
    runs = []
    gone = set()
    for e, action in choices.items():
        if e == omit:
            continue
        old, part = exchange(*action)
        assert gone.isdisjoint(old)
        gone.update(old)
        runs.extend(part)
    for x, ring in rings.items():
        for a, b in sides(ring):
            t = name("p", x, a, b)
            if t not in gone:
                runs.append((name("p", x, a), [t], name("p", x, b)))
    ports = defaultdict(list)
    for j, (a, path, b) in enumerate(runs):
        assert set(a) <= set(path[0]) and set(b) <= set(path[-1]) and a != b
        ports[a].append(j)
        ports[b].append(j)
    assert all(len(ix) == 2 for ix in ports.values())
    left = set(range(len(runs)))
    circles = []
    while left:
        start = i = min(left)
        port = runs[i][0]
        block = []
        while i in left:
            left.remove(i)
            a, path, b = runs[i]
            if b == port:
                a, b, path = b, a, path[::-1]
            assert a == port
            block.extend(path)
            (i,) = set(ports[b]) - {i}
            port = b
        assert i == start and port == runs[i][0]
        circles.append(block)
    if omit is None:
        (order,) = circles
        return order
    assert len(circles) == 2
    A, B = circles
    mark = {"p", *omit}
    (i,) = [i for i, t in enumerate(A) if mark <= set(t)]
    (j,) = [j for j, t in enumerate(B) if mark <= set(t)]
    return A[i + 1 :] + A[: i + 1] + B[j:] + B[:j]


def witnesses(q, h, rings, prices, layout):
    tasks = joints(q, h, rings)
    assert {e: c for e, (c, _) in tasks.items()} == prices
    omit = max(tasks, key=lambda e: prices[e])
    return {
        "layout": layout,
        "points": rows(q, h),
        "rings": rings,
        "seams": [[*e, p] for e, p in prices.items()],
        "omit": omit,
        "old": [name("p", a, b, x) for x, r in rings.items() for a, b in sides(r)],
        "cycle": routes(rings, tasks),
        "path": routes(rings, tasks, omit),
    }


def prescribed(x, ring, w):
    """The upper arc and right sector form the convex run."""
    v = ring[w + 1 :] + ring[:1]
    assert len(v) == w + 2
    path = []
    for j in range(1, w + 1):
        A = name(x, v[0], v[j], v[j + 1])
        B = name("p", v[0], v[j], v[j + 1])
        path.extend((B, A) if j % 2 else (A, B))
    path.append(name("p", x, v[0], v[-1]))
    return [name("p", x, a, b) for a, b in pairwise(ring[: w + 2])] + path[::-1]


def chain(widths, prices, flat=()):
    """An arbitrary cost word on a chain, with optional quadrilaterals."""
    assert len(widths) == len(prices) + 1 and min(widths) >= 4 and prices
    assert set(prices) <= {3, 4} and set(flat) <= set(range(len(widths)))
    H = 100 * (len(widths) + 1) ** 2
    delta = Q(1, 2 * max(widths))
    alpha = delta**2
    q, h, rings, want = {}, {}, {}, {}
    prescribed_order = []
    for i, (a, b) in enumerate(pairwise(accumulate(widths, initial=0))):
        s = Q(1, b - a)
        m = Q(2 * i + 1, 2)
        x = f"x{i}"
        q[x] = (m, 0)
        h[x] = 1 + m**2 - Q(1, 4) + alpha
        bottom = []
        top = []
        for j in range(a, b + 1):
            t = i + (j - a) * s
            r = (
                i + 1 - delta
                if j == b - 1 and i < len(prices) and prices[i] == 3
                else t
            )
            u, d = f"u{j}", f"d{j}"
            q[d], q[u] = (t, t**2 - H), (r, H - r**2)
            h[d], h[u] = 1 + t**2, 1 + r**2
            top.append(u)
            bottom.append(d)
        if i in flat:
            h[bottom[2]] = plane(q, h, x, bottom[1], bottom[3], bottom[2])
        ring = rings[x] = top[:1] + bottom + top[:0:-1]
        prescribed_order.extend(prescribed(x, ring, b - a))
        if i < len(prices):
            want[name(bottom[-1], top[-1])] = prices[i]
    result = witnesses(q, h, rings, want, "chain")
    result.update(widths=widths, flat=sorted(flat), prescribed=prescribed_order)
    return result


def tree(children, gap=5):
    """A rooted ordered tree. Each child is (desired cost, its own children).

    Put all projected rim sites on the parabola. Later subtrees use
    disjoint subintervals. The unused closing chord of the root lies on
    the outer boundary. All nonroot polygons use it for their parent.
    """
    assert children and type(gap) is int and gap >= 4
    q, h, rings, want = {}, {}, {}, {}

    def site(t):
        v = "z" + str(len(q))
        q[v] = (t, t * t)
        return v

    def attach(group, parent=None):
        x = f"x{len(rings)}"
        if parent is None:
            n = (gap + 1) * len(group)
            ring = [site(Q(i)) for i in range(n)]
            for v in ring:
                h[v] = 1
            q[x] = tuple(sum(q[v][k] for v in ring) / n for k in range(2))
            h[x] = 0
            rings[x] = ring
            shift = 0
        else:
            y, a, b, price = parent
            lo = q[a][0]
            span = q[b][0] - lo
            assert span > 0
            n = (gap + 1) * (len(group) + 1)
            time = [Q(j - 1, n - 3) for j in range(1, n - 1)]
            # Uniform interior spacing with points very close to the ends.
            time[0] = Q(1, 64 * n)
            time[-1] = 1 - time[0]
            ring = [a] + [site(lo + t * span) for t in time] + [b]
            assert len(ring) == n
            rings[x] = ring
            w, v = ring[1], ring[-2]
            m = lo + span / 2
            assert price in (3, 4)
            q[x] = (m, (q[a][1] + q[b][1]) / 2 - span**2 / 8)
            assert all(area(q, t, u, x) > 0 for t, u in sides([a] + ring[2:-2] + [b]))
            for j in count():
                eps = span / (64 * n * 2**j)
                for z, t in ((w, lo + eps), (v, lo + span - eps)):
                    q[z] = (t, t * t)
                if (
                    all(area(q, t, u, x) > 0 for t, u in sides(ring))
                    and all(
                        area(q, x, y, r) * area(q, x, y, s) > 0
                        for r, s in ((a, w), (b, v))
                    )
                    and area(q, b, x, w) * area(q, b, x, a) > 0
                ):
                    break
            base = plane(q, h, a, b, y, x)
            for j in count():
                tiny = Q(1, 2**j)
                crease, depth = (1, tiny) if price == 3 else (tiny, 1)
                h[x] = base + crease
                for z in ring[1:-1]:
                    h[z] = plane(q, h, a, b, x, z) + depth * Q(
                        area(q, a, b, z), area(q, a, b, x)
                    )
                trial = min(options(q, h, rings, (a, b), [x, y]), default=None)
                if trial and trial[0] == price:
                    break
            want[name(a, b)] = price
            shift = gap
        for j, (cost, child) in enumerate(group):
            pos = shift + j * (gap + 1)
            attach(child, (x, ring[pos], ring[pos + 1], cost))

    attach(children)
    return witnesses(q, h, rings, want, "tree")


def examples():
    yield "three", chain([4, 4], [3])
    yield "four", chain([4, 4], [4])
    yield "mixed", chain([4, 7, 5, 4], [4, 3, 4], [0, 1, 2, 3])
    yield "wide", chain([11, 11, 11], [3, 4], [2])
    yield "branch", tree([(3, []), (4, []), (4, [])])
    yield "forks", tree([(4, []), (3, [(4, []), (3, [])]), (3, [])])


if __name__ == "__main__":
    import json
    from pathlib import Path

    for title, ans in examples():
        path = Path(__file__).with_name(title + ".json")
        path.write_text(json.dumps(ans, indent=1) + "\n")
