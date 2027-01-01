"""Triangulate truncated vertex complements and encode the normal arc counts."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import pairwise, product

from transport_graph import det, diff, key, sign, stats


def along(p, q, t):
    return p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])


def middle(p, q):
    return along(p, q, F(1, 2))


def trunc(c, p, eps):
    dx, dy = diff(p, c)
    assert abs(dx) != abs(dy)
    return along(c, p, eps / max(abs(dx), abs(dy)))


def triangles(W, H, ports, eps):
    stacks = defaultdict(list)
    xlines = defaultdict(set)
    ylines = defaultdict(set)

    def mark(p):
        x, y = p
        xlines[x].add(y)
        ylines[y].add(x)

    for x, y in sorted(ports):
        stacks[x].append(y)
        for u, v in product((-eps, eps), repeat=2):
            mark((x + u, y + v))
        idx = defaultdict(list)
        for p in ports[x, y]:
            dx, dy = diff(p, (x, y))
            assert max(abs(dx), abs(dy)) == eps and min(abs(dx), abs(dy)) < eps
            idx[(p[0] == x - eps, p[0] == x + eps, p[1] == y - eps)].append(p)
        for v in idx.values():
            for p, q in pairwise(sorted(v)):
                mark(middle(p, q))
    rect = []
    bottom = 0
    top = 4 * H + 4
    prev = -4
    for x, Y in sorted(stacks.items()):
        rect.append((prev, bottom, x - eps, top))
        z = 0
        for y in Y:
            rect.append((x - eps, z, x + eps, y - eps))
            z = y + eps
        rect.append((x - eps, z, x + eps, top))
        prev = x + eps
    rect.append((prev, bottom, 4 * W + 4, top))
    for x, y, r, t in rect:
        assert x < r and y < t
        for v in ((x, y), (x, t), (r, y), (r, t)):
            mark(v)
    result = []
    for x, y, r, t in rect:
        O = middle((x, y), (r, t))
        L = [(s, y) for s in sorted(ylines[y]) if x <= s < r]
        L += [(r, s) for s in sorted(xlines[r]) if y <= s < t]
        L += [(s, t) for s in sorted(ylines[t], reverse=True) if x < s <= r]
        L += [(x, s) for s in sorted(xlines[x], reverse=True) if y < s <= t]
        for p, q in pairwise(L + [L[0]]):
            assert det(O, p, q) > 0
            result.append((O, p, q))
    mult = Counter(key(p, q) for tri in result for p, q in pairwise(tri + (tri[0],)))
    assert all(n in (1, 2) for n in mult.values())
    return result, mult


def box(hit):
    p, q = hit
    return min(p[0], q[0]), min(p[1], q[1]), max(p[0], q[0]), max(p[1], q[1])


def search(edges):
    return [(e, box(e)) for e in edges]


def intersects(path, db):
    for a, b in pairwise(path):
        found = []
        x, y, r, t = box((a, b))
        for (p, q), (u, v, w, z) in db:
            if x > w or y > z or u > r or v > t:
                continue
            d0, d1 = det(a, b, p), det(a, b, q)
            if sign(d0) * sign(d1) > 0:
                continue
            m0, m1 = det(p, q, a), det(p, q, b)
            if sign(m0) * sign(m1) > 0:
                continue
            assert d0 and d1 and m0 and m1, ("nontransverse", a, b, p, q)
            found.append((F(m0, m0 - m1), (p, q), sign(m1 - m0)))
        found.sort()
        assert all(e[0] < f[0] for e, f in pairwise(found))
        yield from found


def perturb(path, N):
    zoom = F(1, N**50)

    def move(p):
        return p[0] + zoom, p[1] + zoom**2

    ans = [path[0]]
    for p, q in pairwise(path):
        if p == q:
            continue
        if len(ans) == 1 or q == path[-1]:
            ans.append(move(middle(p, q)))
        ans.append(move(q))
    ans[-1] = path[-1]
    return ans


def encode(W, H, d, N, eps, arcs):
    ports = defaultdict(dict)
    subarcs = []
    matching = {}
    for color, u, chain in arcs:
        p, q = chain[0], chain[-1]
        s, t = trunc(p, chain[1], eps), trunc(q, chain[-2], eps)
        assert s not in ports[p] and t not in ports[q]
        ports[p][s] = (color, u)
        ports[q][t] = (color, (-u) % d)
        subarcs.append([s, *chain[1:-1], t])
        matching[s] = t
        matching[t] = s
    faces, mult = triangles(W, H, ports, eps)
    internal = sorted(e for e, v in mult.items() if v == 2)
    tree = search(internal)
    data = Counter()
    for path in subarcs:
        stack = []
        for t, e, k in intersects(perturb(path, N), tree):
            if stack and e == stack[-1]:
                stack.pop()
                stats["normal reductions"] += 1
            else:
                stack.append(e)
        data.update(stack)
    stats["triangles"] += len(faces)
    stats["normal crossings"] += sum(data.values())
    return (dict(ports), [data[e] for e in internal]), matching


def decode(W, H, d, N, eps, code):
    """Internal replay on trusted coordinates. For an input word, use
    transport_codec.loads, which validates all fields and terminal data.
    """
    ports, counts = code
    faces, mult = triangles(W, H, ports, eps)
    internal = sorted(e for e, v in mult.items() if v == 2)
    assert len(counts) == len(internal) and all(
        type(i) == int and 0 <= i <= N**10 for i in counts
    )
    assert sum(counts) <= N**10
    data = defaultdict(list)
    for (p, q), n in zip(internal, counts):
        data[p, q] = [along(p, q, F(i + 1, n + 1)) for i in range(n)]
    lookup = {}
    for ctr, pieces in ports.items():
        for z, (color, u) in pieces.items():
            assert z not in lookup
            hit = []
            for (p, q), copies in mult.items():
                if copies == 1 and p < z < q and det(p, q, z) == 0:
                    hit.append((p, q))
            assert len(hit) == 1 and not data[hit[0]]
            data[hit[0]] = [z]
            lookup[z] = (ctr, color, u)
    points = defaultdict(list)
    for tri in faces:
        sides = []
        for p, q in pairwise(tri + (tri[0],)):
            line = data[key(p, q)]
            sides.append(line if p < q else line[::-1])
        for i in range(3):
            L = sides[i]
            R = sides[(i + 1) % 3]
            M = sides[(i + 2) % 3]
            n, rem = divmod(len(L) + len(R) - len(M), 2)
            assert not rem and 0 <= n <= min(len(L), len(R))
            for k in range(n):
                p, q = L[-1 - k], R[k]
                points[p].append(q)
                points[q].append(p)
    assert all(len(v) == (1 if p in lookup else 2) for p, v in points.items())
    matching = {}
    routed = {}
    settled = set()
    for p, (ctr, color, u) in lookup.items():
        if p in matching:
            continue
        v, w = ctr, p
        path = [v, w]
        while True:
            assert w not in settled
            settled.add(w)
            q = next(j for j in points[w] if j != v)
            path.append(q)
            if q in lookup:
                break
            v, w = w, q
        assert q not in settled
        settled.add(q)
        last, c, t = lookup[q]
        assert color == c and (u + t) % d == 0
        path.append(last)
        matching[p] = q
        matching[q] = p
        for r, s in pairwise(path):
            e = key(r, s)
            assert e not in routed
            routed[e] = (color, (u if r < s else -u) % d)
    assert set(points) == settled
    return routed, matching


def word(path, db, M, d, N):
    seq = []
    for _, e, delta in intersects(perturb(path, N), db):
        c, u = M[e]
        u *= delta
        if seq and seq[-1][0] == c:
            u += seq.pop()[1]
        if u % d:
            seq.append((c, u % d))
    return tuple(seq)
