"""Reproduce the incidence calculation in the two-exception paper.

Each input sphere is a list of consistently oriented triples. Vertex labels
are consecutive from zero. No planar drawing or numerical tolerance is used.
"""

from collections import Counter, defaultdict
from itertools import pairwise

if not __debug__:
    raise SystemExit("enable assertions")


def edge(a, b):
    return tuple(sorted((a, b)))


def rim(r):
    return pairwise(r + r[:1])


def choices(domains, partial=None):
    """All injective representatives, branching on a smallest domain."""
    if partial is None:
        partial = {}
    if len(partial) == len(domains):
        yield dict(partial)
        return
    used = set(partial.values())
    keys = set(domains) - set(partial)
    _, t = min((len(set(domains[t]) - used), t) for t in keys)
    for v in sorted(set(domains[t]) - used):
        partial[t] = v
        yield from choices(domains, partial)
        del partial[t]


def cycles(arcs):
    """List the directed cycles in a partial function.

    Values store the head followed by the sign and the black face index.
    """
    seen = set()
    for start in arcs:
        path = []
        u = start
        while u in arcs and u not in seen:
            path.append(u)
            seen.add(u)
            u = arcs[u][0]
        if u in path:
            yield path[path.index(u) :]


def side_links(faces):
    owner = {p: i for i, t in enumerate(faces) for p in rim(t)}
    assert len(owner) == 3 * len(faces)
    labels = set().union(*map(set, faces))
    assert len(labels) * 2 == len(faces) + 4
    assert len({tuple(sorted(t)) for t in faces}) == len(faces)
    assert all((j, i) in owner for i, j in owner)
    for i in labels:
        succ = {}
        for t in faces:
            if i in t:
                k = t.index(i)
                succ[t[k - 2]] = t[k - 1]
        a = next(iter(succ))
        z = set()
        while a not in z:
            z.add(a)
            a = succ[a]
        assert z == set(succ)
    return owner


class Instance:
    def __init__(self, faces, e, f):
        self.faces = faces
        self.e, self.f = e, f
        self.owner = o = side_links(faces)
        x, y = f
        self.roots = set(f)
        self.top, self.bottom = o[x, y], o[y, x]
        (a,) = set(faces[self.top]) - self.roots
        (b,) = set(faces[self.bottom]) - self.roots
        self.tips = {a, b}
        assert a != b
        self.ring = [x, a, y, b]
        self.links = [edge(*p) for p in rim(self.ring)]
        self.dual = [[o[j, i] for i, j in rim(t)] for t in faces]
        color = {self.top: 0}
        queue = [self.top]
        for t in queue:
            for u, v in rim(faces[t]):
                j = o[v, u]
                c = color[t] ^ int(edge(u, v) not in (e, f))
                if j not in color:
                    color[j] = c
                    queue.append(j)
                assert color[j] == c
        assert len(color) == len(faces) and color[o[e]] == 1
        self.B = {t for t in queue if color[t]}
        self.W = set(queue) - self.B
        self.k = len(self.B)
        assert self.k == len(self.W)
        self.available = {t: set(faces[t]) - self.roots for t in self.B}
        assert min(map(len, self.available.values())) == 2
        self.pin = {}
        for i, (u, v) in enumerate(rim(self.ring)):
            (tip,) = {u, v} & self.tips
            self.pin[i] = (o[u, v], tip)
        self.spokes = {}
        for t in self.B:

            def neighbor(i, j):
                return -1 if edge(i, j) == e else o[j, i]

            for i, u in enumerate(faces[t]):
                v, z = faces[t][i - 2], faces[t][i - 1]
                self.spokes[t, u] = (neighbor(u, v), neighbor(z, u))
        self.A = self.circulation()

    def circulation(self):
        """Merge the two white triangles at f. The digon is face -1."""
        outer = self.top

        def merge(v):
            return outer if v == self.bottom else v

        dual = defaultdict(list)
        for p, (u, v) in self.spokes.items():
            u, v = merge(u), merge(v)
            dual[u].append((v, p, -1))
            dual[v].append((u, p, 1))
        parent, queue = {}, [outer]
        for u in queue:
            for v, p, sign in dual[u]:
                if v not in queue:
                    queue.append(v)
                    parent[v] = u, p, sign
        assert set(queue) == (self.W - {self.bottom}) | {-1}
        mass = dict.fromkeys(queue, 1)
        A = dict.fromkeys(self.spokes, 0)
        for v in reversed(queue[1:]):
            u, p, sign = parent[v]
            A[p] = mass[v] * sign
            mass[u] += mass[v]
        for v in queue[1:]:
            assert sum(-sign * A[p] for _, p, sign in dual[v]) == 1
        return A

    def diagram(self, r, s):
        arrows, opposite = {}, {}
        for t, u in r.items():
            v = s[t]
            (z,) = set(self.faces[t]) - {u, v}
            delta = 1 if self.owner[u, v] == t else -1
            arrows[u] = v, delta, t
            opposite[u] = z, -delta, t
        assert set(arrows) == set(s.values())
        sign = (-1) ** sum(d < 0 for _, d, _ in arrows.values())
        winding = degree = 0
        tips = {}
        for C in cycles(arrows):
            sign *= -1
            d = sum(arrows[i][1] for i in C)
            assert abs(d) in (2, 3)
            sense = 1 if d < 0 else -1
            area = sum(
                self.A[t, v] - self.A[t, i] for i in C for v, _, t in [arrows[i]]
            )
            assert sense * area > 0
            on = set(C) & self.tips
            for i in on:
                tips[i] = sense
            if abs(d) == 2:
                winding += sense
            elif not on:
                degree += 1
        q = [abs(sum(opposite[x][1] for x in C)) for C in cycles(opposite)]
        assert set(q) <= {2, 3}
        return sign, winding, degree, tips, q

    def construct(self, s, pins):
        """Match each deleted spoke to an incident white triangle.

        In a component with a cycle choose either of the two directions.
        """
        D = {t: set(self.spokes[t, v]) - {-1} for t, v in s.items()}
        assign = next(choices(D))
        assert set(assign.values()) == self.W
        P = dict(assign)
        P.update({j: i for i, j in assign.items()})
        R = [self.top, self.bottom]
        while len(R) < len(self.faces):
            u = R[-1]
            (v,) = set(self.dual[u]) - {P[u], R[-2]}
            assert v not in R
            R.append(v)
        assert R[0] in self.dual[R[-1]] and P[R[-1]] != R[0]
        links = {edge(*(set(self.faces[i]) & set(self.faces[j]))) for i, j in rim(R)}
        assert {self.e, self.f} <= links
        assert links & set(self.links) == {
            v for i, v in enumerate(self.links) if i not in pins
        }
        return R

    def replay(self):
        groups = defaultdict(list)
        self.excluded_groups = 0
        a, b = self.ring[1], self.ring[3]
        for s in choices(self.available):
            pins = tuple(i for i, (t, v) in self.pin.items() if s[t] == v)
            for r in choices({t: L - {s[t]} for t, L in self.available.items()}):
                assert len(pins) == 2
                sign, w, m, tips, q = self.diagram(r, s)
                same = tips[a] == tips[b]
                assert same == (pins[1] - pins[0] == 2)
                # Reflect, if needed, so the first tip is counterclockwise.
                # Reflection reverses the sign of each of the k arrows.
                # Negate the circulation too when the map is reflected.
                groups[pins].append(
                    (m, sign * tips[a] ** self.k, w * tips[a], q, s, tips[a])
                )
        assert {(0, 2), (1, 3)} <= set(groups)
        assert ((0, 3) in groups) == ((1, 2) in groups)
        for pins, rows in sorted(groups.items()):
            minimum = min(t[0] for t in rows)
            same = pins[1] - pins[0] == 2
            even = (self.k + minimum) % 2 == 0
            grouped = defaultdict(lambda: [0] * (self.k + 1))
            excluded = set()
            counts = Counter()
            witness = None
            for _, sign, w, q, s, plane in rows:
                g = 2 * w - 1 if same and even else -w if not same and not even else 1
                poly = [1] + [0] * self.k
                for t, v in s.items():
                    for i in range(self.k, 0, -1):
                        poly[i] += plane * self.A[t, v] * poly[i - 1]
                key = tuple(sorted(s.items()))
                for i, value in enumerate(poly):
                    grouped[key][i] += sign * g * value
                if q == [] or q == [2]:
                    counts[len(q)] += 1
                    Z = self.construct(s, pins)
                    if witness is None or not q:
                        witness = Z
                else:
                    excluded.add(key)
            # Test the entire polynomial for each excluded second state.
            for key in excluded:
                assert not any(grouped[key])
            self.excluded_groups += len(excluded)
            total = [sum(column) for column in zip(*grouped.values())]
            assert not any(total[:minimum])
            coefficient = total[minimum]
            assert (
                witness and coefficient * (-1) ** ((self.k + minimum + 1) // 2) > 0
            ), (self.faces, self.e, self.f, pins, coefficient, minimum)
            used = tuple(sorted({0, 1, 2, 3} - set(pins)))
            yield used, (len(rows), minimum, coefficient, counts[0], counts[1]), witness


CASES = [
    ("tetra", "012 023 031 132", (2, 3), (0, 1)),
    ("eight", "012 023 034 041 145 156 162 267 273 374 475 576", (4, 7), (1, 2)),
    (
        "ten",
        "012 023 034 041 145 156 162 267 278 283 385 354 589 596 697 798",
        (1, 6),
        (3, 8),
    ),
]


def examples():
    for title, code, e, f in CASES:
        faces = [tuple(map(int, s)) for s in code.split()]
        yield title, Instance(faces, e, f)


if __name__ == "__main__":
    for name, G in examples():
        print(name, G.ring, "f", G.f, "e", G.e)
        for used, data, witness in G.replay():
            print(" ", used, data, witness)
