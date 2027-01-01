"""Independent checks of the small cases at a pentagonal opening.

Produce ordinary triangle routes by vertex coloring. Only the exposed
strips use this search. At a three-triangle terminal the whole square
is one matching table, without any assumption on its interior.
"""

from collections import defaultdict
from itertools import combinations, product


def words(rim):
    if not rim:
        return {""}
    out = words(rim[1:])
    for j in range(1, len(rim)):
        for a, b in product(words(rim[1:j]), words(rim[j + 1 :])):
            s = rim[0] + rim[j] + a + b
            out.add("".join(sorted(s[k : k + 2] for k in range(0, len(s), 2))))
    return out


def basis(n):
    return sorted(words("0123456"[:n]))


def normalized(pairs):
    return "".join(sorted("".join(sorted((str(a), str(b)))) for a, b in pairs))


def trace(pairs, ports):
    """Record exterior pairings, rejecting closed components."""
    nbr = defaultdict(list)
    for u, v in pairs:
        nbr[u].append(v)
        nbr[v].append(u)
    rem = set(nbr)
    out = []
    while rem:
        stack = [rem.pop()]
        leaves = []
        while stack:
            u = stack.pop()
            if u in ports:
                if len(nbr[u]) != 1:
                    return
                leaves.append(ports.index(u))
            elif len(nbr[u]) != 2:
                return
            for v in nbr[u]:
                if v in rem:
                    rem.remove(v)
                    stack.append(v)
        if len(leaves) != 2:
            return
        out.append(leaves)
    return normalized(out)


def terminal(square):
    F = set(basis(5)[1:])
    Q = basis(4)[1:]
    T = basis(3)[1:]
    outer = ["a", "y", "z", "b", "c"]
    # The central old point sees all vertices except a or b.
    # Spokes have the outer point's label, rim sides its index.
    hidden = outer.index(square)
    faces = []
    for j, u in enumerate(outer):
        if j == hidden:
            continue
        k = (j + 1) % 5
        if k == hidden:
            faces.append(([u, j, k, outer[(j + 2) % 5]], Q))
        else:
            faces.append(([u, j, outer[k]], T))
    success = set()
    for moves in product(*(piece for _, piece in faces)):
        pairs = []
        for w, (labels, _) in zip(moves, faces):
            for r in range(0, len(w), 2):
                pairs.append((labels[int(w[r])], labels[int(w[r + 1])]))
        result = trace(pairs, list(range(5)))
        if result:
            success.add(result)
    assert success <= F
    return sorted(F - success)


def permitted():
    single = sorted(w for w in basis(5) if len(w) == 2)

    def legal(loss):
        for i in range(5):
            order = [j for j in range(5) if j != i]
            for u, v in zip(order, order[1:] + order[:1]):
                if all(normalized([(i, j)]) in loss for j in (u, v)):
                    return False
        return True

    ok = [
        frozenset(w for b, w in zip(m, single) if b)
        for m in product(range(2), repeat=10)
    ]
    ok = [m for m in ok if legal(m)]
    largest = [s for s in ok if not any(s < t for t in ok)]
    assert len(ok) == 51 and len(largest) == 15 and all(len(s) == 3 for s in largest)
    print(
        "Sufficient tables, minimal tables, maximal omissions", len(ok), len(largest), 3
    )
    return largest


def edge(a, b):
    return tuple(sorted([a, b]))


class Small:
    def __init__(self, n, bridge):
        g = [f"g{j}" for j in range(n)]
        r = [f"r{j}" for j in range(n + 1)]
        self.vertices = g + r + ["x"] + (["h"] if bridge else [])
        self.rim = [g[0], r[0], "h" if bridge else "x", r[-1], *g[:0:-1]]
        self.ports = [edge(a, b) for a, b in zip(self.rim, self.rim[1:] + self.rim[:1])]
        self.faces = []
        for j in range(n):
            self.faces.extend([(r[j], r[j + 1], p) for p in (g[j], "x")])
            if j:
                self.faces.append((r[j], g[j - 1], g[j]))
        if bridge:
            for q in [r[0], r[-1]]:
                self.faces.append(("x", "h", q))
        self.index()

    def index(self):
        sides = defaultdict(set)
        self.rings = []
        for j, f in enumerate(self.faces):
            t = [edge(u, v) for u, v in combinations(f, 2)]
            self.rings.append(t)
            for e in t:
                sides[e].add(j)
        assert all(len(v) == (1 if e in self.ports else 2) for e, v in sides.items())
        assert len(self.vertices) + len(self.faces) == len(sides) + 1
        self.tested = {e: s for e, s in sides.items() if len(s) == 2}
        self.sides = sides
        self.capacity = {
            v: sum(v in s for s in sides) - 3
            for v in self.vertices
            if v not in self.rim
        }
        assert all(c >= 2 for c in self.capacity.values())

    def options(self, limit):
        opts = defaultdict(set)
        for tail in product(range(2), repeat=len(self.vertices) - 1):
            color = dict(zip(self.vertices, (0,) + tail))
            paths = []
            skip = set()
            for j, f in enumerate(self.rings):
                p = [(a, b) for a, b in f if color[a] != color[b]]
                if p:
                    assert len(p) == 2
                    paths.append(p)
                else:
                    skip.add(j)
            if len(skip) > limit or any(t <= skip for t in self.tested.values()):
                continue
            w = trace(paths, self.ports)
            if w:
                opts[w].add(frozenset(skip))
        for w in opts:
            opts[w] = {s for s in opts[w] if not any(t < s for t in opts[w])}
        return opts

    def legal(self, blocked):
        # List all possible sets of incoming edges at each site.
        # The two endpoints must agree on the direction of any edge.
        local = {}
        for v in self.vertices:
            incident = [e for e, t in self.tested.items() if v in e and t & blocked]
            if not incident:
                continue
            lower = len(incident) - self.capacity.get(v, len(incident))
            local[v] = []
            for k in range(max(0, lower), 3):
                for ss in combinations(incident, k):
                    if k == 2 and not self.sides[ss[0]] & self.sides[ss[1]]:
                        continue
                    local[v].append({e: int(v == e[0]) ^ (e in ss) for e in incident})
            if not local[v]:
                return False

        def extend(pending, forced, count):
            if count > len(self.rim) - 3:
                return False
            if not pending:
                return True
            best = None
            for v in pending:
                opts = [
                    row
                    for row in local[v]
                    if all(forced.get(e, a) == a for e, a in row.items())
                ]
                if not opts:
                    return False
                if best is None or len(opts) < len(best[1]):
                    best = v, opts
            v, opts = best
            for row in opts:
                used = v in self.rim and any(
                    bool(a) ^ (v == e[0]) for e, a in row.items()
                )
                if extend(pending - {v}, forced | row, count + int(used)):
                    return True
            return False

        return extend(set(local), {}, 0)

    def families(self):
        options = self.options(2)
        words = basis(len(self.rim))
        assert set(options) <= set(words)
        out = set()
        # Try every blocked set, including subsets not needed by a
        # minimal hitting-set search. Add a mask only if its required
        # simultaneous orientations really pass the finite conditions.
        for bits in product(range(2), repeat=len(self.faces)):
            d = frozenset(i for i, b in enumerate(bits) if b)
            if not self.legal(d):
                continue
            table = sum(
                1 << j
                for j, w in enumerate(words[1:], 1)
                if any(not s & d for s in options[w])
            )
            out.add(table)
        return sorted(m for m in out if not any(t != m and t & m == t for t in out))


class RingOfFive(Small):
    """When all sectors are J, every red vertex carries a flag."""

    def __init__(self):
        g = [f"g{j}" for j in range(5)]
        r = [f"r{j}" for j in range(5)]
        self.vertices = g + r + ["x"]
        self.rim = g
        self.ports = [edge(g[j - 1], g[j]) for j in range(5)]
        self.faces = []
        for j in range(5):
            self.faces.extend([(r[j - 1], r[j], p) for p in (g[j - 1], "x")])
            self.faces.append((r[j], g[j - 1], g[j]))
        self.index()

    def check_full(self):
        """Test every blocked-set hit only as far as the first contradiction."""
        remaining = []

        def obstructed(choices, blocked):
            if not self.legal(blocked):
                return False
            for s in choices:
                if not s & blocked:
                    return any(obstructed(choices, blocked | {u}) for u in s)
            return True

        for cap in range(3):
            options = self.options(cap)
            fails = [w for w in basis(5)[1:] if obstructed(options[w], frozenset())]
            remaining.append(len(fails))
        print(
            "Ring of five, surviving requests with an obstruction at limits 0,1,2",
            *remaining,
        )
        assert remaining == [10, 5, 0]


def check_four_in_ring(four):
    """Fold the seven-contact table into a literal five-sided ring."""
    solvers = []
    values = basis(7)
    F = set(basis(5)[1:])
    doubles = {w for w in F if len(w) == 4}
    # The four consecutive ordinary stations are a single variable disk.
    # The remaining J consists of two triangles and there are two flags.
    pieces = ["pqrkCBA", "tlu", "rqu", "ktD", "lpE"]
    for move in values:
        out = set()
        for triangles in product(basis(3)[1:], repeat=4):
            pairs = [
                (ports[int(w[i])], ports[int(w[i + 1])])
                for w, ports in zip((move, *triangles), pieces, strict=True)
                for i in range(0, len(w), 2)
            ]
            w = trace(pairs, list("ABCDE"))
            if w:
                assert w in F
                out.add(w)
        solvers.append(out)
    common = F.copy()
    for table in four:
        result = set().union(*(x for i, x in enumerate(solvers) if (table >> i) & 1))
        common &= result
        for v in range(5):
            s = [normalized([(v, j)]) for j in range(5) if j != v]
            assert all(a in result or b in result for a, b in zip(s, s[1:] + s[:1]))
    assert len(common) == 12
    rotations = set()
    for w in common:
        for k in range(5):
            m = [(int(i) + k) % 5 for i in w]
            rotations.add(normalized(list(zip(m[::2], m[1::2], strict=True))))
    assert doubles <= rotations
    print(
        "Four plus one, common requests, doubles after rotation",
        len(common),
        len(rotations & doubles),
    )


def main():
    if not __debug__:
        raise ValueError("Run this verifier with assertions enabled.")
    assert set(terminal("a")) == {"0134", "02", "13", "24"}
    assert set(terminal("b")) == {"02", "03", "1234", "14"}
    RingOfFive().check_full()
    allowed = permitted()
    numbers = basis(5)
    print(
        "Minimal sufficient masks",
        *sorted(
            sum(1 << i for i, w in enumerate(numbers) if i and w not in s)
            for s in allowed
        ),
    )
    for modal in ["a", "b"]:
        print("Corner in the square", modal, "missing", *terminal(modal))
    for n, bridge in [(3, False), (4, False), (3, True)]:
        case = Small(n, bridge)
        out = case.families()
        print(
            "Length",
            n,
            "bridge",
            int(bridge),
            "faces",
            len(case.faces),
            "minima",
            len(out),
        )
        assert len(out) == {(3, False): 11, (4, False): 26, (3, True): 16}[n, bridge]
        print(*out)
        if n == 4:
            check_four_in_ring(out)


if __name__ == "__main__":
    main()
