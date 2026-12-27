"""Corner assignments for a simple triangulated sphere with a fixed turn.

Sites are numbered 0,...,n-1. Faces are oriented triples. The distinguished
face is (x,y,z), up to either order, with marked sides xy and yz.
"""

from collections import Counter
from itertools import combinations, pairwise

if not __debug__:
    raise SystemExit("enable assertions")


def pairs(a):
    return pairwise(a + a[:1])


def components(vertices, links):
    """Partition by the given undirected links, with the least site as name."""
    part = {k: k for k in vertices}
    for x, y in links:
        a, b = sorted((part[x], part[y]))
        if a != b:
            part = {i: a if c == b else c for i, c in part.items()}
    return part


def injection(domains):
    """Find distinct representatives by alternating paths."""
    match = {}

    def aug(i, seen):
        for s in domains[i]:
            if s in seen:
                continue
            seen.add(s)
            if s not in match or aug(match[s], seen):
                match[s] = i
                return True
        return False

    for i in domains:
        if not aug(i, set()):
            return None
    return {i: s for s, i in match.items()}


class Sphere:
    def __init__(self, faces, rim):
        self.T = T = list(map(tuple, faces))
        self.A = A = list(range(len(T)))
        self.V = V = sorted(set().union(*map(set, T)))
        assert V == list(range(len(V))) and len(T) == 2 * len(V) - 4
        self.rim = x, y, z = tuple(rim)
        self.owner = O = {e: i for i, t in enumerate(T) for e in pairs(t)}
        assert len(O) == 3 * len(T)
        self.D = D = [[O[v, u] for u, v in pairs(t)] for t in T]
        self.side = {
            (i, j): frozenset(T[i]).intersection(T[j]) for i in A for j in D[i]
        }
        assert all(len(v) == 2 for v in self.side.values())
        self.F, self.G = sorted((O[x, z], O[z, x]), key=lambda t: y not in T[t])
        assert y in T[self.F]
        self.left = [t for t in A if t not in (self.F, self.G)]
        self.sites = [v for v in V if v not in rim]
        self.ring = {}
        for v in V:
            r = [i for i in A if v in T[i]]
            order = [r[0]]
            while len(order) < len(r):
                t = T[order[-1]]
                order.append(O[v, t[t.index(v) - 1]])
            assert sorted(order) == r
            self.ring[v] = order

    def menu(self, v):
        """Options have the form (consumed pair, skipped face or None)."""
        r = self.ring[v]
        for k, i in enumerate(r):
            for j, gap in ((r[k - 1], None), (r[k - 2], r[k - 1])):
                if i in self.left and j in self.left:
                    yield (tuple(sorted((i, j))), gap)

    def labels(self, v, allowed):
        """None means that the local component test fails."""
        r = [i for i in self.ring[v] if i in self.left]
        valid = {a for a, t in self.menu(v) if t is None or (v, t) in allowed}
        keys = components(
            r, [(i, j) for i, j in combinations(sorted(r), 2) if (i, j) not in valid]
        )
        for i, j in pairs(self.ring[v]):
            if i in keys and j in keys and keys[i] == keys[j]:
                return None
        return keys

    def protected(self, v, t, u, allowed):
        """A flip from t to u can be reserved for a gap at corner v."""
        edge = self.side[t, u]
        if v in edge:
            return all((w, u) not in allowed for w in self.T[u] if w not in edge)
        return all((w, u) not in allowed for w in self.T[u])

    def license(self, legal):
        """Search inclusion-minimal choices at each site. Exponential in general."""

        def ok(S):
            return all(any(self.protected(v, t, u, S) for u in legal[t]) for v, t in S)

        menus = {}
        for v in self.sites:
            possible = sorted(
                {(v, t) for _, t in self.menu(v) if t is not None and legal[t]}
            )
            opts = []
            for k in range(len(possible) + 1):
                for subset in combinations(possible, k):
                    S = frozenset(subset)
                    if not any(X <= S for X in opts) and self.labels(v, S) is not None:
                        opts.append(S)
            menus[v] = opts
        order = sorted(self.sites, key=lambda v: len(menus[v]))

        def recur(k, S):
            if k == len(order):
                return S
            for opt in menus[order[k]]:
                if ok(S | opt):
                    result = recur(k + 1, S | opt)
                    if result is not None:
                        return result
            return None

        return recur(0, frozenset())

    def match(self, S):
        """Apply the matching theorem, then remove mutual skips."""
        labels = {v: self.labels(v, S) for v in self.sites}
        choices = {
            t: [(v, b[t]) for v, b in labels.items() if t in b] for t in self.left
        }
        for v, b in labels.items():
            tags = sorted(set(b.values()))
            assert len(tags) >= 2
            for j in range(len(tags) - 2):
                choices[v, j] = [(v, c) for c in tags]
        m = injection(choices)
        assert m is not None
        result = {}
        for v in self.sites:
            a = tuple(t for t in self.left if m[t][0] == v)
            result[v] = next(
                (s, t) for s, t in self.menu(v) if s == a and (t is None or (v, t) in S)
            )
        return self.normalize(result)

    def normalize(self, choices):
        """Reduce mutual gaps. Return the assignment including z."""
        ans = {**choices, self.rim[2]: (tuple(sorted((self.F, self.G))), None)}
        while True:
            owner = {i: v for v, (a, _) in ans.items() for i in a}
            assert sorted(owner) == self.A and len(ans) * 2 == len(self.T)
            for v, (a, t) in ans.items():
                if t is None:
                    continue
                w = owner[t]
                b, u = ans[w]
                if u not in a:
                    continue
                for c, f, new, old in ((v, a, t, u), (w, b, u, t)):
                    (j,) = set(f) - {old}
                    ans[c] = (tuple(sorted((j, new))), None)
                    assert ans[c] in self.menu(c)
                break
            else:
                return ans

    def color(self, ans):
        """Recover the bipolar orientation and its two vertex classes."""
        x, y, z = self.rim
        owner = {i: v for v, (a, _) in ans.items() for i in a}
        outgoing = {}
        stack = [(x, y, True)]
        while stack:
            v, w, b = stack.pop()
            if (v, w) in outgoing:
                assert outgoing[v, w] == b
                continue
            a = w
            for _ in self.ring[v]:
                outgoing[v, a] = b
                stack.append((a, v, not b))
                i = self.owner[v, a]
                (a,) = set(self.T[i]) - {v, a}
                b ^= owner[i] == v
            assert a == w and b == outgoing[v, w]
        assert len(outgoing) == len(self.owner)
        assert all(not b for (v, a), b in outgoing.items() if v == y)
        red = {x}
        for v, ((a, b), gap) in ans.items():
            if gap is None:
                (w,) = self.side[a, b] - {v}
            else:
                (w,) = self.side[a, gap] - {v}
            if not outgoing[v, w]:
                red.add(v)
        assert z in red and y not in red
        assert all(a not in red or v in red for (v, a), b in outgoing.items() if b)
        assert self.omitted(red) == frozenset(
            t for _, t in ans.values() if t is not None
        )
        return frozenset(red)

    def omitted(self, red):
        return frozenset(i for i, t in enumerate(self.T) if len(set(t) & red) in (0, 3))

    def cycle(self, red):
        """Read the dual cycle, starting at F and crossing xy first."""
        x, y, _ = self.rim
        i = self.F
        (j,) = [j for j in self.D[i] if self.side[i, j] == {x, y}]
        order = [i]
        while j != self.F:
            assert j not in order
            order.append(j)
            (k,) = [a for a in self.D[j] if a != i and len(self.side[j, a] & red) == 1]
            i, j = j, k
        assert len(order) + len(self.omitted(red)) == len(self.A)
        return order

    def assignments(self):
        """All reduced angular assignments, for the counting check."""
        check = {v: list(self.menu(v)) for v in self.sites}

        def recur(taken, done):
            if len(done) == len(self.sites):
                ans = self.normalize(done)
                if all(ans[v] == a for v, a in done.items()):
                    yield ans
                return
            branches = [
                (v, [(a, t) for a, t in opts if not taken.intersection(a)])
                for v, opts in check.items()
                if v not in done
            ]
            v, moves = min(branches, key=lambda p: len(p[1]))
            for a, t in moves:
                yield from recur(taken.union(a), {**done, v: (a, t)})

        yield from recur(set(), {})

    def cuts(self):
        """Generate all marked simple dual cycles by their two connected sides."""
        x, _, z = self.rim
        for k in range(len(self.sites) + 1):
            for s in combinations(self.sites, k):
                red = frozenset((x, z, *s))
                edges = [
                    (u, v) for u, v in self.owner if u < v and (u in red) == (v in red)
                ]
                if len(set(components(self.V, edges).values())) == 2:
                    yield red

    def multiplicity(self, red):
        """Take connected clusters of monochromatic triangles."""
        holes = self.omitted(red)
        if any(holes.issuperset(self.ring[v]) for v in self.V):
            return 0
        group = components(
            holes, [(i, j) for i in holes for j in self.D[i] if j in holes]
        )
        x, y, _ = self.rim
        distance = {x: 0, y: 0}
        queue = [x, y]
        for v in queue:
            for u in self.V:
                if (
                    (u, v) in self.owner
                    and (u in red) == (v in red)
                    and u not in distance
                ):
                    distance[u] = distance[v] + 1
                    queue.append(u)
        total = 1
        for name in set(group.values()):
            t = [i for i in holes if group[i] == name]
            if self.G in t:
                continue
            sites = set().union(*(set(self.T[i]) for i in t))
            m = min(distance[v] for v in sites)
            (parent,) = [v for v in sites if distance[v] == m]
            total *= (
                len(
                    {
                        w
                        for w in sites
                        if any(w in self.T[i] and parent in self.T[i] for i in t)
                    }
                )
                - 1
            )
        return total

    def compare(self):
        expected = Counter({r: self.multiplicity(r) for r in self.cuts()})
        found = Counter(self.color(a) for a in self.assignments())
        assert found == expected
        return len(expected), len(found), sum(found.values())
