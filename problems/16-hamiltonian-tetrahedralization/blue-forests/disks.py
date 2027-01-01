"""Construct the actual exposed triangles and test simultaneous blocking."""

from collections import Counter, defaultdict
from itertools import combinations
from tracks import ID, J, P, CUT, bridge, close, multiply, unpack


class Patch:
    """Outer-to-inner list of single-child contexts.

    A positive integer at the end denotes a pure word with that many stations.
    Otherwise the inner piece is known only by its six-port profile.
    """

    def __init__(self, chain, kind="root", hole=None):
        self.chain = chain
        self.hole = hole
        self.r = self.g = 0
        self.faces = []
        self.protected = set()
        self.incomplete = set()
        self.commands = []
        self.build(0, kind)
        if kind == "root":
            self.rim = {"p", "g0", "r0", self.red(), self.green()}
        else:
            side = "h" if kind == "child" else "x0"
            self.rim = {"p", "g0", "r0", side, self.red(), self.green()}
        assert len(self.rim) == (5 if kind == "root" else 6)
        self.prepare()

    def red(self):
        return f"r{self.r}"

    def green(self):
        return f"g{self.g}"

    def triangle(self, a, b, c):
        assert len({a, b, c}) == 3
        self.faces.append((a, b, c))

    def segment(self, x, sequence):
        for step in sequence:
            first = len(self.faces)
            if step == "J":
                y = self.red()
                self.r += 1
                self.triangle(self.green(), y, self.red())
                self.triangle(x, y, self.red())
            else:
                assert step == "P"
                a = self.green()
                self.g += 1
                self.triangle("p", a, self.green())
                self.triangle(self.red(), a, self.green())
            self.commands.append((step, first))

    def build(self, depth, kind):
        rule = self.chain[depth]
        x = f"x{depth}"
        parent = f"x{depth - 1}" if depth else "h"
        left = self.red()
        self.commands.append(("begin", None))
        if isinstance(rule, int):
            assert depth + 1 == len(self.chain) and self.hole is None
            start = len(self.faces)
            self.segment(x, "J" + "PJ" * (rule - 1))
            if rule >= (9 if kind == "strip" else 10):
                self.protected.update(range(start + 14, start + 26))
        else:
            (k, i), (l, j) = rule
            start = len(self.faces)
            self.segment(x, ("JP" * (k - 1) + "J" + "P" * i) if k else "")
            if k >= 6:
                self.protected.update(range(start + 4, start + 16))
            if depth + 1 == len(self.chain):
                assert self.hole is not None
                self.incomplete.update(("p", x, self.red(), self.green()))
                self.r += 1
                self.g += 1
                self.incomplete.update((self.red(), self.green()))
                self.commands.append(("hole", None))
            else:
                self.build(depth + 1, "child")
            self.segment(x, ("P" * j + "J" + "PJ" * (l - 1)) if l else "")
            end = len(self.faces)
            if l >= 6:
                self.protected.update(range(end - 16, end - 4))
        self.commands.append((kind, len(self.faces)))
        if kind == "root":
            self.triangle(x, left, self.red())
        elif kind == "child":
            self.triangle(parent, x, left)
            self.triangle(parent, x, self.red())
        else:
            assert kind == "strip"

    def table(self, omitted=()):
        stack = []
        for name, i in self.commands:
            if name == "begin":
                stack.append(ID)
                continue
            if name in ("J", "P"):
                a, b = "CB" if name == "J" else "TS"
                assert i not in omitted or i + 1 not in omitted
                piece = J if name == "J" else P
                if i in omitted:
                    piece = CUT[a]
                if i + 1 in omitted:
                    piece = CUT[b]
            elif name == "hole":
                piece = self.hole
            else:
                m = stack.pop()
                if name == "root":
                    return close(m, i in omitted)
                if name == "strip":
                    return unpack(m)
                assert name == "child"
                assert i not in omitted or i + 1 not in omitted
                side = "left" if i in omitted else "right" if i + 1 in omitted else ""
                piece = bridge(m, side)
            if not stack:
                return unpack(piece)
            stack[-1] = multiply(stack[-1], piece)
        raise RuntimeError("Incomplete patch")

    def prepare(self):
        incidence = defaultdict(set)
        counts = Counter()
        self.available = sorted(set(range(len(self.faces))) - self.protected)
        for i, f in enumerate(self.faces):
            counts.update(f)
            if i in self.protected:
                self.incomplete.update(f)
            for side in combinations(sorted(f), 2):
                incidence[side].add(i)
        assert max(map(len, incidence.values())) == 2
        self.edges = {e: t for e, t in incidence.items()
                      if len(t) == 2 and not t & self.protected}
        self.adjacent = set(map(frozenset, self.edges.values()))
        self.bound = {u: n - 3 for u, n in counts.items()
                      if u not in self.incomplete | self.rim}
        assert min(self.bound.values(), default=2) >= 2
        self.memo = {}

    def alternatives(self, size, requested=None):
        """Minimal sets of separated omissions supplying each request."""
        if requested is None:
            requested = set()
        out = defaultdict(list)
        for m in range(size + 1):
            for subset in combinations(self.available, m):
                f = frozenset(subset)
                if f in self.adjacent:
                    continue
                for word in self.table(f):
                    if not requested or word in requested:
                        if not any(earlier <= f for earlier in out[word]):
                            out[word].append(f)
        return out

    def possible(self, blocked):
        if blocked not in self.memo:
            edges = [e for e, cells in self.edges.items() if cells & blocked]
            self.memo[blocked] = self.orient(edges)
        return self.memo[blocked]

    def orient(self, edges):
        incoming = defaultdict(list)
        outgoing = Counter()
        boundary_limit = len(self.rim) - 3

        def legal(e, head, tail, nrim):
            if tail in self.bound and outgoing[tail] >= self.bound[tail]:
                return False
            prev = incoming[head]
            if not prev:
                return head not in self.rim or nrim < boundary_limit
            return len(prev) == 1 and bool(self.edges[prev[0]] & self.edges[e])

        def search(todo, nrim):
            if not todo:
                return True
            options = None
            for e in todo:
                choices = [(u, v) for u, v in (e, e[::-1]) if legal(e, u, v, nrim)]
                if not choices:
                    return False
                if options is None or len(choices) < len(options):
                    best, options = e, choices
            remaining = [e for e in todo if e != best]
            for head, tail in options:
                extra = head in self.rim and not incoming[head]
                incoming[head].append(best)
                outgoing[tail] += 1
                if search(remaining, nrim + extra):
                    return True
                outgoing[tail] -= 1
                incoming[head].pop()
            return False

        return search(edges, 0)

    def hits(self, alternatives):
        """Enumerate hits which pass the necessary orientation test."""
        if frozenset() in alternatives:
            return []
        obligatory = frozenset().union(*(a for a in alternatives if len(a) == 1))
        tested = set()
        result = []

        def search(hit):
            if hit in tested:
                return
            tested.add(hit)
            if not self.possible(hit):
                return
            for choice in alternatives:
                if not hit & choice:
                    for f in sorted(choice):
                        search(hit | {f})
                    return
            result.append(hit)

        search(obligatory)
        return result
