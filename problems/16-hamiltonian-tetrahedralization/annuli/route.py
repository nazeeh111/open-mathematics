"""Construct ordered rings of omitted links between two prescribed path covers.

A bit at a contact on side i is 0 for the preceding outer triangle,
1 for the following one. See the paper for the orientation conventions.
Python 3.10+, no third-party packages. The shortest extension is not sought.
"""
from dataclasses import dataclass
from itertools import accumulate


def rotate(pair, d):
    n = len(pair)
    return tuple((pair[(j-d) % n]+d) % n for j in range(n))


def alternating(pair):
    return all((i-j) % 2 for i, j in enumerate(pair))


def word(pair):
    """Return heights after each letter in a linear reading."""
    h, stack = [], []
    for j, b in enumerate(pair):
        if b > j:
            stack.append(j)
        elif not stack or stack.pop() != b:
            raise ValueError("crossing matching")
        h.append(len(stack))
    return h


def mates(n, pairs):
    p = [-1]*n
    for a, b in pairs:
        if a == b or p[a] != -1 or p[b] != -1:
            raise ValueError("repeated end")
        p[a], p[b] = b, a
    if -1 in p:
        raise ValueError("missing end")
    return tuple(p)


@dataclass(frozen=True)
class State:
    m: int
    x: tuple   # positions, starting at an arbitrary contact
    p: tuple   # mate of each contact, by index in x

    def __post_init__(self):
        n = len(self.x)
        if not (type(self.m) is int and self.m >= 3 and
                2 <= n <= self.m and n % 2 == 0 and len(self.p) == n):
            raise ValueError("invalid lengths")
        if not all(type(i) is int and 0 <= i < self.m for i in self.x):
            raise ValueError("side outside ring")
        if sum(self.gaps()) != self.m - n:
            raise ValueError("list contacts in cyclic order, once each")
        for i, j in enumerate(self.p):
            if type(j) is not int or not 0 <= j < n or j == i or self.p[j] != i:
                raise ValueError("invalid matching")

    @classmethod
    def read(cls, m, pairs):
        pairs = tuple(tuple(q) for q in pairs)
        x = sorted(i for p in pairs for i in p)
        index = {i: j for j, i in enumerate(x)}
        return cls(m, tuple(x), mates(len(x), [(index[a], index[b]) for a, b in pairs]))

    def pairs(self):
        return sorted(tuple(sorted((self.x[i], self.x[j])))
                      for i, j in enumerate(self.p) if i < j)

    def gaps(self):
        return [(self.x[(i+1) % len(self.x)]-x-1) % self.m
                for i, x in enumerate(self.x)]

    def reindex(self, j):
        j %= len(self.x)
        return State(self.m, self.x[j:]+self.x[:j], rotate(self.p, -j))

    def chi(self):
        if not alternating(self.p):
            raise ValueError("sign undefined")
        x = list(accumulate((g+1 for g in self.gaps()[:-1]), initial=self.x[0]))
        a = self.p[::2]
        inv = sum(u > v for i, u in enumerate(a) for v in a[i+1:])
        return (-1)**((sum(x) + inv) % 2)


def next_state(s, bits):
    """Read the surviving arcs between successive cuts; reject closed paths."""
    n = len(s.x)
    if len(bits) != n or not set(bits) <= {0, 1}:
        raise ValueError("bad bits")
    x = tuple((u+b-1) % s.m for u, b in zip(s.x, bits))
    link = [None]*(2*n)
    for i in range(n):
        j = (i+1) % n
        a, b = i+n*bits[i], j+n*(1-bits[j])
        link[a], link[b] = b, a
    p, count = [], 0
    for i in range(n):
        a = link[n+i]
        while a < n:
            a = link[s.p[a]]
            count += 1
        p.append(a-n)
    if count != n:
        raise ValueError("closed component")
    return State(s.m, x, tuple(p))


def constant(n, b):
    return (b,)*n


def block(n, i, j):
    """Send one spare from gap j to gap i."""
    return tuple(int(0 < (v-i) % n <= (j-i) % n) for v in range(n))


def surgery(p, i):
    n = len(p)
    j = (i+1) % n
    a, b = p[i], p[j]
    if a == j:
        raise ValueError("joined two mates")
    t = list(p)
    t[a], t[b], t[i], t[j] = b, a, j, i
    return tuple(t)


def threshold(m, k):
    a = min(k, m-2*k)
    if a < 1 or k < 2:
        raise ValueError("use the small or full cases")
    return 40*m + 3*k*((2*k+a-1)//a)


class Prefix:
    def __init__(self, start):
        self.s = start
        self.m, self.n = start.m, len(start.x)
        self.rows = []
        self.k = self.n//2

    def add(self, bits):
        self.s = next_state(self.s, bits)
        self.rows.append(tuple(bits))

    def turn(self, d):
        d = (d+self.k) % self.n - self.k
        for _ in range(abs(d)):
            self.add(constant(self.n, int(d < 0)))

    def translate(self, pos):
        for _ in range((self.s.x[0]-pos) % self.m):
            self.add(constant(self.n, 1))
            self.add(constant(self.n, 0))

    def shuttle(self, seq, shift):
        """Logical surgeries in order, with a given final rotation."""
        assert len(seq) % 2 == 0
        n = self.n
        j = (next(i for i, g in enumerate(self.s.gaps()) if g)+1) % n
        logical, offset = self.s.p, 0
        for step, i in enumerate(seq):
            b = step % 2
            desired = j-b-i
            self.turn(desired-offset)
            self.add(tuple(b if v == j else 1-b for v in range(n)))
            offset = desired + 2*b-1
            logical = surgery(logical, i)
            assert self.s.p == rotate(logical, offset)
        self.turn(shift-offset)
        assert self.s.p == rotate(logical, shift)

    def uncross(self, sign):
        """A same-parity pair lets us create either alternating sign."""
        origin, n = self.s, self.n
        a = next(i for i, j in enumerate(origin.p) if not (i-j) % 2)
        d = (origin.p[a]-a) % n
        seq, p = [], origin.p
        for i in [*range(2, d, 2), *range(d+2, n, 2)]:
            u = (a+i) % n
            if p[u] != (u+1) % n:
                seq.append(u)
                p = surgery(p, u)
        for i in range(d, 2, -2):
            for b in [i-1, i]:
                u = (a+b) % n
                seq.append(u)
                p = surgery(p, u)
        for start in (0, 1):
            q, tail = p, []
            for i in range(2 + len(seq) % 2):
                u = (a+(start+i) % 2) % n
                tail.append(u)
                q = surgery(q, u)
            target = State(self.m, origin.x, q)
            if target.chi() == sign:
                self.shuttle(seq+tail, 0)
                self.translate(origin.x[0])
                assert self.s == target and len(self.rows) % 2 == 0
                return
        raise AssertionError("both signs should be possible")

    def finish(self, end, length):
        n = self.n
        if not alternating(self.s.p):
            self.uncross(end.chi()*(-1)**((length*(self.k-1)) % 2))
        desired = end.gaps()
        for i, want in enumerate(desired):
            while self.s.gaps()[i] < want:
                j = next(v for v, h in enumerate(self.s.gaps()) if h > desired[v])
                if self.s.p[i] == (i+1) % n:
                    self.turn(-1)
                self.add(block(n, i, j))
        t = (length-len(self.rows)) % 2
        p, seq = self.s.p, []
        goal = rotate(end.p, t)
        for i in range(n):
            b = (i+1) % n
            if goal[i] == b and p[i] != b:
                seq.append(i)
                p = surgery(p, i)
        assert p == goal
        self.shuttle(seq, -t)
        self.translate(end.x[0])
        assert self.s == end
        missing = length-len(self.rows)
        if missing < 0:
            raise ValueError("the construction needs more layers")
        assert missing % 2 == 0
        return self.rows + [constant(n, 1)]*missing


class Suffix:
    """Peel layers in reverse. Verify each proposed predecessor forward."""
    def __init__(self, goal):
        self.s = goal
        self.m, self.n = goal.m, len(goal.x)
        self.rows = []
        self.k = self.n//2

    def back(self, bits, p):
        x = tuple((u+1-b) % self.m for u, b in zip(self.s.x, bits))
        before = State(self.m, x, p)
        assert next_state(before, bits) == self.s
        self.s = before
        self.rows.append(bits)

    def turn(self, d):
        d = (d+self.k) % self.n - self.k
        for _ in range(abs(d)):
            self.back(constant(self.n, int(d > 0)), rotate(self.s.p, 1 if d > 0 else -1))

    def move(self, i, j, order):
        # The output ear is at j. The reverse transfer moves a spare from i to j.
        n = self.n
        bits = block(n, i, j)
        assert self.s.p[j] == (j+1) % n
        old = {}
        for v in range(n):
            if v not in (i, (i+1) % n):
                b = (v+1-2*bits[v]) % n
                old[b] = (i+1) % n if v == (i-1) % n else v
        p = [-1]*n
        p[(i-1) % n], p[i] = i, (i-1) % n
        for r, u in old.items():
            p[u] = old[self.s.p[r]]
        self.back(bits, tuple(p))
        # Keep the linear reading and the deletion cursor.
        cursor = order.index(j)
        line = [old[r] for r in order if r in old]
        at = line.index((i+1) % n)
        line[at:at] = [(i-1) % n, i]
        if at < cursor:
            cursor += 2
        assert all((b-a) % n == 1 for a, b in zip(line, line[1:]))
        return line, cursor

    def spaces(self, stations):
        n = self.n
        order, cursor = list(range(n)), 0
        demand = [int((v+1) % n in stations) for v in range(n)]
        for j in range(n):
            g = self.s.gaps()
            if g[j] >= demand[j]:
                continue
            i = next(v for v in range(n) if g[v] > demand[v])
            r = rotate(self.s.p, -order[0])
            if 0 < cursor < n and r[cursor-1] == cursor:
                t = cursor-1
            elif cursor < n and r[cursor] > cursor:
                t = cursor
                while r[t] != t+1:
                    t += 1
            else:
                t = cursor-2
                while r[t] != t+1:
                    t -= 1
            d = j-order[t]
            self.turn(d)
            order = [(x+d) % n for x in order]
            order, cursor = self.move(i, j, order)
        assert len(self.rows) <= 20*self.m

    def lower(self):
        n, k = self.n, self.k
        a = min(k, self.m-n)
        stations = {n*i//a for i in range(a)}
        self.spaces(stations)
        left = set()
        logical, offset = self.s.p, 0
        ticks = 0
        while max(word(logical)) >= 2:
            height = word(logical)
            chosen = {j for j in stations if
                      logical[(j-offset) % n] == (j-offset) % n+1
                      and height[(j-offset) % n] >= 2}
            # Reverse each peak by joining its two ends to its parent.
            q = list(logical)
            for j in sorted(chosen):
                i = (j-offset) % n
                assert q[i] == i+1
                r = next(r for r in range(i-1, -1, -1) if q[r] > i)
                b = q[r]
                q[r], q[i], q[i+1], q[b] = i, r, b, i+1
            prior = rotate(q, offset)
            # At this later time, a right token must just have moved right.
            forward = chosen-left
            backward = chosen & left
            mid = prior
            for j in sorted(backward):
                mid = surgery(mid, j)
            self.back(tuple(int(v in forward) for v in range(n)), rotate(mid, -1))
            self.back(tuple(int(v not in backward) for v in range(n)), prior)
            left ^= chosen
            logical = tuple(q)
            self.turn(1)
            offset += 1
            ticks += 1
        assert ticks <= k*((n+a-1)//a)
        return self.s, list(reversed(self.rows))


def construct(start, end, length, *, try_short=False):
    """Return one tuple of bits per layer, in the order of start.x labels.

    Raises ValueError for an impossible request or one below the uniform
    bound. With try_short=True also try this procedure below the bound.
    A failure at such lengths leaves open whether a shorter route exists.
    """
    if start.m != end.m or len(start.x) != len(end.x):
        raise ValueError("these layers preserve width and number of active sides")
    word(end.p)
    k, m = len(start.x)//2, start.m
    if type(length) is not int or length < 0:
        raise ValueError("invalid length")
    if length < threshold(m, k) and not try_short:
        raise ValueError("length below the sufficient bound")
    if alternating(start.p) and start.chi()*(-1)**((k-1)*length % 2) != end.chi():
        end = end.reindex(1)
        if start.chi()*(-1)**((k-1)*length % 2) != end.chi():
            raise ValueError("incompatible parity")
    mid, rows = Suffix(end).lower()
    return Prefix(start).finish(mid, length-len(rows)) + rows
