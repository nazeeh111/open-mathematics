"""Construct one spanning circuit across a cylindrical hexagonal strip.

A matching is a tuple giving the mate of each contact index. State.x lifts
one revolution to a strictly increasing tuple of integers. The output lists
OMITTED horizontal edges in each layer as pairs (W index, B index).
Use Python 3.10+ and assertions. Only the standard library is needed.
"""

from dataclasses import dataclass


def rotate(p, step):
    n = len(p)
    return tuple((p[(i-step) % n]+step) % n for i in range(n))


def alternating(p):
    return all((i-j) % 2 for i, j in enumerate(p))


def switch(p, i):
    j = (i+1) % len(p)
    a, b = p[i], p[j]
    assert a != j
    q = list(p)
    q[i], q[j], q[a], q[b] = j, i, b, a
    return tuple(q)


def loops(p, q):
    """Components and their two color classes along the circuits."""
    ids = [-1] * len(p)
    color = [-1] * len(p)
    count = 0
    for j in range(len(p)):
        if ids[j] >= 0:
            continue
        i = j
        while ids[i] < 0:
            ids[i] = ids[p[i]] = count
            color[i], color[p[i]] = 0, 1
            i = q[p[i]]
        assert i == j
        count += 1
    return count, ids, color


@dataclass(frozen=True)
class State:
    x: tuple
    p: tuple

    def validate(self, m):
        n = len(self.x)
        assert n % 2 == 0 and 4 <= n < m
        assert len(self.p) == n and all(0 <= j < n for j in self.p)
        assert all(i != j and self.p[j] == i for i, j in enumerate(self.p))
        assert all(g >= 0 for g in self.gaps(m))

    def gaps(self, m):
        return tuple(y-x-1 for x, y in
                     zip(self.x, self.x[1:] + (self.x[0]+m,)))

    def reindex(self, m, t):
        n = len(self.x)
        x = tuple(self.x[i % n] + (i//n)*m for i in range(t, t+n))
        return State(x, rotate(self.p, -t))

    def reverse(self, m):
        n = len(self.x)
        x = (-self.x[0],) + tuple(m-j for j in self.x[:0:-1])
        return State(x, tuple(-self.p[-i] % n for i in range(n)))

    def sign(self):
        assert alternating(self.p)
        a = self.p[::2]
        inv = sum(x > y for i, x in enumerate(a) for y in a[i+1:])
        return (-1)**((sum(self.x)+inv) % 2)


def admissible(m, start, end, length):
    k = len(start.x)//2
    if (m-k) % 2 == 0 or not (alternating(start.p) and alternating(end.p)):
        return True
    return end.sign() == (-1)**(((length+1)*(k-1)) % 2) * start.sign()


def reverse_trace(m, trace):
    return [tuple((-b % m, -w % m) for w, b in block)
            for block in reversed(trace)]


def transition(p, bits):
    """Apply the four local rules. Number the old ends i and the new n+i."""
    n = len(p)
    nbr = [[] for _ in range(2*n)]
    for i in range(n):
        j = (i+1) % n
        u = i + n*bits[i]
        v = j + n*(1-bits[j])
        nbr[u].append(v)
        nbr[v].append(u)
        nbr[i].append(p[i])
    out = [-1] * n
    seen = set()
    for i in range(n):
        if out[i] >= 0:
            continue
        last, u = n+i, nbr[n+i][0]
        while u < n:
            assert u not in seen
            seen.add(u)
            a, b = nbr[u]
            last, u = u, a if b == last else b
        assert i != u-n and out[u-n] < 0
        out[i], out[u-n] = u-n, i
    assert len(seen) == n
    return tuple(out)


class Plan:
    """Layers added in one direction, keeping the lifted positions."""

    def __init__(self, m, start):
        start.validate(m)
        self.m = m
        self.n = len(start.x)
        self.s = start
        self.trace = []
        self.left = set()   # reservations whose contact is now on the left

    def add(self, bits):
        old = self.s
        y = tuple(x+b-1 for x, b in zip(old.x, bits))
        self.s = State(y, transition(old.p, bits))
        self.s.validate(self.m)
        self.trace.append(tuple((x % self.m, z % self.m)
                                for x, z in zip(old.x, y)))

    def uniform(self, bit, times=1):
        assert times >= 0
        for _ in range(times):
            self.add((bit,)*self.n)

    def align(self, goal, preserve=False):
        """Transfer one vacancy at a time into its required gap."""
        assert len(goal) == self.n and sum(goal) == self.m-self.n
        while self.s.gaps(self.m) != tuple(goal):
            g = self.s.gaps(self.m)
            i = next(i for i in range(self.n) if g[i] < goal[i])
            j = next(j for j in range(self.n) if g[j] > goal[j])
            avoid = set()
            if preserve:
                assert self.n >= 6 and not alternating(self.s.p)
                a = next(t for t, u in enumerate(self.s.p) if (t-u) % 2 == 0)
                avoid = {a, self.s.p[a]}
            nxt = (i+1) % self.n
            steps = 0
            while self.s.p[i] == nxt or avoid.intersection((i, nxt)):
                self.uniform(1)
                avoid = {(t-1) % self.n for t in avoid}
                steps += 1
                assert steps <= (9 if preserve else 1)
            self.add(tuple(int(0 < (t-i) % self.n <= (j-i) % self.n)
                           for t in range(self.n)))
            assert not preserve or not alternating(self.s.p)

    def exchanges(self, positions):
        chosen = set(positions)
        if not chosen:
            return
        assert all((i+1) % self.n not in chosen for i in chosen)
        right = chosen-self.left
        left = chosen & self.left
        expect = self.s.p
        for i in sorted(chosen):
            expect = switch(expect, i)
        self.add(tuple(int(i not in right) for i in range(self.n)))
        self.add(tuple(int(i in left) for i in range(self.n)))
        self.left ^= chosen
        assert self.s.p == expect


def indexed_output(m, start, end, length, t):
    y = end.reindex(m, t)
    if alternating(start.p) and alternating(end.p):
        expected = (-1)**(((length+1)*(len(start.p)//2-1)) % 2)*start.sign()
        if y.sign() != expected:
            y = end.reindex(m, t-1)
        assert y.sign() == expected
    return y


def sequential(m, start, end, length):
    """Scan all neighboring contact pairs with one vacancy."""
    n = len(start.x)
    k = n//2
    end = indexed_output(m, start, end, length, 0)
    a = Plan(m, start)
    a.align(end.gaps(m))
    ell = length-len(a.trace)
    z0 = 3*k-1
    z = z0 + (a.s.x[0]-end.x[0]-z0) % m
    q = rotate(end.p, ell-2*z)
    j = next(i for i in range(n) if a.s.gaps(m)[i-1])
    c = loops(a.s.p, q)[0]
    neutral = c % 2 == 0
    if neutral:
        assert not alternating(q)
    s = 0
    for t in range(n):
        _, component, color = loops(a.s.p, rotate(q, t))
        u = (j+1) % n
        if component[j] != component[u]:
            a.exchanges([j])
            s += 1
        elif neutral and color[j] == color[u]:
            a.exchanges([j])
            neutral = False
            s += 1
        if t+1 < n:
            a.uniform(0)
    assert not neutral and not a.left and s <= k
    a.uniform(0, z-(n-1)-s)
    a.uniform(1, ell-z-s)
    assert loops(a.s.p, end.p)[0] == 1
    assert (a.s.x[0]-end.x[0]) % m == 0
    return a.trace


def two_switches(p, q, i):
    """Keep a single circuit by ordering switches i and i+1."""
    j = (i+1) % len(p)
    for a, b in ((i, j), (j, i)):
        if p[a] == (a+1) % len(p):
            continue
        result = switch(switch(p, a), b)
        if loops(result, q)[0] == 1:
            return a == i, result
    raise AssertionError("no order kept the circuit connected")


def spacing(k, h):
    count = min(k, h) if k >= 3 else 1
    return count, (2*k + count-1)//count


def parallel_limit(k, h):
    _, gap = spacing(k, h)
    return 14*gap + 26*h + 18


def merge(a, q, reservations, gap):
    """Sweep the reservations. The reference order has no net rotation."""
    n = len(q)
    for step in range(gap):
        p = rotate(a.s.p, -step)
        chosen = []
        for j in reservations:
            i = (j-step) % n
            _, ids, _ = loops(p, q)
            if ids[i] != ids[(i+1) % n]:
                p = switch(p, i)
                chosen.append(j)
        a.exchanges(chosen)
        assert a.s.p == rotate(p, step)
        if step+1 < gap:
            a.uniform(0)
    a.uniform(1, gap-1)
    c, _, color = loops(a.s.p, q)
    assert c == 1
    if len(a.left) % 2:
        assert not alternating(q)
        i = next(i for i in range(n) if color[i] == color[(i+1) % n])
        step, j = min(((j-i) % n, j) for j in reservations)
        assert step < gap
        a.uniform(0, step)
        a.exchanges([j])
        a.uniform(1, step)
        assert loops(a.s.p, q)[0] == 1


def repair(a, q, reservations):
    """Pair odd uses along the linear list of reservations."""
    groups = {}
    odd = False
    assert len(a.left) % 2 == 0
    for t, (i, j) in enumerate(zip(reservations, reservations[1:])):
        odd ^= i in a.left
        if odd:
            groups.setdefault((t % 2, j-i), []).append(i)
    assert len(groups) <= 4
    for (_, dist), group in groups.items():
        before, after = [], []
        p = a.s.p
        for i in group:
            first, p = two_switches(p, q, i)
            (before if first else after).append(i)
        a.exchanges(before)
        a.uniform(0, dist-1)
        a.exchanges([i+dist for i in group])
        a.uniform(1, dist-1)
        a.exchanges(after)
        assert a.s.p == p
    assert not a.left and loops(a.s.p, q)[0] == 1


def parallel(m, start, end, length):
    n = len(start.x)
    k, h = n//2, m-n
    count, gap = spacing(k, h)
    budget = 7*gap+8
    ceiling = start.x[0]-budget-12*h
    t = max(i+n*((ceiling-y)//m) for i, y in enumerate(end.x))
    end = indexed_output(m, start, end, length, t)
    assert budget+12*h <= start.x[0]-end.x[0] <= budget+14*h+2
    a = Plan(m, start)
    b = Plan(m, end.reverse(m))
    if k == 2:
        target = end.gaps(m)
        reservations = [next(i for i in range(n) if target[i-1])]
    else:
        reservations = [i*n//count for i in range(count)]
        target = [0]*n
        for i in reservations:
            target[i-1] = 1
        target[0] += h-count
    a.align(target)
    b.align(target[::-1], preserve=not alternating(end.p))
    far = b.s.reverse(m)
    assert a.s.gaps(m) == far.gaps(m)
    prefix = len(a.trace)
    ell = length-prefix-len(b.trace)
    z = a.s.x[0]-far.x[0]
    assert min(z, ell-z) >= budget
    q = rotate(far.p, ell-2*z)
    merge(a, q, reservations, gap)
    repair(a, q, reservations)
    cost, parity = divmod(len(a.trace)-prefix, 2)
    assert not parity and cost <= budget
    a.uniform(0, z-cost)
    a.uniform(1, ell-z-cost)
    assert a.s.x == far.x and loops(a.s.p, far.p)[0] == 1
    return a.trace + reverse_trace(m, b.trace)


def close(m, start, end, length, method=None):
    start.validate(m)
    end.validate(m)
    assert len(start.x) == len(end.x)
    if not admissible(m, start, end, length):
        raise ValueError("the contact signs exclude this length")
    if alternating(end.p) and not alternating(start.p):
        trace = close(m, end.reverse(m), start.reverse(m), length, method)
        return reverse_trace(m, trace)
    k, h = len(start.x)//2, m-len(start.x)
    if method is None:
        method = "sequential" if length >= 3*m else "parallel"
    if method == "sequential" and length >= 3*m:
        trace = sequential(m, start, end, length)
    elif method == "parallel" and length >= parallel_limit(k, h):
        trace = parallel(m, start, end, length)
    else:
        raise ValueError("outside the guaranteed length range of this method")
    assert len(trace) == length
    return trace
