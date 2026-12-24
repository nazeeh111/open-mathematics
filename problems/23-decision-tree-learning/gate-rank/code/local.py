"""Exact learner using restrictions on at most four free coordinates.

A partial cube is specified by its free bits and its already fixed ones. A
witness additionally specifies the assignment outside its free coordinates.
Keep temporary witness pins separate from actual tree-path answers.
"""
from dataclasses import dataclass
from functools import cache
from itertools import combinations

from trees import Node, bits, demand, unfold


@dataclass(frozen=True, slots=True)
class Obstruction:
    free: int
    ones: int
    reason: str


class Found(Exception):
    pass


class View:
    """Optional duality reverses all free bits together with the output."""
    def __init__(self, free, ones, ask, reverse=False):
        self.free, self.ones, self.ask, self.reverse = free, ones, ask, reverse

    def value(self, x):
        if self.reverse:
            return 1 - self.ask(self.ones | (self.free ^ x))
        return self.ask(self.ones | x)

    def sub(self, zeros, ones, flip=False):
        demand(not zeros & ones and not (zeros | ones) & ~self.free, 'invalid restriction')
        return View(self.free ^ zeros ^ ones, self.ones | (zeros if self.reverse else ones),
                    self.ask, self.reverse != flip)

    def found(self, reason):
        raise Found(Obstruction(self.free, self.ones, reason))

    def pairs(self, label):
        return [i | j for i, j in combinations(bits(self.free), 2)
                if self.value(i | j if label else self.free ^ (i | j)) == label]

    def center(self, edges, label):
        """Return the common vertex, or expose a triangle or disjoint edges."""
        if len(edges) < 2:
            return 0
        a = edges[0] & -edges[0]
        b = edges[0] ^ a
        no_a = no_b = 0
        for e in edges[1:]:
            if not e & edges[0]:
                keep = e | edges[0]
                break
            if not e & a:
                no_a = e
            if not e & b:
                no_b = e
        else:
            if not no_a or not no_b:
                return b if no_a else a
            keep = no_a | no_b | edges[0]
        rest = self.free ^ keep
        self.sub(rest if label else 0, 0 if label else rest).found('pairs')

    def sparse(self):
        """Input has no one-bit certificate and at most one positive pair."""
        g = self
        while True:
            if g.free.bit_count() <= 4:
                g.found('sparse')
            P, N = g.pairs(1), g.pairs(0)
            demand(len(P) <= 1, 'lost pair bound')
            y = g.center(N, 0)
            outside = g.free
            for e in N:
                outside &= ~e
            if outside:
                g = g.sub(outside & -outside, 0)
                continue
            demand(y != 0, 'missing spanning star')
            if not P:
                g = g.sub(0, y, True)
                continue
            demand(y & P[0], 'positive pair misses the center')
            z = P[0] ^ y
            h = g.sub(z, y)
            small = [i for i in bits(h.free) if not h.value(h.free ^ i)]
            if not small:
                small = h.pairs(0)
            if small:
                g.sub(0, h.free ^ small[0]).found('ramp')
            g = g.sub(z, y, True)

    def select(self):
        """A constant or a proposed maximum bit, unless a witness is found."""
        if self.value(0):
            return 1, None
        if not self.value(self.free):
            return 0, None
        for i in bits(self.free):
            if self.value(i) or not self.value(self.free ^ i):
                return None, i
        if self.free.bit_count() <= 4:
            self.found('direct')
        N = self.pairs(0)
        y = self.center(N, 0)
        if not y:
            self.sub(0, 0, True).sparse()
        return None, y

    def failed_comparison(self, y, z, w):
        """The center y fails to dominate z. Preserve this while pinning zeros."""
        g = self
        while True:
            demand(g.value(w | z) == 1 and g.value(w | y) == 0, 'bad exchange')
            if g.free.bit_count() <= 4:
                g.found('exchange')
            demand(g.center(g.pairs(0), 0) == y, 'lost center')
            zeros = g.free & ~(w | y | z)
            demand(zeros, 'negative singleton')
            g = g.sub(zeros & -zeros, 0)


def attempt(free, ones, ask):
    """Complete a tree with a distinct prime per leaf or return an obstruction."""
    def step(state):
        g, path = state
        label, i = g.select()
        if i is not None:
            return i, (g.sub(i, 0), (i, g, path)), (g.sub(0, i), (i, g, path))
        if path is not None:
            z, _, earlier = path
            x = g.ones | (0 if label else g.free)
            demand(ask(x ^ z) != label, 'last bit was not decisive')
            while earlier is not None:
                y, before, earlier = earlier
                if int(bool(x & y)) == label and ask(x ^ y) == label:
                    before.failed_comparison(y, z, x & before.free & ~(y | z))
        return label
    try:
        return unfold((View(free, ones, ask), None), step)
    except Found as exc:
        return exc.args[0]


def learn(n, ask, *, trace=None):
    """Return an ordinary exact tree. The size and packing bounds are hidden."""
    demand(n >= 0, 'invalid dimension')
    original = ask

    @cache
    def ask(x):
        return int(original(x))

    todo = [((1 << n)-1, 0, 0)]
    done = []
    while todo:
        item = todo.pop()
        if isinstance(item, Node):
            item.high = done.pop()
            item.low = done.pop()
            done.append(item)
            continue
        free, ones, pending = item
        if not pending:
            result = attempt(free, ones, ask)
            if not isinstance(result, Obstruction):
                done.append(result)
                continue
            if trace is not None:
                trace(free, ones, result)
            pending = result.free
        i = pending & -pending
        todo.extend((Node(i, None, None), (free ^ i, ones | i, pending ^ i),
                     (free ^ i, ones, pending ^ i)))
    demand(len(done) == 1, 'incomplete local tree')
    return done[0]
