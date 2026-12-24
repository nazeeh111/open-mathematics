"""A deterministic membership-query learner. The oracle accepts and returns integers.

Use learn(n, size, epsilon, ask). The low n bits of the input are the coordinates.
The learner is output-explicit and is exponential in a matching parameter.
"""
from dataclasses import dataclass
from itertools import combinations

from trees import Gate, bits, cap, compile_step, demand, induce, schedule, unfold


@dataclass(frozen=True, slots=True)
class Conflict:
    i: int
    j: int
    positive: int
    negative: int


class Found(Exception):
    pass


def formula_primes(g, value, limit):
    """Prime supports of one color, capped to keep even failed candidates cheap."""
    tasks = [g]
    stack = []
    while tasks:
        a = tasks.pop()
        if isinstance(a, Gate):
            tasks.append((a.stop, len(a.children)))
            tasks.extend(reversed(a.children))
        elif isinstance(a, int):
            stack.append([a])
        else:
            stop, d = a
            lists = stack[-d:]
            del stack[-d:]
            if stop == value:
                out = []
                for part in lists:
                    out.extend(part[:limit - len(out)])
                    if len(out) == limit:
                        break
            else:
                out = [0]
                for part in lists:
                    new = []
                    for x in out:
                        for y in part:
                            new.append(x | y)
                            if len(new) == limit:
                                break
                        if len(new) == limit:
                            break
                    out = new
            stack.append(out)
    return stack[0]


def find_path(U, adj):
    # An induced path has positive edges ab, bc, cd and negative ac, ad, bd.
    for b in bits(U):
        for c in bits(adj[b]):
            for a in bits(adj[b] & ~adj[c] & ~c):
                choices = adj[c] & ~(adj[a] | adj[b] | b)
                if choices:
                    return a, b, c, choices & -choices
    raise ValueError("non-cograph without a four-vertex path")


class Catalog:
    """All masks are over the original positions; 'ones' is the fixed-one prefix."""
    def __init__(self, free, ones, ask):
        self.free = free
        self.ones = ones
        self.ask = ask
        self.witness = ({}, {})
        self.color = ({}, {})
        self.support = 0

    def value(self, ones):
        return int(self.ask(self.ones | ones))

    def observe(self, ones):
        """Minimize a positive support or a negative zero set, and store pair witnesses."""
        value = self.value(ones)
        support = ones if value else self.free ^ ones
        for bit in bits(support):
            if self.value(ones ^ bit) == value:
                ones ^= bit
                support ^= bit
        for i in bits(support):
            self.witness[value].setdefault(i, support)
        self.support |= support
        for i, j in combinations(bits(support), 2):
            other = self.color[1 - value].get((i, j))
            if other is not None:
                p, q = (support, other) if value else (other, support)
                raise Found(Conflict(i, j, p, q))
            self.color[value][i, j] = self.color[value][j, i] = support
        return value, support

    def fill(self):
        # One certificate of each polarity through every vertex encountered.
        neg, pos = self.witness
        while True:
            x = self.support
            for i in bits(x):
                if i not in neg:
                    self.observe(pos[i] ^ i)
                if i not in pos:
                    self.observe(self.free ^ neg[i] ^ i)
            if x == self.support:
                break
        for i, j in combinations(bits(x), 2):
            if (i, j) in self.color[0] or (i, j) in self.color[1]:
                continue
            self.observe(self.free ^ ((neg[i] | neg[j]) & ~(i | j)))
            if (i, j) not in self.color[1]:
                self.observe((pos[i] | pos[j]) & ~(i | j))
            demand((i, j) in self.color[0] or (i, j) in self.color[1], "uncolored pair")
        return self.support == x

    def classify(self, size):
        if self.value(0):
            return True
        if not self.value(self.free):
            return False
        self.observe(self.free)
        while True:
            if not self.fill():
                continue
            S = self.support
            pos, neg = self.color[1], self.color[0]
            adj = {i: sum(j for j in bits(S) if (i, j) in pos) for i in bits(S)}
            root = induce(S, adj)
            if root is None:
                a, b, c, d = find_path(S, adj)
                p = pos[a, b] | pos[b, c] | pos[c, d]
                q = neg[a, c] | neg[a, d] | neg[b, d]
                self.observe((p & ~q) | a | d)
                raise ValueError("induced path failed to expose a conflict")
            total = 0
            for value in (1, 0):
                for support in formula_primes(root, value, size + 1):
                    x = support if value else self.free ^ support
                    observed = self.observe(x)
                    if self.support != S:
                        break
                    demand(observed == (value, support), "unexplained candidate mismatch")
                    total += 1
                    demand(total <= size, "supplied leaf bound too small")
                if self.support != S:
                    break
            if self.support == S:
                return root


def classify(free, ones, size, ask):
    """Return a constant (bool), a read-once formula, or two signed pair witnesses."""
    try:
        return Catalog(free, ones, ask).classify(size)
    except Found as e:
        return e.args[0]


def learn(n, size, epsilon, ask, trace=None):
    """Return an ordinary tree. No formula, conflict graph or matching size is supplied."""
    depth = cap(n, size, epsilon)

    def step(state):
        if state[0] == 'formula':
            move = compile_step(state[1:])
            if isinstance(move, int):
                return move
            i, l, r = move
            return i, ('formula', *l), ('formula', *r)
        fixed, ones, pending = state
        if pending:
            return pending, (fixed | pending, ones, 0), (fixed | pending, ones | pending, 0)
        free = ((1 << n) - 1) ^ fixed
        result = classify(free, ones, size, ask)
        if trace is not None:
            trace(fixed, ones, result)
        if isinstance(result, bool):
            return int(result)
        if isinstance(result, Conflict):
            i, j = result.i, result.j
            return i, (fixed | i, ones, j), (fixed | i, ones | i, j)
        return step(('formula', schedule(result), 0, depth))

    return unfold((0, 0, 0), step)
