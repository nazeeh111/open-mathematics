"""Exact evaluation with designated predictions, and ordinary-tree expansion."""
from collections import Counter
from functools import lru_cache
from itertools import product

from finite_products import Semigroup


@lru_cache(None)
def compose(a, b):
    return tuple(b[i] for i in a)


@lru_cache(None)
def setprod(a, b):
    return frozenset(compose(x, y) for x in a for y in b)


def race(first, second):
    """Alternate after a virtual mistake, even if the tested bit is cached."""
    pending = [next(first, None), next(second, None)]
    # Used only for nonconstant functions. Both candidates need a real test.
    assert all(x is not None for x in pending)
    algorithms = [first, second]
    k = 0
    while True:
        index, expected = pending[k]
        bit = yield index, expected
        try:
            pending[k] = algorithms[k].send(bit)
        except StopIteration as out:
            return out.value
        if bit != expected:
            k ^= 1


class Contexts:
    """Syntactic quotient using only nonempty exterior contexts."""

    def __init__(self, common, accepted):
        self.a = tuple(sorted(common))
        self.tests = tuple(dict.fromkeys(frozenset(u for u in self.a if compose(compose(p, u), q) in accepted)
                                         for p, q in product(self.a, repeat=2)))
        self.index = {}
        self.image = {}
        reps = []
        for u in self.a:
            row = tuple(u in h for h in self.tests)
            if row not in self.index:
                self.index[row] = len(reps)
                reps.append(u)
            self.image[u] = self.index[row]
        self.reps = reps
        self.sg = Semigroup([[self.image[compose(x, y)] for y in reps] for x in reps])

    def lift(self, pred):
        return frozenset(u for u in self.a if self.image[u] in pred)


class Node:
    def __init__(self, i, j, children, layers, attainable):
        self.i, self.j = i, j
        self.child = tuple(children)
        self.layers = layers
        self.values = attainable

    @lru_cache(None)
    def cube(self, yes):
        """Return the necessary literals of a positive cube, or None."""
        assert yes and yes != self.values
        allowed = []
        for k in range(self.i, self.j):
            if k == self.i:
                curr = Counter(self.layers[k])
            else:
                curr = Counter()
                for a, count in allowed[-1].items():
                    for b in self.layers[k]:
                        curr[compose(a, b)] += count
            allowed.append(curr)
        positive = sum(allowed[-1][a] for a in yes)
        suffix = {tuple(range(len(next(iter(self.values)))))}
        pins = []
        for k in range(self.j - 1, self.i - 1, -1):
            prefix = allowed[k - self.i - 1] if k > self.i else {tuple(range(len(next(iter(self.values)))))}
            good = []
            for bit, layer in enumerate(self.layers[k]):
                if any(compose(compose(p, layer), q) in yes for p, q in product(prefix, suffix)):
                    good.append(bit)
            if len(good) == 1:
                pins.append((k, good[0]))
            suffix = {compose(a, b) for a, b in product(self.layers[k], suffix)}
        if positive == (1 << (self.j - self.i - len(pins))):
            return tuple(reversed(pins))
        return None

    @lru_cache(None)
    def contexts(self, yes):
        return Contexts(self.child[0].values, yes)

    def evaluate(self, yes, stats):
        assert yes <= self.values
        if not yes or yes == self.values:
            return bool(yes)
        if not self.child:
            b = yield self.i, 0
            return self.layers[self.i][b] in yes

        def choose(child, predicates):
            options = child.values
            for h in dict.fromkeys(predicates):
                accepted = yield from child.evaluate(h, stats)
                options = options & h if accepted else options - h
            return min(options)

        left, right = self.child[0], self.child[-1]
        left_word = yield from choose(left, (frozenset(a for a in left.values if compose(a, b) in yes)
                                            for b in right.values))
        right_word = yield from choose(right, (frozenset(b for b in right.values if compose(a, b) in yes)
                                               for a in left.values))
        if len(self.child) == 2:
            return compose(left_word, right_word) in yes

        ctx = self.contexts(yes)
        sg = ctx.sg
        indices = tuple(range(1, len(self.child) - 1))
        procs = set(sg.h + sg.left + sg.right + sg.inside)
        cache = {}
        exacts = {}

        def exact(i):
            if i not in exacts:
                rep = yield from choose(self.child[i], ctx.tests)
                exacts[i] = ctx.image[rep]
                stats['exact'] += 1
            return exacts[i]

        def indirect(i, desired):
            # An exact T-value is obtained without relying on other running races.
            rep = yield from choose(self.child[i], ctx.tests)
            return ctx.image[rep] in desired

        for i in indices:
            kid = self.child[i]
            for pred in sorted(procs, key=lambda p: tuple(sorted(p))):
                raw = ctx.lift(pred)
                if not raw or raw == kid.values:
                    cache[i, pred] = bool(raw)
                elif kid.cube(raw) is None:
                    stats['races'] += 1
                    cache[i, pred] = yield from race(kid.evaluate(raw, stats), indirect(i, pred))

        def test(i, pred):
            if (i, pred) not in cache:
                lits = self.child[i].cube(ctx.lift(pred))
                assert lits is not None
                stats['cube'] += 1
                cache[i, pred] = True
                for j, value in lits:
                    if (yield j, value) != value:
                        cache[i, pred] = False
                        break
            return cache[i, pred]

        def result(u):
            return compose(compose(left_word, ctx.reps[u]), right_word) in yes

        if sg.rect:
            stats['rect'] += 1
            total = yield from sg.multiply_rectangular(indices, test, exact, stats)
            return result(total)
        stats['nonrect'] += 1
        groups = []
        for i in indices:
            sig = []
            for h in sg.h:
                sig.append((yield from test(i, h)))
            groups.append(sg.same[tuple(sig)])
        answers = [group[0] for group in groups]
        for j in sg.relevant(groups, result):
            answers[j] = yield from exact(indices[j])
        return result(sg.word(answers))


def forest(layers):
    """Find a factorization tree of minimum height for this finite word."""
    n = len(layers)
    if not n:
        return None
    values, levels, split = {}, {}, {}
    for i in range(n):
        values[i, i + 1] = frozenset(layers[i])
        levels[i, i + 1] = 0
        for j in range(i + 2, n + 1):
            values[i, j] = setprod(values[i, j - 1], frozenset(layers[j - 1]))
    for size in range(2, n + 1):
        for i in range(n - size + 1):
            j = i + size
            candidate = min((1 + max(levels[i, k], levels[k, j]), (i, k, j)) for k in range(i + 1, j))
            S = values[i, j]
            if size >= 3 and setprod(S, S) == S:
                # Reach the other endpoint through two or more equal-product pieces.
                paths = {i: (0, (i,))}
                for a in range(i, j):
                    if a not in paths:
                        continue
                    h, path = paths[a]
                    for b in range(a + 1, j + 1):
                        if (a, b) == (i, j) or values[a, b] != S:
                            continue
                        nxt = max(h, 1 + levels[a, b]), path + (b,)
                        if b not in paths or nxt < paths[b]:
                            paths[b] = nxt
                if j in paths and paths[j][0] <= candidate[0]:
                    candidate = paths[j]
            levels[i, j], split[i, j] = candidate

    pending = [(0, n)]
    order = []
    while pending:
        i, j = pending.pop()
        order.append((i, j))
        bounds = split.get((i, j), ())
        pending.extend(zip(bounds, bounds[1:]))
    nodes = {}
    for i, j in reversed(order):
        bounds = split.get((i, j), ())
        children = [nodes[a, b] for a, b in zip(bounds, bounds[1:])]
        nodes[i, j] = Node(i, j, children, layers, values[i, j])
    return nodes[0, n]


class Compiler:
    def __init__(self, program):
        self.program = program
        self.tree = forest(program.transitions())
        if self.tree is not None:
            self.yes = frozenset(u for u in self.tree.values if program.outputs[u[0]])

    def trace(self, known, stats=None):
        """Stop at the first as-yet-unanswered bit, or return a Boolean."""
        if self.tree is None:
            return bool(self.program.outputs[0])
        if len(known) < len(self.program.layers):
            # The known program can sometimes certify the answer before the
            # structured evaluation reaches its own stopping rule.
            reachable = {0}
            for i, layer in enumerate(self.program.layers):
                bits = (known[i],) if i in known else (0, 1)
                reachable = {layer[b][u] for b in bits for u in reachable}
            answers = {self.program.outputs[u] for u in reachable}
            if len(answers) == 1:
                return bool(answers.pop())
        stats = stats if stats is not None else Counter()
        gen = self.tree.evaluate(self.yes, stats)
        try:
            item = next(gen)
            while item[0] in known:
                item = gen.send(known[item[0]])
            return item
        except StopIteration as done:
            return done.value

    def expand(self, limit, order=None):
        """Expand one explicit tree. Count unresolved paths of length limit.

        The evaluation program runs on positions in its own order. Raw
        output labels use the original numbering given in order.
        """
        n = len(self.program.layers)
        if limit < 0 or limit > n:
            raise ValueError("Depth out of range")
        if order is None:
            order = tuple(range(n))
        todo = [("visit", {}, 0)]
        results = []
        unseen, wrong = 0, 0
        while todo:
            action, payload, mistakes = todo.pop()
            if action == "join":
                hi, lo = results.pop(), results.pop()
                results.append((order[payload], lo, hi))
                continue
            item = self.trace(payload)
            if isinstance(item, bool):
                results.append(item)
                wrong = max(wrong, mistakes)
            elif len(payload) == limit:
                results.append(False)
                unseen += 1
                wrong = max(wrong, mistakes)
            else:
                i, expected = item
                assert i not in payload
                todo.append(("join", i, 0))
                for bit in (1, 0):
                    todo.append(("visit", payload | {i: bit}, mistakes + (bit != expected)))
        assert len(results) == 1
        return results[0], unseen, 1 << limit, wrong


def evaluate(tree, word):
    while isinstance(tree, tuple):
        tree = tree[1 + word[tree[0]]]
    return tree


def leaves(tree):
    count = 0
    todo = [tree]
    while todo:
        node = todo.pop()
        if isinstance(node, tuple):
            todo.extend(node[1:])
        else:
            count += 1
    return count
