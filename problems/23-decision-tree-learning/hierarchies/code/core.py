"""Input convention, masks and compressed expression for the learner.

Variables (including temporary ports of a substitution) are one-hot
integer masks. A signed term (b,C) fixes every bit of mask C to b.
An ordinary output tree has Python bool leaves and (test,low,high) nodes.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import product


def require(ok, message="invariant failed"):
    if not ok:
        raise ValueError(message)


def bits(word):
    while word:
        bit = word & -word
        yield bit
        word ^= bit


def subs(word):
    z = word
    while True:
        yield z
        if not z:
            return
        z = (z-1) & word


def word(b, domain, term):
    return term if b else domain ^ term


def shrink(evaluate, domain, x):
    b = bool(evaluate(x))
    pins = word(b, domain, x)
    for j in bits(pins):
        if evaluate(word(b, domain, pins ^ j)) == b:
            pins ^= j
    return b, pins


def disagreement(evaluate, domain, b, c):
    """None when the term is minimal, else the word witnessing failure."""
    x = word(b, domain, c)
    if evaluate(x) != b:
        return x
    for j in bits(c):
        if evaluate(x ^ j) == b:
            return x ^ j
    return None


def support(terms):
    mask = 0
    for _, c in terms:
        mask |= c
    return mask


@dataclass(eq=False)
class Expression:
    """Contains a complete list for the variables at this level.

    A literal, a constant, or a small gate has key zero. With a positive
    key, low/high are the children of a dominant test. A negative key
    substitutes low (inner) in high (outer) for the slot -key.
    """
    terms: tuple
    key: int = 0
    low: object = None
    high: object = None

    def outputs(self, y):
        return any((c & y) == c for b, c in self.terms if b)

    def evaluate(self, x):
        """Replay the recovered expression without consulting the oracle."""
        stack = [(self, x, False)]
        result = None
        while stack:
            f, x, after = stack.pop()
            if after:
                stack.append((f.high, (x & f.exterior()) | (-f.key if result else 0), False))
            elif f.key > 0:
                stack.append((f.high if x & f.key else f.low, x, False))
            elif f.key < 0:
                stack.extend(((f, x, True), (f.low, x, False)))
            else:
                result = f.outputs(x)
        return result

    def exterior(self):
        return support(self.high.terms) & ~(-self.key)

    def walk(self):
        stack = [self]
        while stack:
            f = stack.pop()
            yield f
            if f.key:
                stack.extend((f.low, f.high))


def run(generator):
    """Iterate nested subproblems without a Python recursion limit."""
    frames = [generator]
    response = None
    while frames:
        try:
            frames.append(frames[-1].send(response))
            response = None
        except StopIteration as done:
            response = done.value
            frames.pop()
    return response


def substitute(terms, lists):
    """Disjoint products. An unspecified slot keeps its original variable."""
    for b, mask in terms:
        parts = []
        for i in bits(mask):
            part = tuple(c for y, c in lists[i] if y == b) if i in lists else (i,)
            require(part and 0 not in part)
            parts.append(part)
        for choices in product(*parts):
            yield b, sum(choices)


class Oracle:
    def __init__(self, function):
        self.function = function
        self.cache = {}
        self.events = Counter()

    def __call__(self, x):
        if x not in self.cache:
            self.cache[x] = bool(self.function(x))
            self.events["membership"] += 1
        return self.cache[x]


def predict(tree, x):
    while type(tree) is not bool:
        i, l, r = tree
        tree = r if i & x else l
    return tree


def shape(t):
    stack = [(t, 0)]
    count = Counter()
    while stack:
        node, seen = stack.pop()
        if type(node) is bool:
            count["leaves"] += 1
            count["depth"] = max(count["depth"], seen.bit_count())
            continue
        j, l, r = node
        require(j > 0 and not (j & (j-1)) and not seen & j)
        if type(l) is bool and type(r) is bool:
            count["cherries"] += 1
        stack.extend(((l, seen | j), (r, seen | j)))
    return dict(count)
