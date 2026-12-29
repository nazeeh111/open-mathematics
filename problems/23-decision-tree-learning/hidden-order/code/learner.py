"""Membership queries to an increasing target. The variable order is unknown.

Pass the usual leaf bound, with no variable names or representation of the
target. Words are tuples in the original coordinate order, starting at 0.
A tree is a Boolean or a tuple (position, child_at_zero, child_at_one).
"""
from collections import Counter
from fractions import Fraction

from compile_ordered import Compiler, leaves
from layout import Layout
from ordered import Program


def below(x, y):
    return all(a <= b for a, b in zip(x, y))


def minimal(words):
    """Return the inclusion-minimal words of a finite family."""
    answer = []
    for word in sorted(set(words), key=lambda w: (sum(w), w)):
        if not any(below(row, word) for row in answer):
            answer.append(word)
    return tuple(answer)


def forward(family, order, cap=None):
    """Project to the positions in order, take upward closure, and build.

    A state is an antichain of still possible minimal suffixes. Empty
    families and the empty suffix are deliberately kept distinct.
    """
    words = minimal(tuple(w[i] for i in order) for w in family)
    states = [words]
    layers = []
    for _ in order:
        nxt = {}
        transitions = [[], []]
        for tails in states:
            for bit in (0, 1):
                dest = minimal(row[1:] for row in tails if row[0] <= bit)
                transitions[bit].append(nxt.setdefault(dest, len(nxt)))
            if cap is not None and len(nxt) > cap:
                return None
        states = list(nxt)
        layers.append(tuple(map(tuple, transitions)))
    return Program(tuple(layers), tuple(int(bool(t)) for t in states))


def arrange(n, family, pins, audit, shortcut):
    """Find a bounded-width program on the suffix after pins positions."""
    order = tuple(range(pins, n))
    # A short optional test can save a layout computation. It is safe
    # because it certifies a constant width for this very program.
    if shortcut:
        candidate = forward(family, order, cap=4)
        if candidate is not None:
            audit["native"] += 1
            return order, candidate
    layout = Layout(n, family)
    k, full = layout.solve()
    audit.update(layout.stats)
    audit["layouts"] += 1
    audit["largest_cut"] = max(audit["largest_cut"], k)
    order = tuple(i for i in full if i >= pins)
    return order, forward(family, order)


def recover(n, s, oracle, *, shortcut=True):
    """Return (all minimal positive words, permutation, exact program, counts).

    The maximum number of actual oracle calls is (n+1)*s. The algorithm
    counts negative candidates even when their answer is already known.
    """
    if not isinstance(n, int) or n < 0 or not isinstance(s, int) or s < 1:
        raise ValueError("Need n >= 0 and a positive integer leaf bound")
    audit = Counter()
    primes, negatives, labels = [], [], {}

    def query(word):
        if word not in labels:
            answer = oracle(word)
            if answer not in (0, 1):
                raise ValueError("Expected a Boolean oracle")
            labels[word] = int(answer)
        return labels[word]

    def probe(a, y):
        if any(below(y, b) for b in negatives):
            audit["covered"] += 1
            return False
        if query(y):
            return True
        # Every suffix zero would change the output to one. Maximize
        # the remaining zero word by raising only the prefix positions.
        for i, bit in enumerate(a):
            if not bit:
                raised = y[:i] + (1,) + y[i+1:]
                if not query(raised):
                    y = raised
        negatives.append(y)
        return False

    stack = [()]
    while stack:
        a = stack.pop()
        audit["prefixes"] += 1
        j = len(a)
        earlier = [w for w in primes if w[:j] != a and below(w[:j], a)]
        order, program = arrange(n, earlier, j, audit, shortcut)
        audit["max_aux_width"] = max(audit["max_aux_width"], program.width)
        # A maximal zero that is positive for the oracle certifies that
        # a new minimal word has this prefix. Stop on the first such zero.
        rejected = 0
        for tail in program.extremes(0):
            y = list(a) + [0] * (n - j)
            for i, bit in zip(order, tail):
                y[i] = bit
            audit["candidates"] += 1
            if probe(a, tuple(y)):
                if j == n:
                    primes.append(a)
                else:
                    stack.extend([a + (1,), a + (0,)])
                break
            rejected += 1
            if rejected > s:
                raise ValueError("Exceeded the leaf promise on a restriction")
        if len(primes) + len(negatives) > s:
            raise ValueError("More distinct extremal words than leaves")

    order, program = arrange(n, primes, 0, audit, shortcut)
    audit.update(queries=len(labels), primes=len(primes),
                 stored_negatives=len(negatives), width=program.width)
    assert audit["prefixes"] <= 1 + 2*n*len(primes)
    assert len(labels) <= (n+1)*(len(negatives) + len(primes)) <= (n+1)*s
    return tuple(primes), order, program, dict(audit)


def proper(order, program, epsilon, audit=None):
    """Expand until the total unresolved mass is at most epsilon."""
    epsilon = Fraction(epsilon)
    n = len(order)
    if len(program.layers) != n or set(order) != set(range(n)):
        raise ValueError("The program needs a permutation of its input")
    if not 0 < epsilon < 1:
        raise ValueError("Need a tolerance strictly between zero and one")
    compiler = Compiler(program)
    for d in range(n+1):
        tree, missed, scale, predictions = compiler.expand(d, order)
        if missed <= epsilon * scale:
            if audit is not None:
                audit.update(depth=d, unresolved=str(Fraction(missed, scale)),
                             wrong_predictions=predictions, leaves=leaves(tree))
            return tree
    raise AssertionError("A full tree has no unresolved input")


def learn(n, s, epsilon, oracle, *, shortcut=True):
    """The complete learner. Returns an ordinary tree and its work record."""
    _, order, program, audit = recover(n, s, oracle, shortcut=shortcut)
    tree = proper(order, program, epsilon, audit)
    audit.update(order=order)
    return tree, audit
