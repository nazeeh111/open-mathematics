"""Ordered embeddings of a prescribed network in an arbitrary sorting schedule.

At most 'loss' gates of the prescribed diagram may be lost. There is no
limit on additions other than disjointness and depth. A gate's time can
change, subject to the order of the retained gates on each wire.
"""
from itertools import combinations, product
from pathlib import Path

from projections import apply, dual, matchings, require, sorts
from suffix import Formula, window
from transfer import network

ROOT = Path(__file__).resolve().parent
CASES = {
    "Inside60": ("size16", 16, 10, 0, 18, None),
    "MissP": ("17", 17, 10, 2, 18, None),
    "MissQ": ("active17", 17, 10, 2, 18, None),
    "MissR": ("other17", 17, 10, 2, 18, None),
    "MissS": ("wide17", 17, 10, 2, 18, None),
    "OmitP": ("17", 17, 10, 1, 18, None),
    "OmitQ": ("active17", 17, 10, 1, 18, None),
    "OmitR": ("other17", 17, 10, 1, 18, None),
    "OmitS": ("wide17", 17, 10, 1, 18, None),
    "Raise60": ("size16", 16, 10, 0, 17, 65536),
    "Raise61": ("16", 16, 9, 0, 17, 65536),
}


class Inclusion(Formula):
    def __init__(self, n, d, width, diagram, loss, omit=None):
        self.n, self.d = n, d
        self.variables = 1
        self.clauses = [(1,)]
        self.gates = {}
        self.incident = {}
        for t in range(d):
            for i, j in combinations(range(n), 2):
                self.gates[t, i, j] = self.var()
            for i in range(n):
                edges = [self.edge(t, i, j) for j in range(n) if j != i]
                self.incident[t, i] = edges
                self.at_most_one(edges)
                if t == 0 and not n % 2:
                    self.add(*edges)

        orders = []
        for mask in range(1 << n):
            if mask.bit_count() == n-width and (omit is None or omit == mask):
                orders.append(tuple(i for i in range(n) if not mask >> i & 1))
        require(orders and 0 <= loss, "invalid embedding request")
        self.embeddings = {p: self.var() for p in orders}
        self.add(*self.embeddings.values())
        self.at_most_one(self.embeddings.values())

        self.old = [e for row in diagram for e in row]
        wires = [[] for _ in range(width)]
        for j, (a, b) in enumerate(self.old):
            wires[a].append(j)
            wires[b].append(j)
        self.clock = []
        self.deleted = []
        self.counters = []
        before = [1]+[-1]*loss
        for j, (a, b) in enumerate(self.old):
            # Even if every deletion helped on this wire there are this
            # many old gates to schedule before and after the occurrence.
            earlier = [wires[i].index(j) for i in (a, b)]
            later = [len(wires[i])-1-wires[i].index(j) for i in (a, b)]
            lo = max(0, max(earlier)-loss)
            stop = d-max(0, max(later)-loss)
            missing = self.var()
            self.deleted.append(missing)
            placements = {}
            for t in range(lo, stop):
                h = self.var()
                placements[t] = h
                for p, u in self.embeddings.items():
                    self.add(-h, -u, self.edge(t, p[a], p[b]))
                for i in (a, b):
                    for k in wires[i]:
                        if k == j:
                            break
                        for s, v in self.clock[k].items():
                            if s >= t:
                                self.add(-v, -h)
            self.clock.append(placements)
            choices = [missing, *placements.values()]
            self.add(*choices)
            self.at_most_one(choices)
            # An occurrence is absent or has one time. Count the former.
            now = [1]
            for k in range(1, loss+1):
                flag = self.var()
                now.append(flag)
                self.add(-before[k], flag)
                self.add(-before[k-1], -missing, flag)
            self.add(-before[loss], -missing)
            self.counters.append(now)
            before = now
        self.structure = self.variables

    def at_most_one(self, xs):
        xs = list(xs)
        for k, a in enumerate(xs):
            for b in xs[:k]:
                self.add(-b, -a)

    def add_word(self, word):
        require(0 <= word < 1 << self.n, "word range")
        left, right = window(word, self.n)
        if left == right:
            return
        split = self.n-word.bit_count()
        old = {i: 1 if word >> i & 1 else -1 for i in range(left, right)}
        for t in range(self.d):
            if t == self.d-1:
                new = {i: 1 if i >= split else -1 for i in old}
            else:
                new = {i: self.var() for i in old}
            for i in old:
                self.add(-old[i], new[i], *self.route(t, i, range(i+1, right)))
                self.add(old[i], -new[i], *self.route(t, i, range(left, i)))
                for j in range(i+1, right):
                    g = self.edge(t, i, j)
                    self.add(-g, -new[i], old[j])
                    self.add(-g, new[j], -old[i])
                    self.add(-g, new[i], -old[i], -old[j])
                    self.add(-g, -new[j], old[i], old[j])
            old = new


def instance(name):
    tag, width, length, loss, n, omit = CASES[name]
    formula = Inclusion(n, 10, width, network(tag, width, length), loss, omit)
    tests = (ROOT/f"proofs/{name}.txt").read_text(encoding="ascii").splitlines()
    for line in tests:
        formula.add_word(int(line))
    return formula, tuple(range(n)), len(tests)


def decide(clauses, assigned):
    """Small exhaustive SAT oracle used only for controls."""
    reduced = []
    for clause in clauses:
        if any(a in assigned for a in clause):
            continue
        row = [x for x in clause if -x not in assigned]
        if not row:
            return False
        reduced.append(row)
    if not reduced:
        return True
    v = min(reduced, key=len)
    return (decide(reduced, assigned | {v[0]}) or
            len(v) > 1 and decide(reduced, assigned | {-v[0]}))


def contains(rows, old, loss):
    """Direct embedding by deleting and assigning times in all ways."""
    n = 4
    for p in combinations(range(n), 3):
        for lost in range(loss+1):
            for chosen in combinations(range(len(old)), len(old)-lost):
                for times in product(range(len(rows)), repeat=len(chosen)):
                    last = [-1]*3
                    for j, t in zip(chosen, times):
                        a, b = old[j]
                        if t <= max(last[a], last[b]) or (p[a], p[b]) not in rows[t]:
                            break
                        last[a] = last[b] = t
                    else:
                        return True
    return False


def controls():
    """Test each structural assignment and every word against direct simulation."""
    for name, d in (("16", 9), ("size16", 10)):
        diagram = network(name, 16, d)
        require(dual(diagram, 16) == diagram, "unexpected reflection")
    rows = list(matchings(range(4)))
    old = network("3", 3, 3)
    for loss in (0, 1, 2):
        f = Inclusion(4, 3, 3, old, loss)
        steps = list(product(rows, repeat=3))
        structural = len(f.clauses)
        for x in range(16):
            f.add_word(x)
        accepted = errors = 0
        for q in steps:
            if len(q[0]) != 2:
                continue
            selected = {v if (i, j) in q[t] else -v for (t, i, j), v in f.gates.items()}
            selected.add(1)
            ok = contains(q, f.old, loss)
            require(ok == decide(f.clauses[:structural], selected),
                    "embedding disagrees with brute force")
            valid = sorts(4, q)
            require(valid == decide(f.clauses[structural:], selected),
                    "word propagation disagrees with direct evaluation")
            accepted += ok and valid
            errors += ok and not valid
        require(errors and accepted, "missing controls")
        print("Embedding tests with", loss, "omissions:", accepted,
              "positive and", errors, "negative", flush=True)
