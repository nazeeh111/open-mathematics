"""Selection on a single output, with arbitrary spans even in the last layer."""
from itertools import combinations
import sys

from projections import masks, matchings, apply, require, read
from suffix import Formula, chain, outputs, relabel, window


class Selection(Formula):
    """After a fixed opening, enforce one order statistic in d more layers."""
    def __init__(self, n, d, paired=True):
        self.n, self.d = n, d
        self.variables = 1
        self.clauses = [(1,)]
        self.gates = {(t, i, j): self.var()
                      for t in range(d) for i, j in combinations(range(n), 2)}
        for t in range(d):
            for i in range(n):
                incident = [self.edge(t, i, j) for j in range(n) if i != j]
                for a, b in combinations(incident, 2):
                    self.add(-a, -b)
        for (t, i, j), gate in self.gates.items():
            if t < d-1:
                self.add(-gate, -self.edge(t+1, i, j))
            if paired and t == 0 and not i % 2 and j == i+1:
                self.add(-gate)  # repeats a prescribed gate

    def constrain(self, x, target):
        l, r = window(x, self.n)
        if not l <= target < r:
            return
        answer = 1 if target >= self.n-x.bit_count() else -1
        before = {i: 1 if x >> i & 1 else -1 for i in range(l, r)}
        for t in range(self.d):
            after = {i: answer if t == self.d-1 and i == target else self.var()
                     for i in range(l, r)}
            for i in range(l, r):
                self.add(-before[i], after[i], *self.route(t, i, range(i+1, r)))
                self.add(before[i], -after[i], *self.route(t, i, range(l, i)))
            for i, j in combinations(range(l, r), 2):
                g = self.edge(t, i, j)
                a, b, lo, hi = before[i], before[j], after[i], after[j]
                self.add(-g, -lo, a)
                self.add(-g, -lo, b)
                self.add(-g, lo, -a, -b)
                self.add(-g, hi, -a)
                self.add(-g, hi, -b)
                self.add(-g, -hi, a, b)
                self.add(-g, -lo, hi)
            before = after


def instance(rank=5, n=9, depth=6):
    require(1 <= rank <= n and depth > 1, "bad rank or depth")
    first = tuple((i, i+1) for i in range(0, n-1, 2))
    states = outputs(n, (first,))
    chosen = {x for x in states if n-x.bit_count() in (rank-1, rank)}

    def key(x):
        a, b = window(x, n)
        return b-a, x

    formula = Selection(n, depth-1)
    for x in sorted(chosen, key=key):
        formula.constrain(x, rank-1)
    return formula, tuple(range(n)), len(chosen)


def sparse(contacts, n=9, depth=7):
    """One gate in the first layer. One or both of its outputs used in layer two."""
    require(contacts in (1, 2) and n % 2 == 1 and n >= 5, "sparse selector parameters")
    if contacts == 2:
        row = ((0, 2), (1, 3)) + tuple((i, i+1) for i in range(4, n-1, 2))
    else:
        row = ((0, 2),) + tuple((i, i+1) for i in range(3, n-1, 2))
    states = outputs(n, (((0, 1),), row))
    order = chain(states, n)
    domain = relabel(states, order)
    chosen = {x for x in domain if x.bit_count() in (n//2, n//2+1)}
    formula = Selection(n, depth-2, paired=False)

    def key(x):
        a, b = window(x, n)
        return b-a, x

    for x in sorted(chosen, key=key):
        formula.constrain(x, n//2)
    return formula, order, len(chosen)


def truth_median(wires):
    """Independent bit-parallel reference by counting, for up to nine inputs."""
    # dp[j] is true where at least j of the signals seen so far are true.
    dp = [-1] + [0]*(len(wires)//2+1)
    for x in wires:
        for j in reversed(range(1, len(dp))):
            dp[j] |= x & dp[j-1]
    return dp[-1]


def positive(n, rank):
    """Reconstruct a complete model of the selection clauses using a sorter."""
    from controls import run, transpose
    from projections import free
    net = read(n)
    order = tuple(i for gate in net[0] for i in gate)+free(net[0], n)
    rows = transpose(net, order)
    expected = tuple((i, i+1) for i in range(0, n-1, 2))
    require(rows[0] == expected, "first-layer normalization")
    tail = rows[1:]
    f = Selection(n, len(tail))
    values = [False, True]
    for (t, i, j), var in f.gates.items():
        require(len(values) == var, "gate index")
        values.append((i, j) in tail[t])
    for x in sorted(outputs(n, (expected,))):
        l, r = window(x, n)
        if not l <= rank-1 < r:
            continue
        f.constrain(x, rank-1)
        word = x
        for t, row in enumerate(tail):
            word = run(row, word)
            values.extend(bool(word >> i & 1) for i in range(l, r)
                          if t != len(tail)-1 or i != rank-1)
        require(len(values) == f.variables+1, "wire index")
    require(all(any(values[abs(a)] == (a > 0) for a in c) for c in f.clauses),
            f"rejected a selector on {n} wires")


def carriers():
    from transfer import network
    inputs = masks(18)
    raw = network("merge18", 18, 11)
    require(apply(raw[:7], inputs)[4] == truth_median(inputs[:9]), "missing raw median")
    paired = network("pairwise18", 18, 11)
    require(paired[0] == tuple((i, i+1) for i in range(0, 18, 2)), "first pairing")
    target = truth_median(apply(paired[:1], inputs)[1::2])
    require(apply(paired[:8], inputs)[9] == target, "missing transversal median")
    mixed = network("balanced18", 18, 12)
    require(mixed[0] == paired[0], "first pairing")
    signals = apply(mixed[:1], inputs)
    one_per_pair = [signals[2*i + (i >= 5)] for i in range(9)]
    require(apply(mixed[:8], inputs)[8] == truth_median(one_per_pair),
            "missing balanced median")
    print("Three nine-input medians verified on every 18-bit word")


def controls():
    for n in (3, 5, 7, 9):
        for rank in range(1, n+1):
            positive(n, rank)
    carriers()
    from transfer import network
    for rank in (2, 3):
        net = network(f"select9-{rank}", 9, 6)
        for x in range(512):
            values = [(x >> i) & 1 for i in range(9)]
            require(apply(net, values)[rank-1] == sorted(values)[rank-1],
                    "wrong output on selector upper bound")
    # The only unknown signals for this three-wire control are immediately
    # after the final layer. Try every assignment of them for each word.
    f = Selection(3, 1)
    tests = []
    base = len(f.clauses)
    first = ((0, 1),)
    for x in sorted(outputs(3, (first,))):
        old, var = len(f.clauses), f.variables
        f.constrain(x, 1)
        tests.append((var, f.variables-var, f.clauses[old:]))
    for row in matchings(range(3)):
        if (0, 1) in row:
            continue
        true = {1} | {f.edge(0, i, j) for i, j in row}

        def holds(cs, on):
            return all(any((a > 0) == (abs(a) in on) for a in c) for c in cs)

        require(holds(f.clauses[:base], true), "missed a legal matching")
        accepted = all(any(holds(cs, true | {v+i+1 for i in range(k) if mask >> i & 1})
                           for mask in range(1 << k)) for v, k, cs in tests)
        wires = masks(3)
        require(accepted == (apply((first, row), wires)[1] == truth_median(wires)),
                "three-wire selection control")
    require(apply(read(9), masks(9))[4] == truth_median(masks(9)), "nine-wire median upper bound")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] in ("one", "both"):
        sparse(1 if sys.argv[1] == "one" else 2)[0].dump(sys.stdout)
        sys.exit(0)
    rank = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    require(rank in (2, 3, 4, 5), "use one of the four certified ranks")
    instance(rank, 9, 5 if rank <= 3 else 6)[0].dump(sys.stdout)
