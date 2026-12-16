"""Clauses excluding prefixes by exhibiting specific erroneous trajectories.

The first integer on each line of a trace file is a binary word written
in decimal (bit 0 is wire 1). Positive gate numbers that follow specify
every exchange of unequal misplaced bits, in temporal order. Other
comparisons are allowed as long as they leave the bits unchanged.
"""
from itertools import combinations, product
from pathlib import Path

from projections import apply, errors, matchings, require, sorts
from transfer import network

ROOT = Path(__file__).resolve().parent
CASES = {"Front3": ("rank18", 3), "FrontFour": ("four18", 3)}
REPAIRS = {
    "Repair98": ("mix18", 2),
    "Repair104": ("near18", 2),
    "Repair152": ("rank18", 2),
    "Ports98": ("mix18", 3),
    "Ports104": ("near18", 2),
    "Ports152": ("rank18", 2),
}


class Prefix:
    def __init__(self, n, h, tail, keep=None, changes=0, by_wire=False):
        self.n, self.h, self.tail = n, h, tail
        self.labels = [(t, i, j) for t in range(h) for i, j in combinations(range(n), 2)]
        self.variables = len(self.labels)
        self.gates = {edge: k for k, edge in enumerate(self.labels, 1)}
        self.clauses = []
        for t in range(h):
            for i in range(n):
                incident = [self.gate(t, i, j) for j in range(n) if j != i]
                for b, v in enumerate(incident):
                    self.clauses.extend((-u, -v) for u in incident[:b])
                if t == 0 and n % 2 == 0:
                    self.clauses.append(tuple(incident))
            if t == 0 or keep is not None:
                continue
            for i, j in combinations(range(n), 2):
                g = self.gate(t, i, j)
                self.clauses.append((-g, -self.gate(t-1, i, j)))
                possible = [self.gate(t-1, a, k) for k in range(n)
                            if k not in (i, j) for a in (i, j)]
                self.clauses.append((-g, *possible))

        if keep is not None:
            total = n if by_wire else h
            require(len(keep) == h and not tail and 0 <= changes <= total, "repair instance")
            relaxed = list(range(self.variables+1, self.variables+total+1))
            self.variables += total
            for t, row in enumerate(keep):
                for i, j in row:
                    marks = (relaxed[i], relaxed[j]) if by_wire else (relaxed[t],)
                    self.clauses.append((*marks, self.gate(t, i, j)))
            for group in combinations(relaxed, changes+1):
                self.clauses.append(tuple(-x for x in group))

    def gate(self, t, i, j):
        return self.gates[t, min(i, j), max(i, j)]

    def clause(self, word, labels):
        """Check one route, then negate the conditions that force it."""
        require(0 <= word < 1 << self.n, "trace input out of range")
        flips = [[] for _ in range(self.h)]
        for g in labels:
            require(1 <= g <= len(self.labels), "unknown gate")
            t, i, j = self.labels[g-1]
            require(t > 0, "trace starts with the first-layer output")
            flips[t].append((g, i, j))
        state = [(word >> i) & 1 for i in range(self.n)]
        result = []
        for t in range(self.h):
            used = set()
            for g, i, j in flips[t]:
                require(i not in used and j not in used and state[i] > state[j],
                        "overlap or false exchange")
                used.update((i, j))
                state[i], state[j] = state[j], state[i]
                result.append(-g)
            idle = (i for i in range(self.n) if i not in used)
            result.extend(self.gate(t, i, j) for i, j in combinations(idle, 2)
                          if state[i] > state[j])
        require(errors(apply(self.tail, state)), "trace has no error at output")
        return tuple(result)

    def dump(self, stream):
        print("p cnf", self.variables, len(self.clauses), file=stream)
        for c in self.clauses:
            print(*c, 0, file=stream)


def instance(name):
    if name in REPAIRS:
        tag, changes = REPAIRS[name]
        prefix = Prefix(18, 10, (), network(tag, 18, 11)[:10], changes,
                        by_wire=name.startswith("Ports"))
    else:
        tag, h = CASES[name]
        prefix = Prefix(18, h, network(tag, 18, 11)[h:10])
    records = (ROOT/f"proofs/{name}.txt").read_text(encoding="ascii").splitlines()
    for record in records:
        x, *flips = map(int, record.split())
        prefix.clauses.append(prefix.clause(x, flips))
    return prefix, tuple(range(18)), len(records)


def controls():
    """Direct four-wire check of both the normalization and the trace clauses."""
    n = 4
    rows = list(matchings(range(n)))
    pairs = list(product(rows, repeat=2))
    good_count = bad_count = 0
    for tail in rows:
        formula = Prefix(n, 2, (tail,))
        normalized = []
        for r, s in pairs:
            chosen = {formula.gate(t, i, j) for t, row in enumerate((r, s)) for i, j in row}
            if all(any((abs(lit) in chosen) == (lit > 0) for lit in c)
                   for c in formula.clauses):
                normalized.append((chosen, r, s))
        require(any(sorts(n, (r, s, tail)) for r, s in pairs) ==
                any(sorts(n, (r, s, tail)) for _, r, s in normalized),
                "normalization changed feasibility")
        all_traces = set()
        for _, r, s in normalized:
            for x in range(1 << n):
                a = [(x >> i) & 1 for i in range(n)]
                if apply([r], a) != a:
                    continue
                if errors(apply([s, tail], a)):
                    swaps = [formula.gate(1, i, j) for i, j in s if a[i] > a[j]]
                    all_traces.add(formula.clause(x, swaps))
        for chosen, r, s in normalized:
            valid = all(any((abs(lit) in chosen) == (lit > 0) for lit in c)
                        for c in all_traces)
            require(valid == sorts(n, (r, s, tail)), "trace control disagrees")
            good_count += valid
            bad_count += not valid
    require(good_count and bad_count, "missing trace controls")
    # In a repair, an unchanged layer can contain additional gates.
    for base in pairs[::9]:
        for k in range(3):
            formula = Prefix(n, 2, (), base, k)
            for p in pairs:
                bits = {formula.gate(t, i, j) for t, row in enumerate(p) for i, j in row}
                possible = False
                for v in range(4):
                    chosen = bits | {len(formula.labels)+t+1 for t in range(2) if v >> t & 1}
                    possible |= all(any((abs(lit) in chosen) == (lit > 0) for lit in c)
                                    for c in formula.clauses)
                changed = sum(not set(r) <= set(q) for r, q in zip(base, p))
                require(possible == (len(p[0]) == 2 and changed <= k), "layer selectors")
    # For wire flags, omitted original gates must have a vertex cover of size k.
    for base in pairs[::9]:
        for k in range(4):
            formula = Prefix(n, 2, (), base, k, by_wire=True)
            choices = [set(g) for a in range(k+1) for g in combinations(range(n), a)]
            for p in pairs:
                if len(p[0]) != n//2:
                    continue
                missing = [e for r, s in zip(base, p) for e in r if e not in s]
                possible = any(all(set(e) & marked for e in missing) for marked in choices)
                bits = {formula.gate(t, i, j) for t, row in enumerate(p) for i, j in row}
                valid = False
                for v in range(1 << n):
                    chosen = bits | {len(formula.labels)+i+1 for i in range(n) if v >> i & 1}
                    valid |= all(any((abs(lit) in chosen) == (lit > 0) for lit in c)
                                 for c in formula.clauses)
                require(valid == possible, "wire selectors")
    print("Four-wire prefix checks:", good_count, "sorters and", bad_count,
          "negative cases", flush=True)
