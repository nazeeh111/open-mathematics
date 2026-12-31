"""Local clauses for a three-layer sorting completion. No solver dependency.

Here and in the proof examples a mask records POSITIONS OF ZEROS. Wires
are zero-based in memory. The command-line interface uses one-based pairs.
"""
from itertools import combinations
from dataclasses import dataclass


def exchange(mask, layer):
    for i, j in layer:
        if (mask >> j) & 1 and not (mask >> i) & 1:
            mask ^= (1 << i) | (1 << j)
    return mask


def run(mask, layers):
    for layer in layers:
        mask = exchange(mask, layer)
    return mask


def image(n, layers):
    words = set(range(1 << n))
    for layer in layers:
        words = {exchange(x, layer) for x in words}
    return sorted(words)


def correct(x):
    return (1 << x.bit_count()) - 1


def ending_ok(words, rows):
    return all(run(x, rows) == correct(x) for x in words)


def literal_bounds(n, i, width):
    return range(max(0, i-width), min(n, i+width+1))


@dataclass
class Summary:
    n: int
    # For each ordered (wire, partner), give the lowest and highest
    # rank on the wire just after the chosen first comparison.
    limits: dict
    # At boundary p, the lower of the two pairs starts at p (0-based).
    # For every observed edge store one witness to the nested change.
    jumps: list
    extrema: dict


def summarize(n, words):
    """The words must be the full image of an ascending prefix."""
    members = set(words)
    if not all((1 << k)-1 in members for k in range(n+1)):
        raise ValueError("missing sorted word")
    if any(x < 0 or x >= 1 << n for x in members):
        raise ValueError("mask outside the cube")
    order = sorted(members, key=lambda x: (x.bit_count(), x))
    limits, extrema = {}, {}
    for i in range(n):
        for j in literal_bounds(n, i, 7):
            pair = (1 << i) | (1 << j)
            if i <= j:
                lo = next(x for x in order if x & pair)
                hi = next(x for x in reversed(order) if not x & pair)
            else:
                lo = next(x for x in order if x & pair == pair)
                hi = next(x for x in reversed(order) if x & pair != pair)
            limits[i, j] = lo.bit_count(), hi.bit_count()+1
            extrema[i, j] = lo, hi
    jumps = [{} for _ in range(max(0, n-3))]
    for x in order:
        p = x.bit_count()
        if p >= len(jumps):
            continue
        # Only positions that can feed these four sites through one
        # comparison of span <= 7 need be stored.
        candidates = [i for i in range(max(0, p-7), min(n, p+11)) if not (x >> i) & 1]
        for i, j in combinations(candidates, 2):
            y = x | (1 << i) | (1 << j)
            if y in members:
                jumps[p].setdefault((i, j), (x, y))
    return Summary(n, limits, jumps, extrema)



def ports(n, k):
    """The only four sites that can vary on an uncovered level k."""
    return range(max(0, k-2), min(n, k+2))


def local(summary, k, mate):
    """Return required middle edges, or None when k cannot be left uncovered.

    Index mate need be defined only on ports(n, k). The separate interval
    clauses cover every varying position outside those ports.
    """
    active = []
    for i in ports(summary.n, k):
        lo, hi = summary.limits[i, mate[i]]
        if lo <= k < hi:
            active.append(i)
    left = [i for i in active if i < k]
    right = [i for i in active if i >= k]
    if len(left) != len(right):
        return None
    if len(left) <= 1:
        return list(zip(left, right))
    p = k-2
    # Both lower positions must pair to upper ones. At a double link
    # the first exit from an A pair fixes the colour of either source.
    exits = {}
    for site in active:
        for origin in {site, mate[site]}:
            exits.setdefault(origin, []).append(site)
    required = set()
    for i, j in summary.jumps[p]:
        if i not in exits or j not in exits:
            # Such an occurrence is incompatible with the rank ranges.
            return None
        if exits[i] == exits[j]:
            if len(exits[i]) != 2:
                return None
            a, b = exits[i]
        else:
            a, b = exits[i][0], exits[j][0]
        required.add(tuple(sorted((a, b))))
    for order in (right, right[::-1]):
        edges = list(zip(left, order))
        if required.isdisjoint(edges):
            return edges
    return None


class Compact:
    """Use only the first and last matching as variables.

    A learned row is indexed by one uncovered level and the partners
    chosen on its at most four ports. The file format never needs
    assignments of intermediate words or a guessed middle row.
    """

    def __init__(self, summary):
        self.data = summary
        n = self.n = summary.n
        if n < 2:
            raise ValueError("need at least two wires")
        self.names = [None]
        self.rows = []
        self.unique = set()
        self.A = {}
        self.F = {}
        self.cuts = []
        self.incident = [[] for _ in range(n)]
        for i in range(n):
            for j in range(i+1, min(n, i+8)):
                x = len(self.names)
                self.names.append((0, i, j))
                self.A[i, j] = self.A[j, i] = x
                self.incident[i].append(x)
                self.incident[j].append(x)
        for k in range(1, n):
            self.F[k] = len(self.names)
            self.names.append((2, k-1, k))
        for row in self.incident:
            for a, b in combinations(row, 2):
                self.add([-a, -b])
        for k in range(1, n-1):
            self.add([-self.F[k], -self.F[k+1]])
        for (i, j), (lo, hi) in summary.limits.items():
            off = self.missing(i, j)
            if hi-lo >= 4:
                self.add(off)
            elif hi-lo == 3:
                self.add(off + [self.F[lo]])
                self.add(off + [self.F[lo+2]])
            elif hi-lo == 2:
                self.add(off + [self.F[lo], self.F[lo+1]])
        self.initial = len(self.rows)

    def missing(self, i, j):
        return self.incident[i][:] if i == j else [-self.A[i, j]]

    def add(self, row):
        key = tuple(sorted(set(row)))
        if any(-v in key for v in key):
            raise ValueError("inconsistent premise")
        if key not in self.unique:
            self.rows.append(key)
            self.unique.add(key)
            return True
        return False

    def learn(self, cut):
        """Check an implication from scratch before installing it."""
        if not isinstance(cut, (tuple, list)) or not cut:
            raise ValueError("bad implication")
        if not all(type(i) is int and 0 <= i < self.n for i in cut):
            raise ValueError("index outside the wires")
        k = cut[0]
        if k == 0 or len(cut) != len(ports(self.n, k))+1:
            raise ValueError("bad boundary or number of ports")
        mate = {}
        row = [self.F[k]]
        for i, j in zip(ports(self.n, k), cut[1:]):
            if abs(i-j) > 7 or mate.get(i, j) != j or mate.get(j, i) != i:
                raise ValueError("invalid local matching")
            mate[i] = j
            mate[j] = i
            row.extend(self.missing(i, j))
        if local(self.data, k, mate) is not None:
            raise ValueError("unjustified implication")
        if not self.add(row):
            raise ValueError("repeated implication")
        self.cuts.append(tuple(cut))

    def expand(self, answer):
        chosen = set(answer)
        if (len(chosen) != len(self.names)-1
                or {abs(x) for x in chosen} != set(range(1, len(self.names)))):
            raise ValueError("not a total valuation")
        if not all(any(lit in chosen for lit in row) for row in self.rows):
            raise ValueError("unmet clause")
        mate = list(range(self.n))
        layers = [[], [], []]
        for v in sorted(chosen):
            if v > 0:
                t, i, j = self.names[v]
                layers[t].append((i, j))
                if t == 0:
                    mate[i] = j
                    mate[j] = i
        rejected = []
        for k in range(1, self.n):
            if self.F[k] in chosen:
                continue
            links = local(self.data, k, mate)
            if links is None:
                rejected.append((k, *(mate[i] for i in ports(self.n, k))))
            else:
                layers[1].extend(links)
        return layers, rejected

    def dimacs(self, stream):
        print("p cnf", len(self.names)-1, len(self.rows), file=stream)
        for row in self.rows:
            print(*row, 0, file=stream)


def solve(summary):
    """Return an actual three-layer ending or a replayable refutation."""
    from proof import decide
    formula = Compact(summary)
    while True:
        answer, tree = decide(formula)
        if answer is None:
            return None, (formula.cuts, tree)
        ending, rejected = formula.expand(answer)
        if not rejected:
            return ending, None
        for cut in rejected:
            formula.learn(cut)


def check_rejection(summary, proof):
    from proof import verify_tree
    f = Compact(summary)
    cuts, tree = proof
    for cut in cuts:
        f.learn(cut)
    verify_tree(f.rows, len(f.names)-1, tree)
