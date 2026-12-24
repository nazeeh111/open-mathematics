"""Hidden increasing gates with several interchangeability classes per gate.

The main theorem entry point is learn(n, size, epsilon, ask). A formula or
a proposed permutation partition is not required. Every mask is little-endian.
"""
from functools import cache
from itertools import groupby

from compiler import Plan, combine, decision_list, depth_bound, replace
from modules import disagreement, extremize, normalize, postorder, propose
from orbits import OrbitGate
from trees import bits, demand


def identify(n, size, ask, *, max_classes=None, stats=None, min_classes=1, on_failure=None):
    """Identify the exact formula from memberships.

    An optional early stop returns None when no budget tried was sufficient.
    The combined learner uses a single trial and records the live
    restriction if every seed fails on a particular build.
    """
    demand(n >= 0 and size >= 1, 'invalid dimension or leaf count')
    oracle = ask

    @cache
    def ask(x):
        return int(oracle(x))

    examples = []
    limit = max(1, n)
    if max_classes is not None:
        limit = min(limit, max_classes)
    for k in range(min_classes, limit+1):
        while True:
            root = propose(n, n, examples, ask, stats, classes=(k, size),
                           on_failure=on_failure)
            if root is None:
                break
            x = disagreement(root, n, size, ask)
            if x is None:
                if stats is not None:
                    stats['classes'] = k
                return root
            ex = extremize(x, n, ask)
            demand(ex not in examples and len(examples) < size, 'repeated lesson')
            examples.append(ex)
            if stats is not None:
                stats['lessons'] = stats.get('lessons', 0) + 1
    return None


def split_runs(line):
    """Include the last literal in the final run of the preceding sign."""
    if len(line) == 1:
        return (line,)
    line = line[:-1] + ((line[-1][0], line[-2][1]),)
    return tuple(tuple(g) for _, g in groupby(line, key=lambda pair: pair[1]))


class ClassPlan(Plan):
    """Bottom-up rank certificates. Reuse only Plan's iterative fill and writer.

    The state at a gate consists of the gate, the statuses of its slots, and
    the number of local actions. Each slot is fixed at b (coded as -1-b),
    unopened, or at a run number. Its identity determines its original class.
    """
    def __init__(self, root, n, depth):
        demand(n >= 0 and depth >= 0, 'negative dimension or cutoff')
        self.root = root = normalize(root, n)
        self.depth = depth
        self.cache = {}
        self.lines = {}
        self.runs = {}
        self.cost = {}
        self.start = None
        self.rank = 0
        if isinstance(root, bool):
            return
        support = {}
        for u in postorder(root):
            if isinstance(u, int):
                support[u] = u
                line = ((u, 0),)
            else:
                demand(isinstance(u.table, OrbitGate), 'expected explicit orbit gate')
                support[u] = sum(support[h] for h in u.children)
                line = (None if any(self.lines[h] is None for h in u.children)
                        else decision_list(u, support[u]))
            self.lines[u] = line
            if line is not None:
                self.runs[u] = split_runs(line)
                self.cost[u] = 1
            else:
                self.cost[u] = self.fill(self.initial(u))
        if self.lines[root] is None:
            self.start = self.initial(root)
        self.rank = self.cost[root]

    @staticmethod
    def initial(u):
        return u, (0,)*len(u.children), 0

    def actions(self, u, pos, relevant):
        for group in u.table.groups:
            choice = {}
            for flag in bits(group & relevant):
                j = flag.bit_length()-1
                h = u.children[j]
                if self.lines[h] is None:
                    kind, order = 'heavy', self.cost[h]
                elif len(self.lines[h]) == 1:
                    kind, order = 'literal', 0
                else:
                    runs = self.runs[h]
                    kind = runs[pos[j]][0][1]  # stop value 0 or 1
                    order = -(len(runs)-pos[j])
                if kind not in choice or order < choice[kind][0]:
                    choice[kind] = order, j
            for kind, (_, j) in choice.items():
                yield j, kind

    def solve(self, key):
        u, pos, spent = key
        zeros = sum(1 << j for j, v in enumerate(pos) if v == -1)
        ones = sum(1 << j for j, v in enumerate(pos) if v == -2)
        forced, relevant = u.table.residual(zeros, ones)
        if forced is not None:
            return 0, ('return', forced)
        if spent == self.depth:
            return 0, ('abort',)
        best = None
        for j, kind in self.actions(u, pos, relevant):
            h = u.children[j]
            after = [-1, -2]
            if kind in (0, 1) and pos[j]+1 < len(self.runs[h]):
                after[1-kind] = pos[j]+1
            low = u, replace(pos, j, after[0]), spent+1
            high = u, replace(pos, j, after[1]), spent+1
            a = yield low
            b = yield high
            if kind == 'heavy':
                offer = self.cost[h] + max(a, b)
                move = ('call', self.initial(h), low, high)
            elif kind == 'literal':
                offer = combine(a, b)
                move = ('test', self.lines[h][0][0], low, high)
            else:
                # A one-probe run might be cheaper after aborts. The same
                # upper certificate is safe and preserves the state bound.
                offer = max(1 + (a, b)[kind], (a, b)[1-kind])
                move = ('whole', self.runs[h][pos[j]], low, high)
            if best is None or offer < best[0]:
                best = offer, move
        demand(best is not None, 'missing move at a nonconstant gate')
        return best


def learn(n, size, epsilon, ask, *, max_classes=None, stats=None):
    """Return an explicit ordinary tree, with a fresh node at every occurrence."""
    d = depth_bound(n, size, epsilon)
    root = identify(n, size, ask, max_classes=max_classes, stats=stats)
    if root is None:
        return None
    plan = ClassPlan(root, n, d)
    if stats is not None:
        stats.update(rank_bound=plan.rank, states=len(plan.cache))
    return plan.write()
