"""Weighted-rank analysis is only a proof tool. This compiler uses no rank oracle.

It builds a finite table of local instructions, then follows both answers to
each raw test to produce an ordinary tree without shared nodes.
"""
from fractions import Fraction

import modules
from counts import CountTable
from trees import bits, ceil_log, demand, unfold


def combine(p, q):
    return max(p, q) + int(p == q)


def depth_bound(n, size, epsilon):
    demand(n >= 0 and size >= 1 and 0 < epsilon < 1, "invalid parameters")
    return min(n, 3 * (7 * ceil_log(size) + ceil_log(1 / Fraction(epsilon))))


def decision_list(root, variables):
    """Recognize rank one by peeling a literal forced by an extreme test.

    Each (i,b) terminates with output b when input i equals b. The last
    literal just returns its own value.
    """
    tests = []
    fixed = 0
    while variables:
        lo = fixed
        hi = fixed | variables
        for i in bits(variables):
            if not modules.evaluate(root, hi ^ i):
                stop = 0
                fixed |= i
            elif modules.evaluate(root, lo | i):
                stop = 1
            else:
                continue
            tests.append((i, stop))
            variables ^= i
            break
        else:
            return None
    return tuple(tests)


def list_next(line, t, b):
    if t + 1 == len(line) or b == line[t][1]:
        return -1 - b
    return t + 1


def gate_options(u, positions):
    ones = sum(1 << j for j, status in enumerate(positions) if status == -2)
    open_slots = [j for j, status in enumerate(positions) if status >= 0]
    flags = tuple(1 << j for j in open_slots)
    values = [u.table >> (ones | modules.place(x, flags)) & 1 for x in range(1 << len(flags))]
    if values[0] == values[-1]:
        return values[0], ()
    choices = [j for k, j in enumerate(open_slots)
               if any(y != values[x ^ (1 << k)] for x, y in enumerate(values))]
    return None, choices


def count_options(table, pos, counts, won):
    """Exact terminal and relevance tests on thresholds, including pinned slots."""
    k = table.k
    fixed = sum(1 << j for j, v in enumerate(pos[:k]) if v == -2)
    free = sum(1 << j for j, v in enumerate(pos[:k]) if v >= 0)
    lo = won + pos[k:].count(-2)
    hi = lo + sum(counts) + sum(v >= 0 for v in pos[k:])
    if lo >= table.limits[fixed]:
        return 1, (), False
    if hi < table.limits[fixed | free]:
        return 0, (), False
    relevant = 0
    common = False
    subset = free
    while True:
        pattern = fixed | subset
        t = table.limits[pattern]
        common |= lo < t <= hi
        for mask in bits(free ^ subset):
            # There must be an attainable common count that meets the new
            # threshold but falls strictly below the previous one.
            if max(lo, table.limits[pattern | mask]) < min(hi+1, t):
                relevant |= mask
        if not subset:
            break
        subset = (subset-1) & free
    indices = [i.bit_length()-1 for i in bits(relevant)]
    if common:
        indices.extend(j for j in range(k, len(pos)) if pos[j] >= 0)
    return None, indices, common


def replace(xs, j, new):
    return xs[:j] + (new,) + xs[j+1:]


class Plan:
    """Compile a read-once formula after propagating constants and projections."""

    def __init__(self, root, n, depth):
        demand(n >= 0 and depth >= 0, 'negative dimension or cutoff')
        root = modules.normalize(root, n)
        self.stop_rank = n + 1
        self.depth = depth
        self.lines = {}
        self.layouts = {}
        self.cache = {}
        self.root = root
        self.start = None
        self.rank = 0
        if isinstance(root, bool):
            return
        support = {}
        for g in modules.postorder(root):
            if isinstance(g, int):
                support[g] = g
                self.lines[g] = ((g, 0),)
            else:
                self.layouts[g] = self.layout(g)
                support[g] = sum(support[c] for c in g.children)
                if any(self.lines[c] is None for c in g.children):
                    self.lines[g] = None  # each child is a restriction
                else:
                    self.lines[g] = decision_list(g, support[g])
        if self.lines[root] is None:
            self.start = self.initial(root, 0, 0)
            self.rank = self.fill(self.start)
        else:
            self.rank = 1

    def layout(self, u):
        # Keep all distinguished slots and any non-pure common children
        # individually. The three indexed pools use any fixed internal order.
        pools = ([], [], [])  # AND, OR, literal
        if not isinstance(u.table, CountTable):
            return u.children, pools
        slots = list(u.children[:u.table.k])
        for h in u.children[u.table.k:]:
            line = self.lines[h]
            if line is None:
                slots.append(h)
            elif len(line) == 1:
                pools[2].append(line)
            elif all(stop == line[0][1] for _, stop in line[:-1]):
                pools[line[0][1]].append(line)
            else:
                slots.append(h)
        return tuple(slots), pools

    def initial(self, u, p, q):
        slots, pools = self.layouts[u]
        return (u, (0,) * len(slots), tuple(map(len, pools)), 0, 0, p, q)

    def solve(self, key):
        """Yield dependencies. Terminal costs p,q refer to the two continuations."""
        u, pos, counts, won, t, p, q = key
        slots, pools = self.layouts[u]
        if isinstance(u.table, CountTable):
            label, opts, common = count_options(u.table, pos, counts, won)
        else:
            label, opts = gate_options(u, pos)
            common = False
        if label is not None:
            return (p, q)[label], ('return', label)
        if t == self.depth:
            return 0, ('abort',)
        best = None
        if common:
            for kind, left in enumerate(counts):
                if not left:
                    continue
                rest = replace(counts, kind, left-1)
                low = u, pos, rest, won, t, p, q
                high = u, pos, rest, won+1, t, p, q
                a = yield low
                b = yield high
                # Evaluating an OR has a single 0 exit and >=2 exits to 1.
                # For an AND reverse the colors. Neither cost uses the length.
                cost = (max(a+1, b), max(a, b+1), combine(a, b))[kind]
                r = min(self.stop_rank, cost)
                if best is None or r < best[0]:
                    best = r, ('whole', pools[kind][-left], low, high)
        for j in opts:
            h = slots[j]
            line = self.lines[h]
            if line is None:
                low = u, replace(pos, j, -1), counts, won, t, p, q
                high = u, replace(pos, j, -2), counts, won, t, p, q
                a = yield low
                b = yield high
                child = self.initial(h, a, b)
                r = yield child
                move = ('call', child, low, high)
            else:
                i = line[pos[j]][0]
                low = u, replace(pos, j, list_next(line, pos[j], 0)), counts, won, t+1, p, q
                high = u, replace(pos, j, list_next(line, pos[j], 1)), counts, won, t+1, p, q
                a = yield low
                b = yield high
                r = min(self.stop_rank, combine(a, b))
                move = ('test', i, low, high)
            if best is None or r < best[0]:
                best = r, move
        demand(best is not None, "no legal action at nonconstant state")
        return best

    def fill(self, start):
        """An explicit stack evaluates each needed state only once."""
        tasks = [(start, self.solve(start))]
        value = None
        while tasks:
            key, gen = tasks[-1]
            try:
                child = gen.send(value)
            except StopIteration as stop:
                self.cache[key] = stop.value
                tasks.pop()
                value = stop.value[0]
            else:
                if child in self.cache:
                    value = self.cache[child][0]
                else:
                    tasks.append((child, self.solve(child)))
                    value = None
        return value

    def write(self):
        if isinstance(self.root, bool):
            return int(self.root)
        line = self.lines[self.root]
        if line is not None:
            def simple(state):
                k, d = state
                if k < 0:
                    return -k-1
                if d >= self.depth:
                    return 0
                return line[k][0], (list_next(line, k, 0), d+1), (list_next(line, k, 1), d+1)
            return unfold((0, 0), simple)

        def step(state):
            key, stack, d = state
            while True:
                if key[0] is None:
                    if d >= self.depth:
                        return 0
                    _, line, pos, low, high = key

                    def resume(answer):
                        j = list_next(line, pos, answer)
                        follow = (low, high)[answer] if j < 0 else (None, line, j, low, high)
                        return follow, stack, d+1

                    return line[pos][0], resume(0), resume(1)
                move = self.cache[key][1]
                if move[0] == 'whole':
                    _, line, low, high = move
                    key = (None, line, 0, low, high)
                elif move[0] == 'return':
                    if stack is None:
                        return move[1]
                    pair, stack = stack
                    key = pair[move[1]]
                elif move[0] == 'call':
                    key = move[1]
                    stack = (move[2:], stack)
                elif move[0] == 'abort' or d >= self.depth:
                    return 0
                else:
                    _, i, lo, hi = move
                    return i, (lo, stack, d+1), (hi, stack, d+1)
        return unfold((self.start, None, 0), step)


def learn(n, size, epsilon, ask, *, max_width=None, stats=None, counts=False):
    """Gate learner and capped compiler. No formula or input partition is needed."""
    depth = depth_bound(n, size, epsilon)
    root = modules.identify(n, size, ask, max_width=max_width, stats=stats, counts=counts)
    if root is None:
        return None
    plan = Plan(root, n, depth)
    if stats is not None:
        stats.update(rank=plan.rank, states=len(plan.cache))
    return plan.write()
