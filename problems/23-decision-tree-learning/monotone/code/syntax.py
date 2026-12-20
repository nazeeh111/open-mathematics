"""Increasing, disjoint Boolean formulas with arbitrary small and threshold gates.

A Node is a variable, a threshold with parameter k, or an explicit truth
table (integer with bit j giving the value at assignment j). All bit masks
are little-endian. Gate tables are used only at bounded arity.
"""
from functools import lru_cache


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def rows(mask):
    x = 0
    while True:
        yield x
        if x == mask:
            break
        x = (x-mask) & mask


def demand(test):
    if not test:
        raise ValueError("invalid formula or certificate")


def flag(table, j):
    return bool(table >> j & 1)


def column(i, m):
    return sum(1 << j for j in range(1 << m) if j >> i & 1)


def full(m):
    return (1 << (1 << m))-1


def essential(table, m):
    # Compare adjacent rows, simultaneously over all edges of each type.
    return all(((table ^ (table >> (1 << i))) & (full(m) ^ column(i, m)))
               for i in range(m))


def increasing(table, m):
    return all(not ((table >> (1 << i)) ^ full(m)) & table & (full(m) ^ column(i, m))
               for i in range(m))


def stackorder(root):
    stack = [root]
    out = []
    while stack:
        v = stack.pop()
        out.append(v)
        stack.extend(v.children)
    return reversed(out)


class Node:
    __slots__ = ("children", "support", "k", "table", "sequence")

    def __init__(self, children, k=0, table=0, literal=0):
        self.children = tuple(children)
        self.k = k
        self.table = table
        self.support = literal
        self.sequence = None
        if not self.children:
            demand(literal > 0 and literal.bit_count() == 1)
        for g in self.children:
            demand(not g.support & self.support)
            self.support |= g.support

    def op(self):
        if self.children:
            if self.k == 1:
                return "or"
            if self.k == len(self.children):
                return "and"
        return None

    def apply(self, y):
        return y.bit_count() >= self.k if self.k else flag(self.table, y)

    def __call__(self, x):
        if self.sequence is None:
            self.sequence = tuple(stackorder(self))
        value = {}
        for v in self.sequence:
            if not v.children:
                value[v] = bool(v.support & x)
            elif v.k:
                value[v] = sum(value[g] for g in v.children) >= v.k
            else:
                value[v] = v.apply(sum(value[g] << i for i, g in enumerate(v.children)))
        return value[self]

    def pivot(self, child):
        """Pins the other inputs of a gate so this child passes through."""
        j = self.children.index(child)
        m = len(self.children)
        if self.k:
            return sum(g.support for g in
                       [a for a in self.children if a is not child][:self.k-1])
        for y in rows(((1 << m)-1) ^ (1 << j)):
            if self.apply(y) != self.apply(y | (1 << j)):
                return sum(g.support for i, g in enumerate(self.children) if y >> i & 1)
        raise ValueError("irrelevant child")


def variable(b):
    return Node((), literal=b)


def threshold(k, gs):
    gs = tuple(gs)
    demand(1 <= k <= len(gs))
    if len(gs) == 1:
        return gs[0]
    mode = "or" if k == 1 else "and" if k == len(gs) else None
    if mode is None:
        return Node(gs, k)
    out = []
    for child in gs:
        if child.op() == mode:
            out.extend(child.children)
        else:
            out.append(child)
    return Node(out, 1 if mode == "or" else len(out))


def join(mode, gs):
    return threshold(1 if mode == "or" else len(gs), gs)


@lru_cache(maxsize=4096)
def decompose(table, m):
    """Return a threshold, or a module decomposition, or a prime gate."""
    demand(essential(table, m) and increasing(table, m))
    k = min(j.bit_count() for j in range(1 << m) if flag(table, j))
    if all(flag(table, j) == (j.bit_count() >= k) for j in range(1 << m)):
        return k
    universe = (1 << m)-1
    for block in range(1, universe):
        p = block.bit_count()
        if p < 2:
            continue
        outside = universe ^ block
        views = []
        reduced = None
        for u in rows(outside):
            v = sum(int(flag(table, u | x)) << i for i, x in enumerate(rows(block)))
            if v and v != full(p):
                if reduced is not None and reduced != v:
                    break
                reduced = v
            views.append(v)
        else:
            demand(reduced is not None)
            outer = sum((3 if v == full(p) else 2 if v else 0) << (2*i)
                        for i, v in enumerate(views))
            return block, reduced, outer
    return None


def gate(table, gs):
    """Normalize an explicitly tabulated gate by decomposing its modules."""
    gs = tuple(gs)
    if len(gs) == 1:
        demand(table == 2)
        return gs[0]
    answer = decompose(table, len(gs))
    if answer is None:
        return Node(gs, table=table)
    if type(answer) is int:
        return threshold(answer, gs)
    block, inside, outer = answer
    part = gate(inside, [t for j, t in enumerate(gs) if block >> j & 1])
    return gate(outer, [part] + [t for j, t in enumerate(gs) if not block >> j & 1])


def rebuild(v, gs):
    return threshold(v.k, gs) if v.k else gate(v.table, gs)


def dual(root):
    duals = {}
    for v in stackorder(root):
        gs = [duals[g] for g in v.children]
        m = len(gs)
        if not m:
            duals[v] = v
        elif v.k:
            duals[v] = threshold(1+m-v.k, gs)
        else:
            table = sum(int(not v.apply(((1 << m)-1) ^ i)) << i for i in range(1 << m))
            duals[v] = gate(table, gs)
    return duals[root]


def replace(root, at, new):
    parts = {}
    for v in stackorder(root):
        if v is at:
            parts[v] = new
        elif (v.support & at.support) == at.support:
            parts[v] = rebuild(v, [parts[g] for g in v.children])
        else:
            parts[v] = v
    return parts[root]


def exposure(root, at):
    """Exterior mask to make the whole root read one specified node."""
    y = 0
    while root is not at:
        child = next(g for g in root.children if g.support & at.support)
        y |= root.pivot(child)
        root = child
    return y
