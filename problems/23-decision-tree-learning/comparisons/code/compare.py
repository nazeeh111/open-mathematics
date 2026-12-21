"""Exact membership learning of an increasing Boolean function by comparisons.

Inputs are nonnegative integers below 2**n. Coordinate i is bit i.
The only information from the target is a membership bit. No order,
width, witness list, or comparison tree is supplied to learner().
"""
from dataclasses import dataclass
from collections import deque
from itertools import product


def check(ok):
    if not ok:
        raise ValueError("failed invariant")


def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b


def chains(domain, compare):
    """Minimum chain partition by augmenting paths after breaking ties."""
    adj = {i: [j for j in bits(domain ^ i)
               if compare(i, j) and (i < j or not compare(j, i))]
           for i in bits(domain)}
    back = {}
    link = {}
    for start in bits(domain):
        pred = {}
        queue = deque([start])
        stop = False
        while queue and not stop:
            i = queue.popleft()
            for j in adj[i]:
                if j in pred:
                    continue
                pred[j] = i
                if j in back:
                    queue.append(back[j])
                    continue
                while j:
                    i = pred[j]
                    back[j] = i
                    j, link[i] = link.get(i, 0), j
                stop = True
                break
    out = []
    for head in bits(domain):
        if head not in back:
            chain = []
            while head:
                chain.append(head)
                head = link.get(head, 0)
            out.append(chain)
    check(sum(map(len, out)) == domain.bit_count())
    return out


@dataclass
class Log:
    calls: int = 0
    minterms: int = 0
    maxterms: int = 0
    width: int = 0
    passes: int = 0
    splits: int = 0
    peak_product: int = 0
    leaves: int = 0


class Discovery:
    def __init__(self, domain, oracle):
        self.all = domain
        self.oracle = oracle
        self.log = Log()
        self.known = (set(), set())
        self.agenda = deque()

    def ask(self, x):
        self.log.calls += 1
        return bool(self.oracle(x))

    def yes(self, b, x):
        return self.ask(x if b else self.all ^ x) == b

    def minimize(self, b, x):
        check(self.yes(b, x))
        for j in bits(x):
            if self.yes(b, x ^ j):
                x ^= j
        return x

    def add(self, b, c):
        if c not in self.known[b]:
            self.known[b].add(c)
            self.agenda.append((b, c))
            self.log.minterms = len(self.known[1])
            self.log.maxterms = len(self.known[0])
            return True
        return False

    def contained(self, b, x):
        return any((t & x) == t for t in self.known[b])

    def close(self):
        while self.agenda:
            b, c = self.agenda.popleft()
            for j in bits(c):
                for i in bits(self.all ^ c):
                    y = (c ^ j) | i
                    if not self.contained(b, y) and self.yes(b, y):
                        self.add(b, self.minimize(b, y))

    def compare(self, i, j):
        if i == j:
            return True
        for b in (False, True):
            for c in self.known[b]:
                if c & j and not c & i and not self.contained(b, (c ^ j) | i):
                    return False
        return True

    def certify(self, row, chain, exterior):
        # Parent nonconstant under this exterior input. Follow a child
        # to its first constant prefix. Freeze the other chains throughout.
        d, lo, off, _ = row
        while True:
            low = self.ask(exterior | lo)
            high = self.ask(exterior | (sum(chain) ^ off))
            if low == high:
                break
            check(d < len(chain))
            off |= chain[d]
            d += 1
        b = low
        x = (exterior | lo) if b else (self.all ^ (exterior | (sum(chain) ^ off)))
        c = self.minimize(b, x)
        if self.add(b, c):
            return None
        check((c & sum(chain)) == (lo if b else off))
        check(c & chain[d-1])
        return row[:3] + ((b, c),)

    def scan(self, order, rows):
        # Return the product truth table or a nonconstant prefix
        # together with one exterior assignment witnessing it.
        table = []
        for group in product(*rows):
            x = sum(r[1] for r in group)
            last = self.all ^ sum(r[2] for r in group)
            low, high = self.ask(x), self.ask(last)
            if low == high:
                table.append(low)
                continue
            check(not low and high)
            for j, chain in enumerate(order):
                mask = sum(chain)
                next_x = x | (last & mask)
                if self.ask(next_x):
                    return j, group[j], x & ~mask
                x = next_x
            raise ValueError("invalid membership answers")
        return table

    def attempt(self):
        self.close()
        order = chains(self.all, self.compare)
        self.log.passes += 1
        self.log.width = max(self.log.width, len(order))
        rows = [[(0, 0, 0, None)] for _ in order]
        size = 1
        while True:
            self.log.peak_product = max(self.log.peak_product, size)
            result = self.scan(order, rows)
            if isinstance(result, list):
                self.log.leaves = len(result)
                check(len(result) == size)
                return assemble(order, rows, result), self.log
            j, cell, exterior = result
            chain = order[j]
            d, ones, zeros, _ = cell
            t = chain[d]
            children = []
            for row in ((d+1, ones, zeros | t, None), (d+1, ones | t, zeros, None)):
                new = self.certify(row, chain, exterior)
                if new is None:
                    return None
                children.append(new)
            pos = rows[j].index(cell)
            size //= len(rows[j])
            rows[j][pos:pos+1] = children
            size *= len(rows[j])
            check(len({r[3] for r in rows[j]}) == len(rows[j]))
            self.log.splits += 1


def assemble(order, rows, labels):
    # Pair siblings from left to right, one chain at a time. Reuses
    # no subtrees in the result. All output tests are ordinary raw bits.
    for chain, leaves in reversed(list(zip(order, rows))):
        batch = []
        for start in range(0, len(labels), len(leaves)):
            stack = []
            for i, (d, *_) in enumerate(leaves):
                node = labels[start+i]
                while stack and stack[-1][0] == d:
                    d -= 1
                    node = (chain[d].bit_length()-1, stack.pop()[1], node)
                stack.append((d, node))
            check(len(stack) == 1 and stack[-1][0] == 0)
            batch.append(stack[0][1])
        labels = batch
    check(len(labels) == 1)
    return labels[0]


def learner(n, oracle):
    check(n >= 0)
    state = Discovery((1 << n)-1, oracle)
    while True:
        result = state.attempt()
        if result is not None:
            return result


def predict(tree, x):
    while type(tree) is not bool:
        j, left, right = tree
        tree = right if (x >> j & 1) else left
    return tree
