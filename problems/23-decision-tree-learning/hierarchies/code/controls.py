"""Learn batches by separating pairs of opposite minimal certificates.

Use 'terminals=False' to learn an *exact* ordinary tree with no formula
routine as a fallback. The cap bounds the number of bits tested together.
"""
from collections import Counter
from dataclasses import dataclass

from blocks import Instance, Unsupported, check, identify
from core import (Oracle, bits, disagreement, require, run, shrink, subs,
                  support, word)
from scheduler import compile_tree


def pairs(terms):
    """All pivotal pairs. They intersect at exactly one coordinate."""
    pos = sorted(c for b, c in terms if b)
    neg = sorted(c for b, c in terms if not b)
    for p in pos:
        for q in neg:
            j = p & q
            if j.bit_count() == 1:
                yield p, q, j


def missing(z):
    """Any live task without a listed pair supplies a fresh term."""
    x = 0
    for i in bits(z.domain):
        if z.val(x | i):
            p = shrink(z.val, z.domain, x | i)
            q = shrink(z.val, z.domain, x)
            require(p[0] and not q[0] and p[1] & q[1] == i)
            if p not in z.known:
                return p
            require(q not in z.known)
            return q
        x |= i
    raise ValueError("expected both labels")


class Closure:
    def __init__(self, z, terms):
        self.z = z
        self.pairs = tuple(pairs(terms))
        self.row = {}

    def swaps(self, b, c, i):
        k = b, c, i
        if k not in self.row:
            self.row[k] = sum(j for j in bits(c)
                              if self.z.val(word(b, self.z.domain, (c ^ j) | i)) == b)
        return self.row[k]

    def violation(self, group):
        for p, q, j in self.pairs:
            if not group & j:
                for i in bits(group & ~(p | q)):
                    possible = self.swaps(True, p, i) | self.swaps(False, q, i)
                    if not possible & ~group:
                        return j, p, q
        return None

    def grow(self, seed, cap):
        group = seed
        while group.bit_count() <= cap:
            fail = self.violation(group)
            if fail is None:
                return group
            group |= fail[0]
        return None

    def first(self, cap):
        for seed in bits(self.z.domain):
            group = self.grow(seed, cap)
            if group is not None:
                return group
        raise Unsupported((self.z.domain, self.z.base))


def project(z, group, x):
    """A term may be retained in multiple cells, a pivotal pair in at most one."""
    free = z.domain ^ group
    child = Instance(z.ask, free, z.base | x, set())
    for b, c in z.known:
        if c & (group ^ x if b else x):
            continue
        r = c & free
        if disagreement(child.val, free, b, r) is None:
            child.known.add((b, r))
    return child


@dataclass
class Solution:
    terms: tuple
    tree: object


def branch(group, cells):
    """Create a full tree over group with one child tree per assignment."""
    remaining = group
    rows = {x: h.tree for x, h in cells.items()}
    for i in bits(group):
        remaining ^= i
        rows = {x: (i, rows[x], rows[x | i]) for x in subs(remaining)}
    return rows[0]


def collect(z, group, cells):
    terms = set()
    for x, h in cells.items():
        for b, c in h.terms:
            r = c | word(b, group, x)
            if disagreement(z.val, z.domain, b, r) is None:
                terms.add((b, r))
    require(z.known <= terms)
    return tuple(sorted(terms))


def task(z, s, eps, cap, terminals, log):
    log["calls"] += 1
    if z.val(0) == z.val(z.domain):
        b = z.val(0)
        return Solution(((b, 0),), b)
    candidates = Closure(z, z.known)
    if not candidates.pairs:
        log["new_pair"] += 1
        return missing(z)
    live = support(z.known)
    if live != z.domain:
        part = Instance(z.ask, live, z.base, z.known)
        for b, c in sorted(z.known):
            x = disagreement(part.val, live, b, c)
            if x is not None:
                return z.lift(part, shrink(part.val, live, x))
        out = yield task(part, s, eps, cap, terminals, log)
        if isinstance(out, tuple):
            return z.lift(part, out)
        reply = check(z, out.terms)
        return reply if isinstance(reply, tuple) else out

    if terminals:
        # The inner learner forgets the present lists, but each of its
        # requests is a single membership query to the original target.
        try:
            h, _ = identify(z.domain.bit_length(), s, lambda x: z.val(x & z.domain),
                            limit=max(2, cap))
        except Unsupported:
            log["terminal_miss"] += 1
        else:
            require(z.known <= set(h.terms))
            tree, _ = compile_tree(h, s, eps)
            log["terminal_success"] += 1
            return Solution(h.terms, tree)

    group = candidates.first(cap)
    log["batches"] += 1
    log["widest"] = max(log["widest"], group.bit_count())
    children = {x: project(z, group, x) for x in subs(group)}
    child_sum = sum(sum(1 for _ in pairs(t.known)) for t in children.values())
    require(child_sum <= len(candidates.pairs))
    log["pivotal"] += len(candidates.pairs)
    log["projected"] += child_sum
    cells = {}
    for x, part in children.items():
        out = yield task(part, s, eps, cap, terminals, log)
        if isinstance(out, tuple):
            return z.lift(part, out)
        cells[x] = out
    terms = collect(z, group, cells)
    bad = Closure(z, terms).violation(group)
    if bad:
        _, p, q = bad
        log["rejected"] += 1
        require((True, p) not in z.known or (False, q) not in z.known)
        return (True, p) if (True, p) not in z.known else (False, q)
    return Solution(terms, branch(group, cells))


def learn(n, s, eps, oracle, limit=None, terminals=True):
    """Automatic cap search. Return exact term lists even for approximate trees."""
    require(n >= 0 and s >= 1 and 0 < eps < 1)
    if limit is not None:
        require(limit >= 1)
    ask = Oracle(oracle)
    z = Instance(ask, (1 << n)-1, 0, set())
    log = Counter()
    cap = limit or 1
    while True:
        log["rounds"] += 1
        before = log["calls"]
        try:
            result = run(task(z, s, eps, cap, terminals, log))
        except Unsupported:
            if limit is not None or cap >= n:
                raise
            cap += 1
            continue
        require(log["calls"]-before <= 1+n*s*s*(1 << cap))
        if isinstance(result, Solution):
            log["cap"] = cap
            return result, dict(log=log, oracle=ask.events)
        require(result not in z.known and len(z.known) < s)
        z.known.add(result)
        log["updates"] += 1
