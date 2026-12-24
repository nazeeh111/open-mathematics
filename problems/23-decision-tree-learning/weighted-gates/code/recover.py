"""Exact recovery of a hidden hierarchy with bounded DNF and CNF gates.

Use one-hot masks and the monotone membership interface of the
disjoint-substitution paper.  The output stores an exact signed term
list for each accepted subproblem.  Candidate gates are verified only
after checking that they respect all protected terms.
"""
import sys
from collections import deque
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "hierarchies" / "code"))
from core import Expression, Oracle, bits, disagreement, require, run, shrink
from core import substitute, support, word
from blocks import Instance, Unsupported, admissible, check, constant
from blocks import proper_split, selector_lists, singletons, table


def covers(universe, edges, cap):
    """Up to cap minimal transversals, via neighboring maximal independent sets.

    Every call at the next rank is capped independently. Iterators here
    are replaced by an explicit stack, even when the input width is large.
    """
    if not edges:
        return (0,)
    if 0 in edges:
        return ()

    def complete(mask):
        for x in bits(universe & ~mask):
            proposed = mask | x
            if all(e & ~proposed for e in edges):
                mask = proposed
        return mask

    start = complete(0)
    seen = {start}
    queue = deque([start])
    while queue and len(seen) < cap:
        active = queue.popleft()
        for x in bits(universe ^ active):
            link = {e ^ x for e in edges if e & x and not e & ~(active | x)}
            require(link)
            for deleted in (yield covers(active, link, cap)):
                end = complete((active ^ deleted) | x)
                require(active & ~end == deleted)
                if end not in seen:
                    seen.add(end)
                    queue.append(end)
                if len(seen) == cap:
                    break
            if len(seen) == cap:
                break
    return tuple(sorted(universe ^ x for x in seen))


def narrow(z, k, bound):
    """Try the two possible polarities of the small terms."""
    events = z.ask.events
    slots = list(bits(z.domain))
    for b in (True, False):
        if any(c.bit_count() > k for t, c in z.known if t == b):
            events["too_long"] += 1
            continue
        edges = set()
        for length in range(1, min(k, len(slots))+1):
            for pins in combinations(slots, length):
                mask = sum(pins)
                if any(c & mask == c for c in edges):
                    continue
                if z.val(word(b, z.domain, mask)) == b:
                    edges.add(mask)
        events["bounded_scans"] += 1
        if any(not any(e & c == i for e in edges)
               for side, c in z.known if side != b for i in bits(c)):
            events["missing_pin"] += 1
            continue
        # An opposite term hits every edge automatically. The test
        # just above checks that each pin in it is necessary.
        other = run(covers(z.domain, edges, bound+1))
        events["dual_calls"] += 1
        events["dual_cap"] += int(len(other) == bound+1)
        terms = [(b, x) for x in sorted(edges)]+[(not b, c) for c in other]
        out = check(z, terms)
        if isinstance(out, tuple):
            events["failed_width"] += 1
        else:
            events["dnf" if b else "cnf"] += 1
        return out
    raise Unsupported(("width", z.domain, z.base))


def attempt(z, d, k, bound):
    """Inherit the signed projections in hierarchies/code/blocks.py."""
    events = z.ask.events
    events["calls"] += 1
    if z.val(0) == z.val(z.domain):
        return constant(z.val(0))
    if not z.mass():
        trial = singletons(z.known)
        result = check(z, trial.terms)
        return result if isinstance(result, tuple) else trial
    live = support(z.known)
    if live != z.domain:
        small = Instance(z.ask, live, z.base, z.known)
        for b, c in sorted(z.known):
            u = disagreement(small.val, live, b, c)
            if u is not None:
                return z.lift(small, shrink(small.val, live, u))
        candidate = yield attempt(small, d, k, bound)
        if isinstance(candidate, tuple):
            return z.lift(small, candidate)
        result = check(z, candidate.terms)
        return result if isinstance(result, tuple) else candidate

    pair = proper_split(z)
    if pair is not None:
        inner, outer = pair
        require(inner.mass()+outer.mass() <= z.mass())
        j = inner.domain & outer.domain
        a = yield attempt(inner, d, k, bound)
        if isinstance(a, tuple):
            return z.lift(inner, a)
        b = yield attempt(outer, d, k, bound)
        if isinstance(b, tuple):
            return z.lift(outer, b)
        out = check(z, substitute(b.terms, {j: a.terms}))
        if isinstance(out, tuple):
            events["false_split"] += 1
            return out
        return Expression(out.terms, -j, a, b)

    j = next((j for j in bits(z.domain)
              if all(admissible(z, b, c, j) for b, c in z.known)), None)
    if j is None:
        if z.domain.bit_count() > d:
            return narrow(z, k, bound)
        events["tables"] += 1
        return table(z)
    parts = [Instance(z.ask, z.domain ^ j, z.base | pin, set()) for pin in (0, j)]
    for b, c in z.known:
        parts[b if c & j else not b].known.add((b, c & ~j))
    require(sum(part.mass() for part in parts) <= z.mass())
    children = []
    for part in parts:
        value = yield attempt(part, d, k, bound)
        if isinstance(value, tuple):
            return z.lift(part, value)
        children.append(value)
    terms = selector_lists(j, children)
    require(z.known <= set(terms))
    for b, c in terms:
        if not admissible(z, b, c, j):
            require((b, c) not in z.known)
            events["false_selector"] += 1
            return b, c
    return Expression(terms, j, *children)


def identify(n, s, oracle, d, k):
    """Recover an exact display. No bound on paid height is needed."""
    require(n >= 0 and s >= 1 and d >= 2 and k >= 2)
    ask = Oracle(oracle)
    z = Instance(ask, (1 << n)-1, 0, set())
    while True:
        before = ask.events["calls"]
        ask.events["rounds"] += 1
        out = run(attempt(z, d, k, s))
        require(ask.events["calls"]-before <= 1+2*n*z.mass())
        if isinstance(out, Expression):
            return out, ask
        require(out not in z.known and len(z.known) < s)
        z.known.add(out)
        ask.events["updates"] += 1


def paid_depth(g, d):
    """Maximum number of large narrow gates along a dependency path."""
    def visit(t, depths):
        if t.key < 0:
            cost = yield visit(t.low, depths)
            local = {i: depths[i] for i in bits(t.exterior())}
            local[-t.key] = cost
            return (yield visit(t.high, local))
        if t.key:
            a = yield visit(t.low, depths)
            b = yield visit(t.high, depths)
            return max(a, b, depths[t.key])
        bits_used = support(t.terms)
        return (max((depths[i] for i in bits(bits_used)), default=0)
                + int(bits_used.bit_count() > d))
    return run(visit(g, {i: 0 for i in bits(support(g.terms))}))


def branching(g, d):
    """Compute minimum charged height on the recovered syntax.

    A preferred slot at a large gate adds no unit along its path.
    """
    def visit(t, heights):
        if t.key < 0:
            cost = yield visit(t.low, heights)
            local = {i: heights[i] for i in bits(t.exterior())}
            local[-t.key] = cost
            return (yield visit(t.high, local))
        if t.key:
            a = yield visit(t.low, heights)
            b = yield visit(t.high, heights)
            return max(a, b, heights[t.key])
        values = sorted((heights[j] for j in bits(support(t.terms))), reverse=True)
        if len(values) > d:
            return max(values[0], values[1]+1)
        return max(values, default=0)
    return run(visit(g, {i: 0 for i in bits(support(g.terms))}))
