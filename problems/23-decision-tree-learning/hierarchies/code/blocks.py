"""Exact recovery by lifting new signed terms all the way to the root."""
from dataclasses import dataclass
from itertools import combinations
from core import (Expression, Oracle, bits, disagreement, require, run,
                  shrink, substitute, subs, support, word)


class Unsupported(Exception):
    """A genuine restriction has no composition or admitted test at this cap."""


@dataclass
class Instance:
    ask: Oracle
    domain: int
    base: int
    known: set

    def val(self, x):
        require(not x & ~self.domain)
        return self.ask(self.base | x)

    def anchor(self, i):
        # The two words p, p-i are a true edge in this restriction.
        b, c = min((b, c) for b, c in self.known if i & c)
        return word(b, self.domain, c) | i

    def mass(self):
        return sum(max(0, c.bit_count()-1) for _, c in self.known)

    def lift(self, child, new):
        b, c = new
        fixed = self.domain ^ child.domain
        favorable = fixed & (child.base if b else ~child.base)
        term = shrink(self.val, self.domain, word(b, self.domain, c | favorable))
        require(term[0] == b and term[1] & child.domain == c)
        require(term not in self.known, "a lifted term should be fresh")
        self.ask.events["lifted"] += 1
        return term


def enlarge(z, group, i, y, u):
    """Force one bit by moving y toward a fixed reference.

    This implementation uses only the two corners and row u. The
    double-change test needs one minimizing row, no graph algorithm.
    """
    p = z.anchor(i)
    ref = p & (z.domain ^ group)
    require(not y & group and not u & ~group)
    value = z.val(ref | u)
    require(value != z.val(y | u) and z.val(y) != z.val(y | group))
    while True:
        for j in bits(y ^ ref):
            x = y ^ j
            if z.val(x) == z.val(x | group):
                continue
            if z.val(x | u) == value:
                z.ask.events["edge"] += 1
                return j
            y = x
            z.ask.events["moves"] += 1
            break
        else:
            break
    rising = ref & ~y
    falling = y & ~ref
    require(rising and falling)

    def row(j):
        # Each selected two-bit change has constant value one.
        return sum(k for k in bits(falling) if z.val(y ^ j ^ k))

    deg, j, r = min((r.bit_count(), j, r)
                    for j in bits(rising) for r in (row(j),))
    if deg:
        z.ask.events["column"] += 1
        return r & -r
    z.ask.events["row"] += 1
    return j


def split(z, group, i):
    """Return two projected tasks on success or the next forced bit."""
    p = z.anchor(i)
    side = z.domain ^ group
    ref = p & side
    home = (p & group) ^ i
    inner = Instance(z.ask, group, z.base | ref, set())
    outer = Instance(z.ask, side | i, z.base | home, set())
    for b, c in sorted(z.known):
        a, e = c & group, c & side
        # Check the inside term by the same assignment on the two slices.
        if a:
            u = disagreement(inner.val, group, b, a)
            if u is not None:
                z.ask.events["internal"] += 1
                return enlarge(z, group, i, word(b, side, e), u)
            inner.known.add((b, a))

        rem = e | (i if a else 0)
        x = disagreement(outer.val, side | i, b, rem)
        if x is not None:
            y = x & side
            if not a or y == word(b, side, e):
                # Reference interior with the actual value at i.
                u = home | (x & i)
            else:
                u = word(b, group, a)
            z.ask.events["external"] += 1
            return enlarge(z, group, i, y, u)
        outer.known.add((b, rem))
    return inner, outer


def proper_split(z):
    for i, j in combinations(bits(z.domain), 2):
        group = i | j
        while group != z.domain:
            result = split(z, group, i)
            if type(result) is not int:
                z.ask.events["splits"] += 1
                return result
            require(result and not result & group)
            group |= result
    return None


def admissible(z, b, c, i):
    if i & c:
        return True
    for j in bits(c):
        if z.val(word(b, z.domain, (c ^ j) | i)) != b:
            return False
    return True


def constant(b):
    return Expression(((b, 0),))


def singletons(known):
    # OR of positive singletons or AND of negative ones.
    if not known:
        return constant(False)
    label = max(b for b, _ in known)
    mask = sum(c for b, c in known if b == label)
    out = constant(not label)
    for i in bits(mask):
        slots = support(out.terms) | i
        terms = tuple(sorted([(not label, slots)]+[(label, j) for j in bits(slots)]))
        if slots == i:
            out = Expression(terms)
        elif label:
            out = Expression(terms, i, out, constant(True))
        else:
            out = Expression(terms, i, constant(False), out)
    return out


def check(z, stream):
    accepted = set()
    for b, c in stream:
        require((b, c) not in accepted)
        z.ask.events["tested"] += 1
        x = disagreement(z.val, z.domain, b, c)
        if x is not None:
            term = shrink(z.val, z.domain, x)
            require(term not in z.known)
            z.ask.events["refuted"] += 1
            return term
        accepted.add((b, c))
    require(z.known <= accepted)
    return Expression(tuple(sorted(accepted)))


def selector_lists(i, children):
    terms = set()
    for a, child in enumerate(children):
        for b, c in child.terms:
            terms.add((b, c | (i if a == b else 0)))
    return tuple(sorted((b, c) for b, c in terms
                        if not any(b == y and d != c and d & c == d for y, d in terms)))


def table(z):
    terms = []
    for x in subs(z.domain):
        b = z.val(x)
        c = word(b, z.domain, x)
        if all(z.val(x ^ i) != b for i in bits(c)):
            terms.append((b, c))
    return Expression(tuple(sorted(terms)))


def attempt(z, limit):
    """Yield children to the stack. Return an expression or one new term."""
    events = z.ask.events
    events["calls"] += 1
    if z.val(0) == z.val(z.domain):
        return constant(z.val(0))
    if not z.mass():
        proposed = singletons(z.known)
        reply = check(z, proposed.terms)
        return reply if isinstance(reply, tuple) else proposed

    live = support(z.known)
    if live != z.domain:
        part = Instance(z.ask, live, z.base, z.known)
        for b, c in sorted(part.known):
            x = disagreement(part.val, live, b, c)
            if x is not None:
                events["redundant"] += 1
                return z.lift(part, shrink(part.val, live, x))
        events["drops"] += 1
        h = yield attempt(part, limit)
        if isinstance(h, tuple):
            return z.lift(part, h)
        reply = check(z, h.terms)
        return reply if isinstance(reply, tuple) else h

    pair = proper_split(z)
    if pair is not None:
        inner, outer = pair
        require(inner.mass()+outer.mass() <= z.mass())
        i = inner.domain & outer.domain
        a = yield attempt(inner, limit)
        if isinstance(a, tuple):
            return z.lift(inner, a)
        b = yield attempt(outer, limit)
        if isinstance(b, tuple):
            return z.lift(outer, b)
        reply = check(z, substitute(b.terms, {i: a.terms}))
        if isinstance(reply, tuple):
            events["false_split"] += 1
            return reply
        return Expression(reply.terms, -i, a, b)

    i = next((i for i in bits(z.domain)
              if all(admissible(z, b, c, i) for b, c in z.known)), None)
    if i is None:
        if z.domain.bit_count() > limit:
            raise Unsupported((z.domain, z.base))
        events["tables"] += 1
        return table(z)
    events["selectors"] += 1
    parts = [Instance(z.ask, z.domain ^ i, z.base | pin, set()) for pin in (0, i)]
    for b, c in z.known:
        parts[b if c & i else not b].known.add((b, c & ~i))
    require(sum(part.mass() for part in parts) <= z.mass())
    children = []
    for part in parts:
        answer = yield attempt(part, limit)
        if isinstance(answer, tuple):
            return z.lift(part, answer)
        children.append(answer)
    terms = selector_lists(i, children)
    require(z.known <= set(terms))
    for b, c in terms:
        if not admissible(z, b, c, i):
            require((b, c) not in z.known)
            events["false_selector"] += 1
            return b, c
    return Expression(terms, i, *children)


def identify(n, s, oracle, limit=None):
    """The default discovers a sufficient arity. Supply a cap to test a promise."""
    require(n >= 0 and s >= 1)
    ask = Oracle(oracle)
    z = Instance(ask, (1 << n)-1, 0, set())
    if limit is not None:
        require(limit >= 2)
    d = limit if limit is not None else 2
    while True:
        start = ask.events["calls"]
        ask.events["rounds"] += 1
        try:
            reply = run(attempt(z, d))
        except Unsupported:
            if limit is not None or d >= n:
                raise
            ask.events["raises"] += 1
            d += 1
            continue
        require(ask.events["calls"]-start <= 1+2*n*z.mass())
        if isinstance(reply, Expression):
            ask.events["cap"] = d
            return reply, ask
        require(reply not in z.known and len(z.known) < s)
        z.known.add(reply)
        ask.events["updates"] += 1
