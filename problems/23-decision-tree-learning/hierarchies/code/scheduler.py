"""Predicted-answer strategies for a recovered hierarchy.

A Plan is an implicit acyclic computation. Probe asks a raw bit or calls a
Plan. Predictions apply only to raw probes. No input to the comparator
or oracle is available at execution time.
"""
from dataclasses import dataclass
from decimal import Decimal
from math import ceil
from fractions import Fraction
from core import Expression, bits, require, run, substitute, support


@dataclass(eq=False)
class Probe:
    key: object
    guess: bool
    low: object
    high: object

    def go(self, answer):
        return self.high if answer else self.low


@dataclass(eq=False)
class Plan:
    root: object
    fee: int
    raw: int
    chain: tuple = ()
    free_labels: tuple = ()
    mode: str = ""
    terms: tuple = ()


def chain(g, raw):
    """A sequence of (test, exit value) pairs and a final literal."""
    lo, hi = 0, raw
    out = []
    while (hi ^ lo).bit_count() > 1:
        for bit in bits(hi ^ lo):
            if g.outputs(lo | bit):
                out.append((bit, True))
                hi ^= bit
                break
            if not g.outputs(hi ^ bit):
                out.append((bit, False))
                lo |= bit
                break
        else:
            return ()
    require(not g.outputs(lo) and g.outputs(hi))
    return tuple(out)+((lo ^ hi, None),)


def cheap(raw, tests):
    if len(tests) == 1:
        free = (False, True)
    else:
        free = tuple(b for b in (False, True) if all(y != b for _, y in tests[:-1]))
    node = Probe(tests[-1][0], bool(free and free[0]), False, True)
    for i, b in reversed(tests[:-1]):
        node = Probe(i, not b, node, True) if b else Probe(i, True, False, node)
    return Plan(node, 1, raw, tests, free, "chain")


def schedule(g, plans, horizon, stats, pin=0):
    """Optimal fee with arbitrary interleaving of cheap chain prefixes."""
    slots = tuple(plans)
    zero, one = -1, -2
    first = horizon, tuple(zero if j == pin else 0 for j in slots)
    rows = {}

    def moves(life, cell):
        for p, j in enumerate(slots):
            c = cell[p]
            if c < 0:
                continue
            h = plans[j]
            lo, hi = zero, one
            if h.chain:
                key, exit_bit = h.chain[c]
                if exit_bit is True:
                    lo = c+1
                if exit_bit is False:
                    hi = c+1
            else:
                key = h

            def goto(v):
                return life-1, cell[:p]+(v,)+cell[p+1:]

            yield key, goto(lo), goto(hi)

    # The graph is acyclic by life. A state records pending chain
    # lengths, not the identities of all raw variables already seen.
    stack = [(first, False)]
    while stack:
        state, again = stack.pop()
        if state in rows:
            continue
        life, cell = state
        if not again:
            lo = sum(j for j, v in zip(slots, cell) if v == one)
            hi = sum(j for j, v in zip(slots, cell) if v != zero)
            b = g.outputs(lo)
            if b == g.outputs(hi):
                rows[state] = 0, b
            elif not life:
                rows[state] = 0, None
            else:
                stack.append((state, True))
                for _, u, v in moves(life, cell):
                    if u not in rows:
                        stack.append((u, False))
                    if v not in rows:
                        stack.append((v, False))
            continue
        best = None
        for key, u, v in moves(life, cell):
            a, l = rows[u]
            b, r = rows[v]
            if type(key) is int:
                guess = b > a
                fee = max(a+int(guess), b+int(not guess))
            else:
                guess = False
                fee = key.fee+max(a, b)
            if best is None or fee < best[0]:
                best = fee, Probe(key, guess, l, r)
        require(best is not None)
        rows[state] = best
    stats["dp_states"] += len(rows)
    stats["dp_plans"] += 1
    return rows[first]


def enabling(g, plans, j):
    """Pins in the whole enabling fiber if this is a cheap subcube."""
    full = sum(plans) ^ j
    pos = [c ^ j for b, c in g.terms if b and c & j]
    neg = [c ^ j for b, c in g.terms if not b and c & j]
    on = off = full
    seen = False
    for p in pos:
        for q in neg:
            if not p & q:
                on &= p
                off &= q
                seen = True
    require(seen and not (on & off))
    if not g.outputs(on | j) or g.outputs(full ^ off):
        return None
    pins = []
    for i in bits(on | off):
        h = plans[i]
        b = bool(i & on)
        if b not in h.free_labels:
            return None
        pins.extend((k, b) for k in bits(h.raw))
    return pins


def logical_gate(g, plans, raw, horizon, stats):
    fee, root = schedule(g, plans, horizon, stats)
    mode = "interleaved"
    for j, h in plans.items():
        if h.chain:
            continue
        pins = enabling(g, plans, j)
        if pins is None:
            continue
        stats["eligible"] += 1
        score, failure = schedule(g, plans, horizon, stats, j)
        bound = max(h.fee, 1+score)
        if bound < fee:
            success = h.root
            for k, b in reversed(pins):
                success = (Probe(k, True, failure, success) if b
                           else Probe(k, False, success, failure))
            root = success
            mode = "pins"
            fee = bound
    stats["winning_pins"] += int(mode == "pins")
    return Plan(root, fee, raw, mode=mode)


def choose(test, low, high, raw):
    """A literal can be predicted separately at each use."""
    if len(test.chain) == 1:
        guess = high.fee > low.fee
        root = Probe(test.raw, guess, low.root, high.root)
        fee = max(low.fee+int(guess), high.fee+int(not guess))
    else:
        root = Probe(test, False, low.root, high.root)
        fee = max(low.fee+(0 if False in test.free_labels else test.fee),
                  high.fee+(0 if True in test.free_labels else test.fee))
    return Plan(root, fee, raw, mode="selector")


def selector(test, low, high, raw, stats):
    """If only one side is live and is a cheap chain, evaluate it first."""
    require(not test.raw & (low.raw | high.raw))
    stats["decisions"] += 1
    if not test.chain:
        if not low.raw and high.chain:
            require(low.root is False)
            stats["reordered"] += 1
            return choose(high, low, test, raw)
        if low.chain and not high.raw:
            require(high.root is True)
            stats["reordered"] += 1
            return choose(low, test, high, raw)
        if not low.raw and not high.raw:
            require(low.root is False and high.root is True)
            return test
    return choose(test, low, high, raw)


def literal(i):
    result = cheap(i, ((i, None),))
    result.terms = ((False, i), (True, i))
    return result


def build(g, env, horizon, stats):
    """Bind disjoint child functions; share these objects between alternatives."""
    if g.key < 0:
        stats["bindings"] += 1
        inner = yield build(g.low, env, horizon, stats)
        local = {j: env[j] for j in bits(g.exterior())}
        local[-g.key] = inner
        outer = yield build(g.high, local, horizon, stats)
        return outer
    active = {j: env[j] for j in bits(support(g.terms))}
    if not active:
        return Plan(g.outputs(0), 0, 0, mode="constant", terms=g.terms)
    if len(active) == 1:
        return next(iter(active.values()))
    raw = sum(h.raw for h in active.values())
    full = tuple(substitute(g.terms, {j: h.terms for j, h in active.items()}))
    require(support(full) == raw)
    ch = chain(Expression(full), raw)
    if ch:
        stats["chains"] += 1
        plan = cheap(raw, ch)
    elif g.key:
        test = active.pop(g.key)
        low = yield build(g.low, active, horizon, stats)
        high = yield build(g.high, active, horizon, stats)
        plan = selector(test, low, high, raw, stats)
    else:
        plan = logical_gate(g, active, raw, horizon, stats)
    plan.terms = full
    return plan


def construct(g, horizon, stats):
    env = {i: literal(i) for i in bits(support(g.terms))}
    result = run(build(g, env, horizon, stats))
    require(set(result.terms) == set(g.terms))
    return result


def next_test(plan, known, x):
    """Replay a path without expanding a shared plan or repeating tests."""
    current = plan.root
    stack = []
    while current is not None:
        if type(current) is bool:
            if not stack:
                return current
            current = stack.pop().go(current)
        elif type(current.key) is int:
            if not known & current.key:
                return current.key, current.guess
            current = current.go(x & current.key)
        else:
            stack.append(current)
            current = current.key.root
    return None


def exact_mass(value):
    """Report a nonnegative rational without limiting the number of digits."""
    numerator = str(Decimal(value.numerator))
    if value.denominator == 1:
        return numerator
    return numerator + "/" + str(Decimal(value.denominator))


def expand(plan, horizon):
    pending = [(0, 0, 0, 0)]
    formed = []
    worst = lost = 0
    while pending:
        known, x, mistakes, joint = pending.pop()
        if joint:
            r = formed.pop()
            formed.append((joint, formed.pop(), r))
            continue
        worst = max(worst, mistakes)
        require(mistakes <= plan.fee)
        t = next_test(plan, known, x)
        if type(t) is bool:
            formed.append(t)
        elif known.bit_count() == horizon:
            formed.append(False)
            lost += 1
        else:
            require(t is not None, "premature cutoff")
            bit, guess = t
            require(not bit & known)
            pending.extend(((0, 0, 0, bit),
                            (known | bit, x | bit, mistakes+int(not guess), 0),
                            (known | bit, x, mistakes+int(guess), 0)))
    require(len(formed) == 1)
    return formed[0], worst, Fraction(lost, 1 << horizon)


def compile_tree(g, s, eps):
    from collections import Counter
    stats = Counter()
    if not support(g.terms):
        return g.outputs(0), {}
    require(0 < eps < 1 and s >= 2)
    margin = (ceil(2/Fraction(eps))-1).bit_length()
    cap = 9*(s-1).bit_length()
    budget = 3*(cap+margin)
    plan = construct(g, budget, stats)
    require(plan.fee <= cap)
    # The certificate also permits this smaller stopping depth.
    # The abstract scheduler still has its original, larger horizon.
    cut = min(plan.raw.bit_count(), 3*(plan.fee+margin))
    tree, worst, lost = expand(plan, cut)
    require(lost <= Fraction(eps)/2)
    return tree, dict(fee=plan.fee, used=worst, cutoff=cut, unresolved=exact_mass(lost),
                      **stats)


def learn(n, s, eps, oracle, limit=None):
    """Entry point. An unknown monotone target is given only as a callback."""
    from blocks import identify
    g, ask = identify(n, s, oracle, limit)
    tree, stats = compile_tree(g, s, eps)
    return tree, dict(queries=dict(ask.events), conversion=stats)
