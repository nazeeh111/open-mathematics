"""Scheduling short-certificate gates with integer prices.

The main entry point is learn(n, s, eps, oracle, d, k).  A returned tree
has no links to this solver, to the price states or to the oracle.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import ceil
from recover import identify, paid_depth
from core import Expression, bits, require, run, substitute, support
from scheduler import exact_mass
from scheduler import Plan, Probe, chain, cheap, literal, logical_gate, selector


def scale_factor(k):
    return 2*k*(22+(k-1).bit_length())


def scale_of(plan):
    return getattr(plan, "scale", 1)


def width(terms, b):
    return max((mask.bit_count() for sign, mask in terms if b == sign), default=0)


@dataclass(frozen=True)
class Market:
    gate: Expression
    children: dict
    prices: dict
    flipped: bool
    cap: int
    k: int
    start: int
    deferred: int = 0


@dataclass(frozen=True)
class State:
    market: Market
    unspent: dict
    known: int = 0
    ones: int = 0
    spent: int = 0

    def ask(self):
        """One decision, with as many intermediate price updates as needed."""
        m = self.market
        slots = support(m.gate.terms)
        free = slots ^ self.known
        value = m.gate.outputs(self.ones)
        if value == m.gate.outputs(self.ones | free):
            return value != m.flipped

        credit = self.unspent.copy()
        spent = self.spent
        while True:
            total = 0
            frequency = Counter()
            for b, mask in m.gate.terms:
                if b or mask & self.ones:
                    continue
                live = mask & free
                # A deferred price contributes to weight but cannot be spent.
                require(live & ~m.deferred)
                w = 1 << sum(credit[i] for i in bits(live))
                total += w
                for i in bits(live & ~m.deferred):
                    frequency[i] += w
            i = max(frequency, key=lambda j: (frequency[j], -j))
            require(m.k*frequency[i] >= total)
            paid = i in m.children
            if paid:
                require(credit[i] > 0)
                spent += 1
                credit[i] -= 1
                if credit[i]:
                    continue
            require(spent+int(not paid) <= m.cap)

            def response(answer):
                high = bool(answer) != m.flipped
                return State(m, credit, self.known | i,
                             self.ones | (i if high else 0),
                             spent+int(high and not paid))

            return Probe(m.children.get(i, i), m.flipped, response(False), response(True))


def weighted_gate(g, active, raw, k, log):
    # A positive width guarantee is used in the oriented coordinates.
    flip = width(g.terms, True) > k
    require(width(g.terms, not flip) <= k)
    new_lists = {}
    children, prices = {}, {}
    for j, h in active.items():
        if flip in h.free_labels:
            # The chosen fiber is a cube. After orienting, the slot
            # expands as an OR. All exposed inputs are fresh raw bits.
            new_lists[j] = h.terms
            for i in bits(h.raw):
                prices[i] = 0
        else:
            representative = h.raw & -h.raw
            new_lists[j] = ((True, representative), (False, representative))
            children[representative] = h
            prices[representative] = max(1, h.fee)
    terms = tuple(sorted((b != flip, c) for b, c in substitute(g.terms, new_lists)))
    require(width(terms, True) <= k and sum(prices) == support(terms))
    initial = sum(1 << sum(prices[i] for i in bits(c)) for b, c in terms if not b)
    require(initial >= 1)
    cap = 2*k*((initial-1).bit_length()+1)
    factor = scale_factor(k)
    coin = (cap+factor-1)//factor
    m = Market(Expression(terms), children, prices, flip, cap, k, initial)
    log["priced_gates"] += 1
    log["dual_gates"] += int(flip)
    log["priced_children"] += len(children)
    log["free_inputs"] += len(prices)-len(children)
    log["max_virtual_fee"] = max(log["max_virtual_fee"], cap)
    return Plan(State(m, prices), coin, raw, mode="weighted")


def build(g, env, d, k, horizon, log):
    if g.key < 0:
        log["bindings"] += 1
        h = yield build(g.low, env, d, k, horizon, log)
        local = {i: env[i] for i in bits(g.exterior())}
        local[-g.key] = h
        return (yield build(g.high, local, d, k, horizon, log))

    used = support(g.terms)
    active = {i: env[i] for i in bits(used)}
    if not active:
        return Plan(g.outputs(0), 0, 0, mode="constant", terms=g.terms)
    if len(active) == 1:
        return next(iter(active.values()))
    raw = sum(h.raw for h in active.values())
    full = tuple(substitute(g.terms, {i: h.terms for i, h in active.items()}))
    require(support(full) == raw)
    tests = chain(Expression(full), raw)
    if tests:
        log["chains"] += 1
        out = cheap(raw, tests)
    elif g.key:
        test = active.pop(g.key)
        low = yield build(g.low, active, d, k, horizon, log)
        high = yield build(g.high, active, d, k, horizon, log)
        out = selector(test, low, high, raw, log)
        out.scale = max(map(scale_of, (test, low, high)))
    elif len(active) <= d:
        out = logical_gate(g, active, raw, horizon, log)
        out.scale = max(map(scale_of, active.values()))
    else:
        out = weighted_gate(g, active, raw, k, log)
        out.scale = scale_factor(k) * max(map(scale_of, active.values()))
    out.terms = full
    return out


def next_probe(plan, known, x):
    """Follow known answers. A State is resumed locally, never stored in a leaf."""
    pending = []
    node = plan.root
    while node is not None:
        if isinstance(node, State):
            node = node.ask()
        elif type(node) is bool:
            if not pending:
                return node
            node = pending.pop().go(node)
        elif type(node.key) is int:
            if not (known & node.key):
                return node.key, node.guess
            node = node.go(x & node.key)
        else:
            pending.append(node)
            node = node.key.root
    return None


def unfold(plan, cutoff, budget):
    stack = [(0, 0, 0, 0)]
    trees = []
    maximum = missing = 0
    while stack:
        known, x, errors, joint = stack.pop()
        if joint:
            upper = trees.pop()
            trees.append((joint, trees.pop(), upper))
            continue
        maximum = max(maximum, errors)
        require(errors <= budget)
        answer = next_probe(plan, known, x)
        if type(answer) is bool:
            trees.append(answer)
        elif known.bit_count() == cutoff:
            trees.append(False)
            missing += 1
        else:
            require(answer is not None)
            i, guess = answer
            require(i & known == 0)
            stack.extend(((0, 0, 0, i),
                          (known | i, x | i, errors+int(not guess), 0),
                          (known | i, x, errors+int(guess), 0)))
    require(len(trees) == 1)
    return trees[0], maximum, Fraction(missing, 1 << cutoff)


def compile_tree(g, s, eps, d, k):
    if not support(g.terms):
        return g.outputs(0), {}
    require(0 < eps < 1 and s >= 2)
    margin = (ceil(2/Fraction(eps))-1).bit_length()
    height = paid_depth(g, d)
    budget = 9*(s-1).bit_length() * scale_factor(k)**height
    horizon = min(support(g.terms).bit_count(), 3*(budget+margin))
    env = {i: literal(i) for i in bits(support(g.terms))}
    log = Counter()
    p = run(build(g, env, d, k, horizon, log))
    require(set(p.terms) == set(g.terms))
    certified = scale_of(p)*p.fee
    require(certified <= budget)
    cutoff = min(horizon, 3*(certified+margin))
    result, mistakes, missed = unfold(p, cutoff, certified)
    require(missed <= Fraction(eps)/2)
    return result, dict(log=dict(log), height=height, horizon=horizon, cutoff=cutoff,
                        scale=scale_of(p), fee=p.fee, bound=certified, used=mistakes,
                        missing=exact_mass(missed))


def learn(n, s, eps, oracle, d=2, k=2):
    """Given a promised increasing function, return an ordinary tree and statistics."""
    require(0 < eps < 1)
    g, ask = identify(n, s, oracle, d, k)
    tree, info = compile_tree(g, s, eps, d, k)
    return tree, dict(oracle=dict(ask.events), compiler=info)
