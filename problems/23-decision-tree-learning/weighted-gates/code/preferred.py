"""Charge at most one child at the full scale at each large gate.

This module shares the recovery and the integer weight updates with the
bounded-depth implementation. A recursive call returns an implicit plan.
Its terminal expansion copies every occurrence to a fresh tree node.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import ceil

from prices import Market, State, scale_of, unfold, width
from recover import branching, identify
from core import Expression, bits, require, run, substitute, support
from scheduler import exact_mass
from scheduler import (Plan, Probe, chain, cheap, enabling, literal, logical_gate,
                       selector)


def factor(k):
    return 4*k*(22+9*(k-1).bit_length())


def ceiling(x, y):
    return (x+y-1)//y


def reduce_terms(terms, fixed, ones):
    """Project both lists with an actual assignment and minimize each sign."""
    require(not ones & ~fixed)
    result = set()
    for b, c in terms:
        if not c & (fixed ^ ones if b else ones):
            result.add((b, c & ~fixed))
    return tuple(sorted((b, c) for b, c in result if not any(
        a == b and d != c and not d & ~c for a, d in result)))


def start(terms, children, prices, dual, k):
    w = sum(1 << sum(prices[i] for i in bits(c)) for b, c in terms if not b)
    require(w >= 1)
    bound = 2*k*((w-1).bit_length()+1)
    m = Market(Expression(terms), children, prices, dual, bound, k, w)
    return State(m, prices)


@dataclass
class Gate:
    terms: tuple
    preferred: int
    head: Plan
    side: dict
    prices: dict
    dual: bool
    width: int

    def plain(self, terms, success=None):
        """Run the side alone. When success is supplied it is a continuation."""
        active = support(terms)
        if not active:
            require(len(terms) == 1)
            b = terms[0][0] != self.dual
            return (success if b != self.dual and success is not None else b), 0
        h = start(terms, self.side, self.prices, self.dual, self.width)
        fee = h.market.cap
        if success is None:
            return h, fee
        call = Plan(h, fee, active, mode="plain")
        if self.dual:
            return Probe(call, False, success, True), fee
        return Probe(call, False, False, success), fee

    def prefix(self):
        """A partial pair of lists, used only while both exits are closed."""
        j = self.preferred
        data = tuple((b, c & ~j) for b, c in self.terms
                     if (not b and c & j) or (b and not c & j))
        return start(data, self.side, self.prices, self.dual, self.width)

    def explore(self, state, remaining, stats):
        """Enumerate through the raw horizon. The last two results bound
        payments off and on the paths on which the preferred slot can run.
        """
        stats["prefix_nodes"] += 1
        pos = state.spent
        terms = reduce_terms(self.terms, state.known, state.ones)
        j = self.preferred
        if not support(terms) & j:
            stats["without"] += 1
            end, cost = self.plain(terms)
            return end, pos+cost, -1
        if not any(b and not c & j for b, c in terms):
            stats["conjunctions"] += 1
            side = reduce_terms(terms, j, j)
            end, cost = self.plain(side, self.head.root)
            return end, pos+cost, pos+cost
        if remaining == 0:
            stats["interrupted"] += 1
            return None, pos, -1
        probe = state.ask()
        require(isinstance(probe, Probe))
        low, a, b = yield self.explore(probe.low, remaining-1, stats)
        high, c, d = yield self.explore(probe.high, remaining-1, stats)
        return Probe(probe.key, probe.guess, low, high), max(a, c), max(b, d)


def prepare(g, active, j, k, log):
    dual = width(g.terms, True) > k
    require(width(g.terms, not dual) <= k)
    children, prices, mapping = {}, {}, {}
    for key, p in active.items():
        if key == j:
            continue
        if dual in p.free_labels:
            mapping[key] = p.terms
            for bit in bits(p.raw):
                prices[bit] = 0
        else:
            address = p.raw & -p.raw
            mapping[key] = ((True, address), (False, address))
            prices[address] = max(1, p.fee)
            children[address] = p
    terms = tuple(sorted((b != dual, c) for b, c in substitute(g.terms, mapping)))
    require(j not in prices and sum(prices)+j == support(terms))
    require(width(terms, True) <= k)
    log["reversals"] += int(dual)
    log["paid_slots"] += len(children)
    log["raw"] += len(prices)-len(children)
    return Gate(terms, j, active[j], children, prices, dual, k)


def large(g, active, raw, horizon, k, stats):
    scale = factor(k)
    j = max(active, key=lambda i: (scale_of(active[i]), active[i].fee,
                                   active[i].raw.bit_count(), -i))
    data = prepare(g, active, j, k, stats)
    side_level = max(scale_of(p) for i, p in active.items() if i != j)
    node_level = max(scale_of(data.head), scale*side_level)
    require(node_level % scale == 0)
    stats["preferred_gates"] += 1
    stats["continued"] += int(node_level == scale_of(data.head))
    pins = enabling(g, active, j)
    if pins is not None:
        stats["cubes"] += 1
        side = reduce_terms(data.terms, j, 0)
        failure, price = data.plain(side)
        root = data.head.root
        for i, b in reversed(pins):
            root = Probe(i, b, failure, root) if b else Probe(i, b, root, failure)
        without, with_head = 1+price, 0
    else:
        stats["noncubes"] += 1
        first = data.prefix()
        root, without, with_head = run(data.explore(first, horizon, stats))
    with_fee = 0 if with_head < 0 else data.head.fee+ceiling(with_head, scale)
    fee = max(1, ceiling(without, scale), with_fee)
    plan = Plan(root, fee, raw, mode="preferred")
    plan.scale = node_level
    return plan

def build(g, env, d, k, horizon, log, rule=large):
    if g.key < 0:
        log["bindings"] += 1
        h = yield build(g.low, env, d, k, horizon, log, rule)
        local = {i: env[i] for i in bits(g.exterior())}
        local[-g.key] = h
        return (yield build(g.high, local, d, k, horizon, log, rule))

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
        low = yield build(g.low, active, d, k, horizon, log, rule)
        high = yield build(g.high, active, d, k, horizon, log, rule)
        out = selector(test, low, high, raw, log)
        out.scale = max(map(scale_of, (test, low, high)))
    elif len(active) <= d:
        out = logical_gate(g, active, raw, horizon, log)
        out.scale = max(map(scale_of, active.values()))
    else:
        out = rule(g, active, raw, horizon, k, log)
    out.terms = full
    return out


def compile_tree(g, s, eps, d, k, rule=large, measure=branching):
    if not support(g.terms):
        return g.outputs(0), {}
    require(0 < eps < 1 and s >= 2)
    margin = (ceil(2/Fraction(eps))-1).bit_length()
    height = measure(g, d)
    budget = 9*(s-1).bit_length() * factor(k)**height
    horizon = min(support(g.terms).bit_count(), 3*(budget+margin))
    env = {i: literal(i) for i in bits(support(g.terms))}
    log = Counter()
    p = run(build(g, env, d, k, horizon, log, rule))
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
