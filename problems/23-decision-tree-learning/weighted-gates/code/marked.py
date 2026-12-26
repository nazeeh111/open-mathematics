"""Charge only the side when several preferred slots are mutually exclusive.

Each marked slot remains untouched until the current restriction can depend
on it alone among the marked slots. The plan uses fresh bit probes only.
"""
from collections import Counter
from dataclasses import dataclass

from preferred import Gate, Market, State, ceiling, factor, reduce_terms
from preferred import compile_tree as scheduled
from prices import scale_of, width
from recover import identify
from core import Expression, bits, require, run, substitute, support
from scheduler import Plan, Probe, enabling


def compatible(terms, subset):
    return all((c & subset).bit_count() <= 1 for _, c in terms)


def height(g, d):
    """Optimize the marks with respect to the incoming heights, without prices."""
    def visit(t, levels):
        if t.key < 0:
            h = yield visit(t.low, levels)
            local = {i: levels[i] for i in bits(t.exterior())}
            local[-t.key] = h
            return (yield visit(t.high, local))
        if t.key:
            a = yield visit(t.low, levels)
            b = yield visit(t.high, levels)
            return max(levels[t.key], a, b)
        mask = support(t.terms)
        peak = max((levels[i] for i in bits(mask)), default=0)
        top = sum(i for i in bits(mask) if levels[i] == peak)
        return peak+int(mask.bit_count() > d and not compatible(t.terms, top))
    return run(visit(g, {i: 0 for i in bits(support(g.terms))}))


def prefer(terms, plans):
    """Include every top position when feasible. Other additions are optional."""
    top = 0
    for i in sorted(plans, key=lambda j: (-scale_of(plans[j]), -plans[j].fee, j)):
        if compatible(terms, top | i):
            top |= i
    require(top and top != sum(plans))
    return top


def setup(g, plans, marked, k):
    """Leave marked slots formal and expand only the free disjunctions."""
    flip = width(g.terms, True) > k
    require(width(g.terms, not flip) <= k)
    children, mapping, prices = {}, {}, {}
    for i, h in plans.items():
        if i & marked:
            prices[i] = max(h.fee-1, 0)
        elif flip in h.free_labels:
            mapping[i] = h.terms
            for x in bits(h.raw):
                prices[x] = 0
        else:
            key = h.raw & -h.raw
            mapping[i] = ((True, key), (False, key))
            prices[key] = max(1, h.fee)
            children[key] = h
    terms = tuple(sorted((b != flip, c) for b, c in substitute(g.terms, mapping)))
    require(compatible(terms, marked) and width(terms, True) <= k)
    require(sum(prices) == support(terms))
    # Only the plain method of Gate is needed, for an unmarked suffix.
    j = marked & -marked
    return Gate(terms, j, plans[j], children, prices, flip, k)


@dataclass
class Stage:
    gate: Gate
    plans: dict
    marked: int
    events: Counter
    initial: int

    def trace(self, state, remaining):
        g = self.gate
        self.events["histories"] += 1
        terms = reduce_terms(state.market.gate.terms, state.known, state.ones)
        active = support(terms) & self.marked
        scale = factor(g.width)
        spent = self.initial+state.spent
        if not active:
            self.events["plain_exits"] += 1
            root, fee = g.plain(terms)
            return root, ceiling(spent+fee, scale)
        if not any(b and not c & active for b, c in terms):
            self.events["and_exits"] += 1
            require(active.bit_count() == 1)
            j = active
            h = self.plans[j]
            # A compatible original term through j still contributes the
            # full deferred weight, no matter which other terms vanished.
            require(any(not b and c & j and not c & state.ones
                        for b, c in state.market.gate.terms))
            require(state.unspent[j] == max(0, h.fee-1))
            require((1 << (state.spent//(2*g.width)+state.unspent[j])) <= state.market.start)
            residual = reduce_terms(terms, j, j)
            root, fee = g.plain(residual, h.root)
            return root, h.fee+ceiling(spent+fee, scale)

        if not remaining:
            self.events["interrupted"] += 1
            return None, ceiling(spent, scale)

        step = state.ask()
        require(isinstance(step, Probe))
        require(not self.marked & step.low.known)
        low, u = yield self.trace(step.low, remaining-1)
        high, v = yield self.trace(step.high, remaining-1)
        return Probe(step.key, step.guess, low, high), max(u, v)

    def compile(self, terms, horizon):
        g = self.gate
        if not self.marked & support(terms):
            self.events["only_side"] += 1
            root, fee = g.plain(terms)
            return root, ceiling(self.initial+fee, factor(g.width))
        w = sum(1 << sum(g.prices[j] for j in bits(c))
                for b, c in terms if not b)
        require(w > 0)
        limit = 2*g.width*((w-1).bit_length()+1)
        m = Market(Expression(terms), g.side, g.prices, g.dual, limit, g.width,
                   w, self.marked)
        return run(self.trace(State(m, g.prices), horizon))


def group(g, plans, raw, horizon, k, events, selected=None):
    marked = prefer(g.terms, plans) if selected is None else selected
    require(compatible(g.terms, marked) and 0 < marked < sum(plans))
    data = setup(g, plans, marked, k)
    events["gates"] += 1
    events["multiple"] += int(marked.bit_count() > 1)
    events["largest_set"] = max(events["largest_set"], marked.bit_count())
    events["duals"] += int(data.dual)
    j = max(bits(marked), key=lambda i: (plans[i].fee, -i))
    pins = enabling(g, plans, j)
    if pins is None:
        events["games"] += 1
        stage = Stage(data, plans, marked, events, 0)
        root, fee = stage.compile(data.terms, horizon)
    else:
        events["protected"] += 1
        avoid = sum(plans[i].raw for i in bits(marked))
        require(not any(x & avoid for x, _ in pins))
        terms = reduce_terms(data.terms, j, 0)
        stage = Stage(data, plans, marked ^ j, events, 1)
        failure, cost = stage.compile(terms, horizon)
        root = plans[j].root
        for x, b in reversed(pins):
            root = Probe(x, b, failure, root) if b else Probe(x, b, root, failure)
        fee = max(cost, plans[j].fee)
    plan = Plan(root, max(1, fee), raw, mode="multiple")
    plan.scale = max(scale_of(p)*(1 if marked & i else factor(k))
                     for i, p in plans.items())
    return plan


def compile_tree(g, s, eps, d, k):
    return scheduled(g, s, eps, d, k, group, height)


def learn(n, s, eps, oracle, d=2, k=2):
    """Only the parameters and a membership oracle enter this learner."""
    require(0 < eps < 1)
    g, ask = identify(n, s, oracle, d, k)
    tree, info = compile_tree(g, s, eps, d, k)
    return tree, dict(oracle=dict(ask.events), compiler=info)
