"""Learn a monotone decision tree using unfinished lists at the terminals.

Run from this directory. A word is a mask of ones. The result is a bool
leaf or a tuple (one-hot test mask, low child, high child).
"""
from collections import Counter
from fractions import Fraction
from functools import cache

from sampling import Words, check, log_up, project
from separator import attempt, as_list, signed, value
from core import Expression, run, shape, subs
from sandwich import Missing, add, close, closures, hierarchy, inside, lists, quotient
from slot_search import binary_refinement, expose
from scheduler import exact_mass, logical_gate
from prices import scale_of, unfold, width
from recover import covers
from learner import constants, group


class Increase(Exception):
    """The present search allowance did not certify a plan."""


def exterior(pair, area):
    """Fix the outside of a rectangle to expose both endpoints at once."""
    i = area & -area
    return next(p for p in pair[1] if p & i and any(p & n == i for n in pair[0])) & ~area


def check_gate(outer, mask, d, k):
    """Return a missing formal word, or None for a total quotient."""
    if mask.bit_count() <= d:
        return next((x for x in subs(mask) if value(outer, x) is None), None)
    for b in (1, 0):
        if max(p.bit_count() for p in outer[b]) > k:
            continue
        known = set(outer[1-b])
        found = run(covers(mask, outer[b], len(known)+1))
        for missing in found:
            if missing not in known:
                x = mask ^ missing if b else missing
                check(value(outer, x) is None, 'transversal did not give a gap')
                return x
        check(known == set(found), 'nonminimal transversal')
        return None
    raise Increase


class Trial:
    def __init__(self, n, size, epsilon, ask, d, k, levels, allowance, log):
        self.n = n
        self.epsilon = epsilon
        self.size = size
        self.ask = ask
        self.d = d
        self.k = k
        self.log = log
        self.limit = allowance
        self.margin = log_up(8/epsilon)
        self.scale = constants(k)[2]**levels
        self.bound = 9*self.scale*log_up(size)
        self.horizon = min(n, 3*(self.bound+self.margin))
        self.tau = epsilon/(16*n)
        beta = min(self.tau/(4*size*size), epsilon/(8*(size+1)*(1 << self.horizon)))
        self.words = Words(n, beta)
        self.projected = False
        self.used = []

    def terminal(self, pair, area):
        raw = inside(pair, area)
        plan = as_list(raw, area)
        if plan is not None:
            self.log['chains'] += 1
            return plan
        # With no dropped coordinate the pair itself is sufficient.
        plan = attempt(raw, area, area, 0, self.horizon, self.log, self.limit)
        if plan is not None:
            self.used.append((area, area, 0, plan.fee))
            return plan
        # All variables are witnessed, hence pivotal at at least one edge.
        if Fraction(2, 1 << area.bit_count()) > 2*self.tau:
            return None
        fixed = exterior(pair, area)
        head, z, mismatch = project(area, lambda x: self.ask(x | fixed),
                                    self.words, self.tau, self.epsilon*area.bit_count()/(4*self.n))
        self.log['screens'] += 1
        if head == area:
            return None
        plan = attempt(raw, area, head, z, self.horizon, self.log, self.limit)
        if plan is None:
            return None
        for x, _ in self.words.marginal(head):
            if value(raw, x | z) is None:
                y = x | z | fixed
                check(value(pair, y) is None, 'pinned gap did not lift')
                self.log['pin_gaps'] += 1
                raise Missing(self.ask(y), y)
        self.projected = True
        self.log['pins'] += (area ^ head).bit_count()
        self.log['nonzero_tail'] += int(mismatch > 0)
        self.used.append((area, head, z, plan.fee))
        return plan

    def combine(self, pair, area, parts, gate, plans):
        active = {p & -p: plans[p] for p in parts}
        if len(parts) <= self.d:
            out = logical_gate(gate, active, area, self.horizon, self.log)
            out.scale = max(map(scale_of, active.values()))
            self.log['small'] += 1
        else:
            check(min(width(gate.terms, b) for b in (False, True)) <= self.k, 'width')
            out = group(gate, active, area, self.horizon, self.k, self.log)
        if scale_of(out) > self.scale:
            raise Increase
        out.terms = signed(inside(pair, area))
        return out

    def plan(self, pair, active):
        root = self.terminal(pair, active)
        if root is not None:
            return root
        closures(pair, active, self.ask)
        self.log['decompositions'] += 1
        blocks = dict(binary_refinement(hierarchy(pair, active)))
        todo = [active]
        plans = {}
        work = []
        while todo:
            area = todo.pop()
            if area != active:
                trial = self.terminal(pair, area)
                if trial is not None:
                    plans[area] = trial
                    continue
            parts = blocks[area]
            check(len(parts) >= 2, 'unsolved literal')
            outer = quotient(inside(pair, area), parts)
            missing = check_gate(outer, sum(p & -p for p in parts), self.d, self.k)
            if missing is not None:
                x = expose(pair, area, parts, missing)
                self.log['quotient_gaps'] += 1
                raise Missing(self.ask(x), x)
            work.append((area, parts, Expression(signed(outer))))
            todo.extend(reversed(parts))
        for area, parts, gate in reversed(work):
            plans[area] = self.combine(pair, area, parts, gate, plans)
        return plans[active]

    def fit(self, pair, active):
        plan = self.plan(pair, active)
        budget = scale_of(plan)*plan.fee
        check(0 < budget <= self.bound, 'root allowance')
        depth = min(self.horizon, 3*(budget+self.margin))
        tree, worst, lost = unfold(plan, depth, budget)
        check(lost <= self.epsilon/8, 'cutoff mass')
        if self.projected:
            for x in self.words:
                if value(pair, x) is None:
                    self.log['sample_gaps'] += 1
                    raise Missing(self.ask(x), x)
        else:
            # Exact verification on each completed leaf. A missed input
            # at the depth limit may instead be charged as a cutoff.
            self.check_short(tree, pair, depth)
        return tree, dict(bound=budget, worst=worst, missing=exact_mass(lost),
                          cutoff=depth, terminals=self.used, **shape(tree))

    def check_short(self, tree, pair, depth):
        full = (1 << self.n)-1
        stack = [(tree, 0, 0)]
        while stack:
            v, used, x = stack.pop()
            if type(v) is not bool:
                i, lo, hi = v
                stack.extend(((hi, used | i, x | i), (lo, used | i, x)))
                continue
            if used.bit_count() == depth and depth < self.n:
                continue
            word = x if v else x | (full ^ used)
            b = self.ask(word)
            if v != b:
                check(value(pair, word) is None, 'wrong answer on a known cone')
                self.log['corner_gaps'] += 1
                raise Missing(b, word)


def learn(n, size, epsilon, oracle, *, arity=None, width_limit=3, unmarked=1,
          initial=None):
    """Train from memberships alone. Arity defaults to ceil(log2(2(n+1)s/eps)),
    with a floor of three. Give an integer multiple for a larger gate promise.
    The rank search allowance doubles when the trial is insufficient.
    """
    eps = Fraction(epsilon)
    check(n >= 0 and size >= 1 and 0 < eps < 1, 'invalid parameters')
    base = log_up(2*(n+1)*size/eps)
    if arity is None:
        arity = max(3, base)
    check(type(arity) is int and arity >= 3 and width_limit >= 2 and unmarked >= 0, 'structural parameters')
    full = (1 << n)-1
    ask = cache(oracle)
    if ask(0) == ask(full):
        return bool(ask(0)), dict(queries=ask.cache_info().misses, leaves=1, depth=0)
    check(size >= 2, 'nonconstant')
    known = set(), set()
    add(known, full, ask, 1, full, size)
    log = Counter()
    limit = base if initial is None else initial
    check(type(limit) is int and limit > 0, 'positive initial allowance required')
    while True:
        log['passes'] += 1
        try:
            active = close(known, full, ask, size)
            trial = Trial(n, size, eps, ask, arity, width_limit,
                          (width_limit-1)*unmarked, limit, log)
            tree, report = trial.fit(lists(known), active)
            report.update(queries=ask.cache_info().misses, log=dict(log),
                          positive=len(known[1]), negative=len(known[0]), allowance=limit)
            return tree, report
        except Missing as e:
            add(known, full, ask, *e.args, size)
        except Increase:
            limit *= 2
            log['increases'] += 1
