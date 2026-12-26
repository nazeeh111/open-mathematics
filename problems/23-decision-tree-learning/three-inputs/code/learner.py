"""Learn from membership queries with up to three simultaneously live marks.

From this directory use learn(n, s, eps, oracle, d=3, k=3).
Inputs are n-bit nonnegative integers. The hypothesis is a bool leaf or
(test, low, high) with a one-hot mask as the test. No oracle, table or
shared call is needed at prediction time.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, lcm

from intervals import Cell, allowed, fractional, height, truth
from preferred import build, ceiling, reduce_terms, start
from prices import scale_of, unfold, width
from recover import identify
from core import bits, require, run, substitute, support
from scheduler import Plan, Probe, enabling, exact_mass, literal


def constants(k):
    a = 16*k
    colors = 4*(a+1)
    power = colors*(colors+10)
    scale = 2000*a*power*(128+9*(k-1).bit_length())
    return a, power, scale


def choose_marks(terms, plans):
    marked = 0
    order = sorted(plans, key=lambda i: (-scale_of(plans[i]), -plans[i].fee, i))
    for i in order:
        if not plans[i].chain and allowed(terms, marked | i):
            marked |= i
    return marked


def weights(cell, changes, prices, plans, power, log):
    """Aggregate fractional covers, using a single common denominator."""
    masks = cell.masks()
    fractions = []
    denom = 1
    for s, items in changes.items():
        cover, quota = fractional(items, masks, prices)
        denom = lcm(denom, quota)
        fractions.append((power*sum(plans[i].fee for i in bits(s)), cover, quota))
        log["systems"] += 1
        log["points"] += len(items)
        log["fractional"] += int(any(n % quota for n in cover.values()))
    amount = Counter()
    for exponent, cover, quota in fractions:
        for n, times in cover.items():
            amount[n] += (times*(denom//quota)) << exponent
    require(amount)
    return dict(amount), denom


@dataclass
class Votes:
    rows: dict
    credit: dict
    denom: int

    def move(self, known, ones, a):
        """Pay until a question is due. The state has no oracle access."""
        paid = 0
        left = dict(self.credit)
        while True:
            total, mass = 0, Counter()
            for n, base in self.rows.items():
                if n & ones:
                    continue
                active = n & ~known
                require(active)
                w = base << sum(left[i] for i in bits(active))
                total += w
                for i in bits(active):
                    mass[i] += w
            require(mass and total >= self.denom)
            i = max(mass, key=lambda key: (mass[key], -key))
            require(a*mass[i] >= total)
            if left[i]:
                left[i] -= 1
                paid += 1
                if left[i]:
                    continue
            return i, paid, Votes(self.rows, left, self.denom)


@dataclass
class Compiler:
    plans: dict
    prices: dict
    dual: bool
    k: int
    log: Counter

    def plain(self, terms):
        """Use the previous side-only planner on a single oriented row."""
        raw = 0
        mapping, children, cost = {}, {}, {}
        for i in bits(support(terms)):
            h = self.plans[i]
            raw |= h.raw
            if self.prices[i]:
                key = h.raw & -h.raw
                mapping[i] = ((False, key), (True, key))
                children[key] = h
                cost[key] = h.fee
            else:
                # The OR expansion is in the chosen orientation.
                mapping[i] = tuple((b != self.dual, c) for b, c in h.terms)
                for key in bits(h.raw):
                    cost[key] = 0
        if not raw:
            return Plan(truth(terms, 0) != self.dual, 0, 0, mode="constant")
        expanded = tuple(substitute(terms, mapping))
        require(width(expanded, True) <= self.k and support(expanded) == sum(cost))
        row = start(expanded, children, cost, self.dual, self.k)
        return Plan(row, row.market.cap, raw, mode="row")

    def terminal(self, cell, spent):
        """Minimax on at most four slots. Include the low price only if asked."""
        scale = constants(self.k)[2]
        row = cell.switch()
        gate = {i: self.plans[i] for i in bits(cell.t)}
        switch = 0
        if row is not None:
            self.log["switches"] += 1
            switch = cell.side & -cell.side
            gate[switch] = self.plain(row)
        self.log["final_"+str(cell.t.bit_count())] += 1

        def value(word):
            return truth(cell.top if word & switch else cell.bottom, word & cell.t)

        def solve(free, ones):
            b = value(ones)
            if b == value(ones | free):
                return 0, b != self.dual
            best = None
            for i in bits(free):
                left, low = solve(free ^ i, ones)
                right, high = solve(free ^ i, ones | i)
                cost = max(left, right)+gate[i].fee*(1 if i == switch else scale)
                if best is None or cost < best[0]:
                    if self.dual:
                        low, high = high, low
                    best = cost, Probe(gate[i], False, low, high)
            return best

        fee, root = solve(sum(gate), 0)
        return root, ceiling(spent+fee, scale)

    def visit(self, cell, remaining, spent, prior=None, top=None, known=0, ones=0):
        """A history of whole side questions. Previously paid units still count."""
        self.log["histories"] += 1
        a, power, scale = constants(self.k)
        if not cell.marks:
            self.log["plain"] += 1
            side = self.plain(cell.terms)
            return side.root, ceiling(spent+side.fee, scale)
        changes = cell.conflicts()
        if not changes:
            return self.terminal(cell, spent)
        if not remaining:
            self.log["cut"] += 1
            return None, ceiling(spent, scale)
        if prior is None or cell.top != top:
            self.log["stages"] += 1
            self.log["restart"] += int(prior is not None)
            amount, denom = weights(cell, changes, self.prices, self.plans, power, self.log)
            prior = Votes(amount, self.prices, denom)
            known = ones = 0

        i, paid, state = prior.move(known, ones, a)
        h = self.plans[i]
        direct = self.prices[i] == 0
        require(not (i & (known | cell.marks)))
        self.log["units"] += paid
        # A row can call for a previously relevant untested side position.
        def child(result):
            z = i if result else 0
            sub = Cell(reduce_terms(cell.terms, i, z), cell.marks)
            return self.visit(sub, remaining-1, spent+paid+int(direct and result),
                              state, cell.top, known | i, ones | z)

        low, left = yield child(False)
        high, right = yield child(True)
        if self.dual:
            low, high = high, low
        # The last literal of a longer OR chain is already guessed correctly.
        key = h.raw if direct and len(h.chain) == 1 else h
        return Probe(key, self.dual, low, high), max(left, right)


def group(g, plans, raw, horizon, k, log, selected=None):
    marks = choose_marks(g.terms, plans) if selected is None else selected
    require(not marks & ~sum(plans) and marks != sum(plans))
    require(allowed(g.terms, marks) and all(not plans[i].chain for i in bits(marks)))
    flip = width(g.terms, True) > k
    require(width(g.terms, not flip) <= k)
    terms = tuple(sorted((b != flip, c) for b, c in g.terms))
    prices = {i: (0 if flip in p.free_labels else p.fee)
              for i, p in plans.items() if not marks & i}
    log["gates"] += 1
    log["dual"] += int(flip)
    log["most_marked"] = max(marks.bit_count(), log["most_marked"])
    compiler = Compiler(plans, prices, flip, k, log)
    j = max(bits(marks), key=lambda i: (plans[i].fee, -i), default=0)
    pins = enabling(g, plans, j) if j else None
    if pins is not None:
        log["protected"] += 1
        require(not sum(i for i, _ in pins) & sum(plans[i].raw for i in bits(marks)))
        start_cell = Cell(reduce_terms(terms, j, 0), marks ^ j)
        fail, price = run(compiler.visit(start_cell, horizon, 1))
        fee = max(price, plans[j].fee)
        root = plans[j].root
        for bit, b in reversed(pins):
            root = Probe(bit, b, fail, root) if b else Probe(bit, b, root, fail)
    else:
        root, fee = run(compiler.visit(Cell(terms, marks), horizon, 0))

    out = Plan(root, max(1, fee), raw, mode="three")
    scale = constants(k)[2]
    out.scale = max(scale_of(h)*(1 if i & marks else scale) for i, h in plans.items())
    return out


def compile_tree(g, s, eps, d=3, k=3, trim=False):
    require(0 < eps < 1 and d >= 3 and k >= 2 and s >= 1)
    mask = support(g.terms)
    if not mask:
        return truth(g.terms, 0), {}
    level = height(g, d)
    budget = 9*(s-1).bit_length()*constants(k)[2]**level
    margin = (ceil(2/Fraction(eps))-1).bit_length()
    horizon = min(mask.bit_count(), 3*(budget+margin))
    env = {i: literal(i) for i in bits(mask)}
    log = Counter()
    p = run(build(g, env, d, k, horizon, log, group))
    bound = p.fee*scale_of(p)
    require(set(g.terms) == set(p.terms) and bound <= budget)
    cutoff = min(horizon, 3*(bound+margin))
    tree, worst, missed = unfold(p, cutoff, bound)
    require(missed <= Fraction(eps)/2)
    if trim:
        # Shorten the depth only when the exact unfinished mass still fits.
        low = -1
        while low+1 < cutoff:
            mid = (low+cutoff)//2
            t, w, m = unfold(p, mid, bound)
            if m <= Fraction(eps)/2:
                tree, worst, missed, cutoff = t, w, m, mid
            else:
                low = mid
    return tree, dict(log=dict(log), level=level, horizon=horizon, cutoff=cutoff,
                      fee=p.fee, scale=scale_of(p), used=worst, missing=exact_mass(missed))


def learn(n, s, eps, oracle, d=3, k=3, trim=False):
    """Entry point. Only recovery consults the membership oracle."""
    require(0 < eps < 1 and d >= 3 and k >= 2 and n >= 0 and s >= 1)
    g, ask = identify(n, s, oracle, d, k)
    tree, info = compile_tree(g, s, eps, d, k, trim)
    return tree, dict(oracle=dict(ask.events), compiler=info)
