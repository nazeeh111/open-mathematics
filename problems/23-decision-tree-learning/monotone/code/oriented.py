"""Oriented evaluation for increasing read-once mixed formulas.

A query step is (raw_bit_mask, predicted_value). A result is Boolean.
The evaluator asks only fresh bits and never calls the membership oracle.
"""
from fractions import Fraction
from functools import lru_cache
from dataclasses import dataclass
from syntax import bits, demand, rows, stackorder
from insertion import identify


def chain(root):
    """Recognize rank one and recover a sequence of canalizing tests."""
    low, top, steps = 0, root.support, []
    while root(low) != root(top):
        for b in bits(top ^ low):
            if not root(top ^ b):
                steps.append((b, False))
                low |= b
                break
            if root(low | b):
                steps.append((b, True))
                top ^= b
                break
        else:
            return None
    return steps, root(low)


def fiber(root, value):
    """Return the pins for a whole color class if it is a subcube."""
    u = root.support
    if value:
        need = sum(b for b in bits(u) if not root(u ^ b))
        if root(need):
            return need, need
    else:
        need = sum(b for b in bits(u) if root(b))
        if not root(u ^ need):
            return need, 0
    return None


def active(v, cheap, i):
    """Pins of the raw subcube enabling one expensive child, if eligible."""
    a = 1 << i
    other = ((1 << len(v.children))-1) ^ cheap ^ a
    keys = []
    for y in rows(cheap):
        if any(v.apply(y | z) != v.apply(y | z | a) for z in rows(other)):
            if v.apply(y | other) or not v.apply(y | a):
                return None
            keys.append(y)
    demand(keys)
    ones = zeroes = cheap
    for y in keys:
        ones &= y
        zeroes &= ~y
    if len(keys) != 1 << (cheap ^ ones ^ zeroes).bit_count():
        return None
    needed = yes = 0
    for bit in bits(ones | zeroes):
        pins = fiber(v.children[bit.bit_length()-1], bool(ones & bit))
        if pins is None:
            return None
        needed |= pins[0]
        yes |= pins[1]
    return (needed, yes), set(keys)


@dataclass
class Plan:
    kind: str
    cost: int
    data: tuple


def small(v, plans):
    """Choose a logical decision tree or first test a single activation set."""
    weights = [plans[g].cost for g in v.children]
    cheap = sum(1 << i for i, g in enumerate(v.children) if plans[g].kind == "one")
    whole = (1 << len(weights))-1
    choices = {}

    @lru_cache(None)
    def solve(yes, unset):
        if v.apply(yes) == v.apply(yes | unset):
            choices[yes, unset] = v.apply(yes)
            return 0
        cap, test = min((weights[b.bit_length()-1] +
                         max(solve(yes, unset ^ b), solve(yes | b, unset ^ b)), b)
                        for b in bits(unset))
        choices[yes, unset] = test
        return cap

    costs = {word: solve(word, whole ^ cheap) for word in rows(cheap)}
    extra = cheap.bit_count()
    best = max(costs.values()) + extra
    first = None
    for bit in bits(whole ^ cheap):
        i = bit.bit_length()-1
        enabled = active(v, cheap, i)
        if enabled is not None:
            pins, keys = enabled
            worst = max((u for y, u in costs.items() if y not in keys), default=0)
            bound = max(weights[i], 1 + extra + worst)
            if bound < best:
                best = bound
                first = pins, i
    return Plan("logic", best, (cheap, whole ^ cheap, choices, first))


def wide(v, plans):
    """Handle any symmetric threshold without allocating its truth table."""
    m = len(v.children)
    flip = v.k > m+1-v.k
    k = min(v.k, m+1-v.k)
    first, rest = [], []
    bad = 0
    for g in v.children:
        if plans[g].kind == "one":
            pins = fiber(g, flip)
            first.append((g, pins))
            bad += pins is None
        else:
            rest.append((g, None))
    cost = sum(plans[g].cost for g, _ in rest)
    bound = max(1, cost) if k == 1 and bad == 0 else cost + min(len(first), bad+k)
    return Plan("threshold", bound, (first+rest, k, flip))


def prepare(root, d):
    plans = {}
    for v in stackorder(root):
        listing = chain(v)
        if listing is not None:
            plans[v] = Plan("one", 1, listing)
        elif v.k:
            plans[v] = wide(v, plans)
        else:
            demand(len(v.children) <= d)
            plans[v] = small(v, plans)
    return plans


def check_pins(pins, known, x):
    mask, yes = pins
    for b in bits(mask):
        if not (known & b):
            return b, bool(yes & b)
        if (x ^ yes) & b:
            return False
    return True


def logical_step(v, data, seen, known, x):
    cheap, unset, choices, first = data
    if first is not None:
        pins, i = first
        result = check_pins(pins, known, x)
        if type(result) is not bool:
            return result
        if result:
            return seen[v.children[i]]
    yes = 0
    for b in bits(cheap):
        step = seen[v.children[b.bit_length()-1]]
        if type(step) is not bool:
            return step
        if step:
            yes |= b
    while True:
        b = choices[yes, unset]
        if type(b) is bool:
            return b
        step = seen[v.children[b.bit_length()-1]]
        if type(step) is not bool:
            return step
        unset ^= b
        if step:
            yes |= b


def wide_step(data, seen, known, x):
    pairs, k, flip = data
    wins = 0
    for j, (child, pins) in enumerate(pairs):
        if pins is None:
            step = seen[child]
            if type(step) is not bool:
                return step
            wins += step != flip
        else:
            step = check_pins(pins, known, x)
            if type(step) is not bool:
                return step
            wins += not step
        if wins >= k:
            return not flip
        if wins+len(pairs)-j-1 < k:
            return flip
    raise ValueError("incomplete threshold")


def upcoming(plans, root, known, x):
    replies = {}
    for v, strategy in plans.items():
        if strategy.kind == "one":
            listing, result = strategy.data
            for b, value in listing:
                if not known & b:
                    result = b, not value
                    break
                if bool(x & b) == value:
                    result = value
                    break
        elif strategy.kind == "logic":
            result = logical_step(v, strategy.data, replies, known, x)
        else:
            result = wide_step(strategy.data, replies, known, x)
        replies[v] = result
    return replies[root]


@dataclass
class Output:
    calls: int
    budget: int
    cutoff: int
    leaves: int = 0
    paid: int = 0
    unfinished: Fraction = Fraction(0)


def build(root, plans, stats):
    stack = [(None, 0, 0, 0)]
    out = []
    while stack:
        parent, known, x, paid = stack.pop()
        if parent is not None:
            r = out.pop()
            out.append((parent, out.pop(), r))
            continue
        demand(paid <= stats.budget)
        step = upcoming(plans, root, known, x)
        if type(step) is bool or known.bit_count() == stats.cutoff:
            if type(step) is not bool:
                stats.unfinished += Fraction(1, 1 << stats.cutoff)
                step = False
            out.append(step)
            stats.leaves += 1
            stats.paid = max(stats.paid, paid)
            continue
        b, guess = step
        demand(not (known & b))
        a = known | b
        stack.extend(((b.bit_length()-1, 0, 0, 0), (None, a, x | b, paid+(not guess)),
                      (None, a, x, paid+guess)))
    demand(len(out) == 1)
    return out[0]


def learn(n, s, epsilon, oracle, d=4):
    """Explicit ordinary tree, for fixed d. Use a Fraction for epsilon."""
    demand(n >= 0 and s >= 1 and 0 < epsilon <= 1)
    root, log = identify(n, d, oracle)
    if type(root) is bool:
        return root, Output(log["calls"], 0, 0, leaves=1)
    plans = prepare(root, d)
    a = plans[root].cost
    demand(a <= 8*(d+1)*(s-1).bit_length())
    m = 0
    while epsilon*(1 << m) < 1:
        m += 1
    stats = Output(log["calls"], a, 3*(a+m))
    return build(root, plans, stats), stats
