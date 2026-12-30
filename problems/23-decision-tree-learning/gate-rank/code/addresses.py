"""Learn an ordinary tree by recognizing small functions after restrictions.

The inputs are n, an upper bound on the number of leaves, and membership
queries. No names of address bits or descriptions of data functions are used.
The algorithm is deterministic. Fast worst-case time needs the structural
assumption in the paper. The exact answer and query bound need no such promise.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb

from residual import bias_words
from sandwich import add
from sections import Gap, covered, subsets, support
from trees import bits, demand, summary, unfold


def cost(b, r, w):
    """max(b, ceil(r log2(1+w/r))), evaluated entirely with integers."""
    demand(1 <= r <= b and w >= 0, 'invalid control charge')
    return max(b, (((w+r)**r-1)//(r**r)).bit_length())


def patterns(mask, strength):
    """Deterministic covering array, projecting to named positions."""
    names = tuple(bits(mask))
    n = len(names)
    if strength <= 0:
        yield 0
    elif strength == 1:
        yield 0
        if mask:
            yield mask
    elif strength >= n:
        yield from subsets(mask)
    else:
        for raw in bias_words(n, Fraction(1, 1 << strength)):
            yield sum(i for j, i in enumerate(names) if raw >> j & 1)


def pins(free, w, p, *, direct=None):
    """Cover every nonempty assignment on <=p bits avoiding <=w other names.

    The small direct loop is used only if the count is within the stated
    exponential time bound. The optional mode is for testing both generators.
    """
    n = free.bit_count()
    r = min(p, n)
    if direct is None:
        amount = sum(comb(n, t) << t for t in range(1, r+1))
        direct = amount <= (n+1)**3 << (2*(w+p))
    if direct:
        for t in range(1, r+1):
            for group in combinations(bits(free), t):
                mask = sum(group)
                for ones in subsets(mask):
                    yield ones, mask
        return
    names = tuple(bits(free))
    # One coding bit marks a pin. Another determines its value.
    for raw in patterns((1 << (2*n))-1, 2*(w+p)):
        fixed = sum(i for j, i in enumerate(names) if raw >> j & 1)
        if fixed:
            high = sum(i for j, i in enumerate(names) if raw >> (j+n) & 1)
            yield fixed & high, fixed


def table(ask, base, data):
    """Order the rows by decreasing data mask, dropping irrelevant names."""
    return bytes(ask(base | y) for y in subsets(data))


def catalog(ask, ones, free, w, p, stats, *, direct=None):
    """Distinct proposed named rules. Extra rules are filtered in actions."""
    seen = set()
    for high, fixed in pins(free, w, p, direct=direct):
        stats['faces'] += 1
        base = ones | high
        data = support(ask, base, free ^ fixed, w)
        if data is None:
            continue
        rule = (data, table(ask, base, data))
        if rule not in seen:
            seen.add(rule)
            stats['rules'] += 1
            yield rule


def activation(ask, ones, free, rule, p):
    """A subset of the indicator's support, exact if the support has size <=p."""
    data, code = rule
    outside = free ^ data

    @cache
    def matches(z):
        return all(ask(ones | z | y) == value for y, value in zip(subsets(data), code))

    found = 0
    for x in patterns(outside, p-1):
        value = matches(x)
        for i in bits(outside ^ found):
            if matches(x ^ i) != value:
                found |= i
                if found.bit_count() > p:
                    return None
        if outside == found:
            break
    return found


def first_key(ask, ones, free, rule, found):
    """Verify a forcing assignment by both corners for each data row.

    Assumes the current function itself has more than w active bits.
    """
    data, code = rule
    outside = free ^ data
    for r in range(1, found.bit_count()+1):
        for group in combinations(bits(found), r):
            fixed = sum(group)
            rest = outside ^ fixed
            for high in subsets(fixed):
                base = ones | high
                if all(ask(base | y) == value == ask(base | y | rest)
                       for y, value in zip(subsets(data), code)):
                    return fixed, high
    return None


def actions(ask, ones, free, w, p, stats, *, direct=None):
    """Return a cheapest validated action per candidate support."""
    if not p or cost(1, 1, w) > p:
        return []
    best = {}
    for rule in catalog(ask, ones, free, w, p, stats, direct=direct):
        found = activation(ask, ones, free, rule, p)
        if not found:
            continue
        key = first_key(ask, ones, free, rule, found)
        if key is None:
            stats['no_key'] += 1
            continue
        r = key[0].bit_count()
        amount = cost(found.bit_count(), r, w)
        if amount <= p:
            stats['validated'] += 1
            best[found] = min(best.get(found, (p+1, r)), (amount, r))
    return sorted((amount, group, r) for group, (amount, r) in best.items())


@dataclass(slots=True)
class Plan:
    group: int
    branches: dict | None
    charge: int = 0
    key_size: int = 0


def trial(ask, ones, free, w, p, stats=None):
    """Try one width and search budget, with an explicit computation stack."""
    if stats is None:
        stats = Counter()
    demand(w >= 0 and p >= 0 and ones & free == 0, 'invalid trial state')

    def attempt(base, remain, left):
        stats['calls'] += 1
        active = support(ask, base, remain, w)
        if active is not None:
            return Plan(active, None)
        for charge, group, r in actions(ask, base, remain, w, left, stats):
            children = {}
            stats['tried'] += 1
            for high in subsets(group):
                answer = yield (base | high, remain ^ group, left-charge)
                if answer is None:
                    stats['failed'] += 1
                    break
                children[high] = answer
            else:
                return Plan(group, children, charge, r)
        return None

    stack = [attempt(ones, free, p)]
    result = None
    while stack:
        try:
            task = stack[-1].send(result)
        except StopIteration as stop:
            result = stop.value
            stack.pop()
        else:
            stack.append(attempt(*task))
            result = None
    return result


def expand(plan, ask, base=0):
    """Fresh test occurrences even if two continuations describe the same rule."""
    def step(state):
        node, pending, word = state
        while not pending:
            if node.branches is None:
                return ask(word)
            node = node.branches[word & node.group]
            pending = node.group
        bit = pending & -pending
        return bit, (node, pending ^ bit, word), (node, pending ^ bit, word | bit)

    return unfold((plan, plan.group, base), step)


def learn(n, size, ask, stats=None):
    """Exact; the time parameter is unknown to the learner."""
    demand(n >= 0 and size >= 1, 'invalid size')
    full = (1 << n)-1
    source = cache(ask)
    pair = set(), set()
    data = Counter()

    @cache
    def value(x):
        try:
            return covered(pair, x)
        except Gap:
            label = source(x)
            add(pair, full, source, label, x, size)
            return label

    for total in range(n+1):
        for w in reversed(range(total+1)):
            p = total-w
            data['trials'] += 1
            plan = trial(value, 0, full, w, p, data)
            if plan is None:
                continue
            tree = expand(plan, value)
            count, depth = summary(tree)
            demand(count <= 1 << total and depth <= total, 'expanded budget')
            queries = source.cache_info().misses
            demand(queries <= (n+1)*size, 'true query bound')
            if stats is not None:
                stats.update(data)
                stats.update(width=w, budget=p, total=total,
                             root=plan.group, root_charge=plan.charge,
                             root_key=plan.key_size, leaves=count,
                             queries=queries, depth=depth, primes=sum(map(len,pair)))
            return tree
    raise ValueError('testing all variables failed')
