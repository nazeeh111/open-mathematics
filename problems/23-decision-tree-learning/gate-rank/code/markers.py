"""Find ordinary trees by comparing what forces two small truth tables.

All overrides used in a trial are local to a node. Bits are singleton masks,
answers are integers 0 and 1. Missing structural promises may make a bounded
search return None. Only confirmed terminal tables may supply predictions.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations

from addresses import Plan, expand, patterns
from sandwich import add
from sections import Gap, covered, subsets, support
from trees import bits, demand, summary


@dataclass(frozen=True, slots=True)
class Witness:
    """Fixing the positions in fixed to ones forces a full-support rule on data."""
    data: int
    fixed: int
    ones: int


def forces(ask, base, free, data, table, fixed, ones):
    """Two corners verify all completions of the still unread exterior."""
    rest = free ^ (fixed | data)
    return all(ask(base | ones | word) == label == ask(base | ones | word | rest)
               for word, label in zip(subsets(data), table))


def shrink(ask, base, free, data, example):
    """Keep an inclusion-minimal set of pins forcing this table.

    The example is a local word on the exterior of data. Positions fixed
    strictly above this node never enter a key.
    """
    fixed = free ^ data
    demand(not (example & ~fixed or data & ~free or base & free), 'invalid local word')
    table = tuple(ask(base | example | z) for z in subsets(data))
    for i in bits(fixed):
        smaller = fixed ^ i
        if forces(ask, base, free, data, table, smaller, example & smaller):
            fixed = smaller
    return Witness(data, fixed, example & fixed)


def marker(ask, base, free, used, setting, a):
    """Find fresh data of size a+1 to 2a+1. Start above support a."""
    remain = free ^ used
    example = setting
    while True:
        block = support(ask, base | example, remain, 2*a+1)
        if block is not None:
            demand(block.bit_count() > a, 'small initial support')
            return shrink(ask, base, free, block, example)
        # A nonconstant increasing function changes on this rising chain.
        word = base | example
        for i in bits(remain):
            word |= i
            if ask(word):
                break
        else:
            raise ValueError('missing rising edge')
        remain ^= i
        if support(ask, base | example, remain, a) is not None:
            example |= i


def first_three(ask, base, free, k):
    """Optional ordered choice for w=1. Only use verified pivotal edges.

    Under the address promise, the two sides of any pivotal edge can
    both be forced by at most 2(k+1) pins. A failed trial can fall back
    to the usual packing if the search finds fewer than three markers.
    """
    result = []
    for i in bits(free):
        rest = free ^ i
        strength = 2*(k+1)
        # On a small cube, enumerating all words is faster.
        if rest.bit_count() <= 2*strength:
            strength = rest.bit_count()
        for x in patterns(rest, strength):
            if ask(base | x) != ask(base | x | i):
                result.append(shrink(ask, base, free, i, x))
                break
        if len(result) == 3:
            return result
    return []


def pack(ask, base, free, w, a):
    """Return either a terminal plan with its full tables or disjoint witnesses.

    The terminal case reads at most 2w bits and then at most a more.
    The alternative stops immediately upon crossing 2w marked positions.
    """
    found = []
    used = 0
    while used.bit_count() <= 2*w:
        leaves = {}
        for word in subsets(used):
            live = support(ask, base | word, free ^ used, a)
            if live is None:
                item = marker(ask, base, free, used, word, a)
                demand(not item.data & used, 'overlapping markers')
                found.append(item)
                used |= item.data
                break
            leaves[word] = Plan(live, None)
        else:
            return Plan(used, leaves) if used else leaves[0], found
    return None, found


def conflicts(first, second):
    return first.fixed & second.fixed & (first.ones ^ second.ones)


def candidate(first, second, a):
    """Take exactly min(a+1, number of conflicts) and both marked sets."""
    out = first.data | second.data
    for j, i in enumerate(bits(conflicts(first, second))):
        if j > a:
            break
        out |= i
    return out


def masses(items, a):
    """Unnormalized weights from independent size-biased choices of two sets."""
    weights = Counter()
    for p in items:
        for q in items:
            proposed = candidate(p, q, a)
            amount = Fraction(p.data.bit_count()*q.data.bit_count(),
                              proposed.bit_count())
            for i in bits(proposed):
                weights[i] += amount
    demand(sum(weights.values()) == sum(p.data.bit_count() for p in items)**2,
           'pair mass')
    return weights


def batches(weights, t, a):
    """Guess j controllers from the first 2(5a+3)j positions, one j at a time."""
    ordered = sorted(weights, key=lambda i: (-weights[i], i))
    length = 2*(5*a+3)
    for j in range(1, min(len(ordered), t)+1):
        for parts in combinations(ordered[:j*length], j):
            yield sum(parts)


def trial(ask, ones, free, k, w, a, stats=None, *, ordered=False):
    """Try the budget, keeping failed branches local to the attempt."""
    demand(k >= 0 and 0 <= a <= w and not ones & free, 'invalid trial parameters')
    if stats is None:
        stats = Counter()

    def visit(base, remain, left):
        stats['calls'] += 1
        live = support(ask, base, remain, w)
        if live is not None:
            stats['simple'] += 1
            return Plan(live, None)
        items = []
        if ordered and w == 1 and not a:
            items = first_three(ask, base, remain, left)
        if items:
            plan = None
        else:
            plan, items = pack(ask, base, remain, w, a)
        stats['markers'] += len(items)
        if plan is not None:
            stats['packed'] += 1
            return plan
        if not left:
            return None
        weights = masses(items, a)
        stats['votes'] += 1
        for group in batches(weights, left, a):
            price = group.bit_count()
            stats['tried'] += 1
            stats['longest'] = max(stats['longest'], price)
            children = {}
            for high in subsets(group):
                response = yield (base | high, remain ^ group, left-price)
                if response is None:
                    stats['failed'] += 1
                    break
                children[high] = response
            else:
                return Plan(group, children, price)
        return None

    # A real stack for depth independent of the Python recursion limit.
    stack = [visit(ones, free, k)]
    response = None
    while stack:
        try:
            task = stack[-1].send(response)
        except StopIteration as stop:
            stack.pop()
            response = stop.value
        else:
            stack.append(visit(*task))
            response = None
    return response


def price(k, w, a):
    """The smallest integer not below log2(2+a) is (1+a).bit_length()."""
    return 2*w+a+k*(1+a).bit_length()


def budgets(n):
    """In increasing price with no parameter supplied. The last price suffices."""
    for total in range(2*n+1):
        for w in reversed(range(min(n, total//2)+1)):
            for a in range(min(w, total-2*w)+1):
                k, rem = divmod(total-2*w-a, (1+a).bit_length())
                if rem == 0 and k <= n:
                    yield k, w, a


def learn(n, size, ask, stats=None, *, bounds=None, ordered=False):
    """Return an exact tree. With bounds=(k,w,a), allow failure outside the promise.

    With ordered=True and (w,a)=(1,0), a node satisfying the current
    budget uses the first three active names when available. Outside
    that local promise this search can skip earlier names.
    All budgets share one table of known minimal certificates. A word is
    sent to the membership oracle only on its first genuine request.
    """
    demand(n >= 0 and size >= 1, 'invalid target size')
    schedule = budgets(n) if bounds is None else [bounds]
    full = (1 << n)-1
    source = cache(ask)
    pair = set(), set()
    work = Counter()

    @cache
    def value(x):
        try:
            return covered(pair, x)
        except Gap:
            label = source(x)
            add(pair, full, source, label, x, size)
            return label

    result = None
    for k, w, a in schedule:
        demand(0 <= k <= n and 0 <= a <= w <= n, 'invalid bounds')
        work['trials'] += 1
        plan = trial(value, 0, full, k, w, a, work, ordered=ordered)
        if plan is not None:
            result = expand(plan, value)
            count, depth = summary(result)
            limit = min(n, k+2*w+a)
            demand(depth <= limit and count <= 1 << limit, 'expanded budget')
            work.update(leaves=count, depth=depth, root=plan.group,
                        first_batch=plan.charge)
            break
    else:
        demand(bounds is not None, 'full-table search failed')
    queries = source.cache_info().misses
    demand(queries <= (n+1)*size, 'true query count')
    if stats is not None:
        stats.update(work)
        stats.update(k=k, w=w, a=a, price=price(k, w, a), queries=queries,
                     primes=sum(map(len, pair)))
    return result
