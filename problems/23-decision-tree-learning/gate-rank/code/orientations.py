"""Learn when the control answers can change the orientation of a matroid.

A position is a singleton bit mask. The algorithm knows neither the controls
nor a bound on paired restrictions. It expands every occurrence in the output.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb

import matroid as mt
import matroid_local as ml
import sandwich as sn
from sections import Gap, covered, subsets
from trees import bits, demand, summary, unfold


def recognize(ask, ones, free, size):
    """Return live positions and a legal orientation, or None if both fail."""
    for dual in (0, 1):
        live = mt.recognize(ask, ones, free, dual, size)
        if live is not None:
            return live, dual
    return None


def minimal(ask, ones, free, size):
    """Start with a mixed section. Retain a pin if mixedness persists."""
    for i in bits(free):
        if recognize(ask, ones, free ^ i, size) is None:
            free ^= i
        elif recognize(ask, ones | i, free ^ i, size) is None:
            free ^= i
            ones |= i
    demand(free.bit_count() >= 4 and not free & ones, 'bad mixed restriction')
    return ones, free


def ordered(ask, ones, free, size):
    """A short initial segment must meet each compatible extension.

    At seven or more slots the classification gives two forms. A winning
    pair distinguishes the first. In the second the leaf promise pays for
    checking the central layer.
    """
    slots = tuple(bits(free))
    n = len(slots)
    if n <= 6:
        return 'small', slots
    center = free
    pairs = 0
    for i, j in combinations(slots, 2):
        if ask(ones | i | j):
            center &= i | j
            pairs += 1
    if pairs:
        demand(center.bit_count() == 1 and pairs == n-1, 'bad center')
        return 'center', (center, *bits(free ^ center))

    r = (n+1)//2
    demand(n == 2*r-1 and comb(n, r)-r <= size, 'middle layer or leaf promise')
    for group in combinations(slots, r-1):
        if ask(ones | sum(group)):
            missing = tuple(bits(free ^ sum(group)))
            order = tuple(i for pair in zip(missing, group) for i in pair)
            return 'middle', (*order, missing[-1])
    raise ValueError('missing exceptional winner')


def surcharge(index):
    """Zero at positions 1..6, one at 7..12, two at 13..24, and so on."""
    return ((index-1)//6).bit_length()


def frontier(ask, size, prices, cap, stats):
    """Yield charge, controls, live sets and orientations at first successes.

    On partial lists an uncovered query aborts the current pass.
    """
    full = sum(prices)
    query = cache(ask)
    pending = [(0, 0)]
    seen = {}
    while pending:
        chosen, spent = pending.pop()
        if seen.get(chosen, cap+1) <= spent:
            continue
        seen[chosen] = spent
        stats['trials'] += 1
        free = full ^ chosen
        sections = []
        for word in subsets(chosen):
            stats['cells'] += 1
            result = recognize(query, word, free, size)
            if result is not None:
                sections.append(result)
                continue
            if spent < cap:
                ones, used = minimal(query, word, free, size)
                kind, order = ordered(query, ones, used, size)
                stats[kind+'_minors'] += 1
                stats['max_minor'] = max(stats['max_minor'], len(order))
                for rank in reversed(range(1, len(order)+1)):
                    i = order[rank-1]
                    charge = spent + prices[i] + surcharge(rank)
                    if charge <= cap:
                        pending.append((chosen | i, charge))
            break
        else:
            yield spent, chosen, sections

    # At full price, the whole table is affordable. Cover every word
    # explicitly so that a provisional success certifies totality.
    total = sum(prices.values())
    if total <= cap:
        for x in subsets(full):
            query(x)
        stats['whole_tables'] += 1
        yield total, full, [(0, 0)]


def search(ask, size, cost, child, limit, stats):
    """Stop when the charge plus the largest surviving sum fits."""
    for spent, chosen, sections in frontier(ask, size, cost, limit, stats):
        worst = max(sum(child[i] for i in bits(row)) for row, _ in sections)
        if spent+worst <= limit:
            signs = {side for row, side in sections if row}
            # 2 means both orientations were used. A threshold admits either.
            mode = 2 if len(signs) == 2 else next(iter(signs), 0)
            return mt.Choice(spent+worst, chosen, mode)
    return None


def choose(ask, size, cost, child, stats):
    for bound in range(sum(cost.values())+1):
        result = search(ask, size, cost, child, bound, stats)
        if result is not None:
            demand(result.cost == bound, 'skipped a smaller search bound')
            return result
    raise ValueError('full table did not suffice')


def proposals(pair, cost, size, cap, stats):
    """The local compiler compares several plans at the same budget."""
    def value(word):
        return covered(pair, word)

    passed = set()
    for _, used, _ in frontier(value, size, cost, cap, stats):
        if used not in passed:
            passed.add(used)
            yield used


def learn_flat(n, size, ask, stats=None, *, shortcut=True):
    """Exact global-control learner. Accumulate only genuine certificates."""
    demand(n >= 0 and size >= 1, 'invalid size')
    full = (1 << n)-1
    query = cache(ask)
    data = Counter()
    unit = {i: 1 for i in bits(full)}
    pair = mt.first_pass(full, query, size, data) if shortcut else None
    if pair is None:
        pair = set(), set()

    def label(word):
        return covered(pair, word)

    while True:
        try:
            choice = choose(label, size, unit, dict.fromkeys(unit, 0), data)
            break
        except Gap as gap:
            word = gap.args[0]
            data['gaps'] += 1
            sn.add(pair, full, query, query(word), word, size)

    def step(state):
        low, high = state
        if label(low) == label(high):
            return label(low)
        remaining = (high ^ low) & choice.controls
        i = (remaining & -remaining) if remaining else mt.pivot(label, low, high)
        return i, (low, high ^ i), (low | i, high)

    tree = unfold((0, full), step)
    count, depth = summary(tree)
    used = choice.controls.bit_count()
    demand(used <= choice.cost and count <= (n+1)*size << used, 'flat expansion')
    if stats is not None:
        stats.update(data)
        stats.update(queries=query.cache_info().misses, charge=choice.cost,
                     controls=choice.controls, used=used, mode=choice.dual,
                     leaves=count, depth=depth)
    return tree


def recover(n, size, ask, stats=None, *, shortcut=True):
    """Discover the paired prime lists using the switching search."""
    return mt.recover(n, size, ask, stats, shortcut=shortcut, locate=search)


def learn(n, size, epsilon, ask, stats=None, *, shortcut=True):
    """Add control charges along the hierarchy of modules."""
    demand(0 < epsilon < 1, 'bad tolerance')
    pair = recover(n, size, ask, stats, shortcut=shortcut)
    return mt.compile_lists(pair, size, epsilon, stats, choose=choose)


def learn_local(n, size, epsilon, ask, stats=None, *, shortcut=True):
    """Try a common search width at every level."""
    demand(0 < epsilon < 1, 'bad tolerance')
    pair = recover(n, size, ask, stats, shortcut=shortcut)
    return ml.compile_lists(pair, size, epsilon, stats, propose=proposals)
