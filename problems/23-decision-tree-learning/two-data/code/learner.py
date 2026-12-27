"""Recover two prime lists and compile an ordinary tree with hidden controls.

A logical position is the lowest one-bit mask of its raw child. The
training algorithm never receives a partition, a row, or a price.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'gate-rank' / 'code'))
from trees import bits, ceil_log, demand
from sandwich import (Missing, add, close, closures, hierarchy, inside, lists,
                      quotient, union)
from slot_search import (as_chain, binary_refinement, chain_partition, chain_rows,
                         direct, expose, family, hole, price, schedule, separates,
                         write)

MULTIPLIER = 18


def submasks(mask):
    """All submasks, including zero."""
    current = mask
    while True:
        yield current
        if not current:
            return
        current = (current-1) & mask


def residual(pair, fixed, high):
    """Project and minimize the two lists independently on a control slice."""
    result = []
    for b, side in enumerate(pair):
        adverse = (fixed ^ high) if b else high
        candidates = {p & ~fixed for p in side if not p & adverse}
        result.append(tuple(sorted(p for p in candidates
                                   if not any(q != p and not q & ~p for q in candidates))))
    return tuple(result)


def obstruction(pair, used, stats):
    """Return ('gap',word), ('branch',set) or ('ok',0).

    The same test handles partial and complete row lists. Every arm of
    a branching set is an unselected logical position. Every valid
    control set of a witnessing total extension meets that set.
    """
    for side in pair:
        for row in side:
            free = row & ~used
            if free.bit_count() > 2:
                stats['triples'] += 1
                i = free & -free
                j = (free ^ i) & -(free ^ i)
                z = free ^ i ^ j
                return 'branch', i | j | (z & -z)
    active = union(pair[1])
    data = active ^ used
    for high in submasks(used):
        stats['slices'] += 1
        small = residual(pair, used, high)
        if 0 in small[0] or 0 in small[1]:
            continue
        # A missing opposite witness after restriction is itself a hole.
        # An extreme with one listed position removed is not covered by
        # the same sign, since the restricted rows were minimized.
        witnesses = {}
        for b, side in enumerate(small):
            for row in side:
                for i in bits(row):
                    if i in witnesses:
                        continue
                    opposite = next((q for q in small[1-b] if row & q == i), None)
                    if opposite is None:
                        stats['deletion_holes'] += 1
                        z = row ^ i
                        return 'gap', high | (z if b else data ^ z)
                    witnesses[i] = (opposite, row) if not b else (row, opposite)
                    if len(witnesses) == 3:
                        # Three simultaneous pivots. A control set avoiding
                        # all conflicts allows one fixing exposing the three.
                        positive, negative = map(union, zip(*witnesses.values()))
                        clash = positive & negative
                        demand(3 <= clash.bit_count() <= 6 and not used & clash,
                               'invalid set of conflicting pins')
                        stats['clashes'] += 1
                        return 'branch', clash
        # Only positions in residual rows can affect coverage.
        live = union(witnesses)
        demand(live.bit_count() <= 2, 'large residual')
        for z in submasks(live):
            if all(row & z for row in small[0]) and all(row & ~z for row in small[1]):
                stats['tiny_holes'] += 1
                return 'gap', high | z
    return 'ok', 0


def controls(pair, costs, budget, stats):
    """Trial search. A failed trial never certifies completeness."""
    stack = [(0, budget)]
    while stack:
        used, left = stack.pop()
        stats['trials'] += 1
        mode, value = obstruction(pair, used, stats)
        if mode == 'ok':
            return used, None
        if mode == 'gap':
            demand(all(q & value for q in pair[0]) and
                   all(p & ~value for p in pair[1]), 'invalid logical gap')
            return None, value
        for i in bits(value):
            if costs[i] <= left:
                stack.append((used | i, left-costs[i]))
            else:
                stats['cuts'] += 1
    return None, None


def complete(pair, blocks, budget, ask, stats):
    """Finish a partial list pair from the bottom up."""
    prices = {}
    for area, (parts, pure) in blocks.items():
        raw = inside(pair, area)
        if parts and not pure:
            logical = quotient(raw, parts)
            costs = {p & -p: 1 for p in parts}
            cover, z = controls(logical, costs, budget, stats)
            if cover is None and z is None:
                keep = family(parts, prices, 1 << budget, stats)
                tree = separates(logical, keep, stats)
                if tree is None:
                    return False
                z = hole(logical, tree, stats)
                stats['price_separations'] += 1
            if z is not None:
                x = expose(pair, area, parts, z)
                stats['gaps'] += 1
                stats['internal_gaps'] += int(area != union(pair[1]))
                raise Missing(ask(x), x)
        prices[area] = price(raw)
    return True


def recover(n, size, oracle, stats):
    """Only the work up to a restart can make further oracle calls."""
    full = (1 << n)-1

    @cache
    def ask(x):
        demand(0 <= x <= full, 'word out of range')
        y = oracle(x)
        demand(y in (0, 1), 'non-Boolean label')
        return int(y)

    a, b = ask(0), ask(full)
    demand(a <= b, 'bad corners')
    if a == b:
        pair = ((0,), ()) if not a else ((), (0,))
    elif chain := as_chain(full, ask):
        pair = chain_rows(chain)
    else:
        known = set(), set()
        add(known, full, ask, 1, full, size)
        budget = 0
        while True:
            stats['passes'] += 1
            try:
                active = close(known, full, ask, size)
                pair = lists(known)
                closures(pair, active, ask)
                blocks = hierarchy(pair, active)
                while not complete(pair, blocks, budget, ask, stats):
                    budget += 1
                    demand(budget <= n, 'exhausted all recovery trials')
                stats['recovery_budget'] = budget
                break
            except Missing as err:
                add(known, full, ask, *err.args, size)
    demand(sum(map(len, pair)) <= size, 'too many primes')
    stats.update(queries=ask.cache_info().misses, negative=len(pair[0]),
                 positive=len(pair[1]))
    return pair


class Allowed:
    """Represent the admissible supports without listing every pair."""
    def __init__(self, controls):
        self.controls = controls

    def __contains__(self, touched):
        return (touched & ~self.controls).bit_count() <= 2


def controlled(pair, area, outer, parts, pieces, plans, budget, horizon, stats):
    costs = {c & -c: len(pieces[c]) for c in parts}
    picked, z = controls(outer, costs, budget, stats)
    demand(z is None, 'known quotient is incomplete')
    if picked is None:
        return None
    chains = tuple(p for c in parts if c & picked for p in pieces[c])
    data = tuple(c for c in parts if not c & picked)
    chosen = chains+data
    demand(len(chains) <= budget and sum(chosen) == area, 'bad control partition')
    representatives = sum(c & -c for c in chains)
    refined = quotient(inside(pair, area), chosen)
    children = []
    for block in chains:
        pos = inside(pair, block)[1]
        chain = as_chain(block, lambda x: int(any(q & x == q for q in pos)))
        demand(chain and sum(i for i, _ in chain) == block, 'invalid chain module')
        children.append(direct(chain))
    children.extend(plans[c] for c in data)
    stats['refinements'] += int(len(chosen) > len(parts))
    stats['data_plans'] += 1
    return schedule(refined, chosen, children, Allowed(representatives), horizon, stats)


def plan(pair, active, horizon, bound, stats):
    chain = as_chain(active, lambda x: int(any(not p & ~x for p in pair[1])))
    if chain:
        return direct(chain)
    blocks = hierarchy(pair, active)
    pieces = chain_partition(pair, blocks)
    data, prices = [], {}
    for area, parts in binary_refinement(blocks):
        raw = inside(pair, area)
        prices[area] = price(raw)
        chain = as_chain(area, lambda x: int(any(not p & ~x for p in raw[1])))
        data.append((area, parts, chain, None if chain else quotient(raw, parts)))
    for budget in range(active.bit_count()+1):
        plans = {}
        selected = set()
        stats['attempts'] += 1
        for area, parts, chain, outer in data:
            if chain:
                current = direct(chain)
            else:
                keep = family(parts, prices, 1 << budget, stats)
                ordinary = schedule(outer, parts, [plans[c] for c in parts],
                                    keep, horizon, stats)
                current = ordinary
                if len(parts) > 2:
                    special = controlled(pair, area, outer, parts, pieces,
                                         plans, budget, horizon, stats)
                    if special is not None and (current is None or special.fee < current.fee):
                        current = special
                        selected.add(area)
                        stats['control_wins'] += 1
                        stats['control_only'] += int(ordinary is None)
                if current is None:
                    stats['dead_trials'] += 1
                    break
            plans[area] = current
        else:
            if plans[active].fee <= bound:
                # Earlier counters include discarded trials. Only the
                # accepted root identifies the strategy used at the top.
                stats['accepted_wins'] = len(selected)
                stats['control_root'] = int(active in selected)
                stats['planning_budget'] = budget
                return plans[active]
            stats['fee_restarts'] += 1
    raise ValueError('no certified plan')


def learn(n, size, epsilon, oracle):
    """Return a fully expanded independent tree and training statistics."""
    eps = Fraction(epsilon)
    demand(0 < eps < 1 and size >= 1 and n >= 0, 'input')
    stats = Counter()
    pair = recover(n, size, oracle, stats)
    active = union(pair[1])
    if not active:
        return int(bool(pair[1])), dict(stats, fee=0, cutoff=0, leaves=1, depth=0)
    bound, margin = 9*MULTIPLIER*ceil_log(size), ceil_log(1/eps)
    horizon = min(n, 3*(bound+margin))
    program = plan(pair, active, horizon, bound, stats)
    demand(1 <= program.fee <= bound, 'uncertified root')
    depth = min(horizon, 3*(program.fee+margin))
    tree = write(program, active, depth, stats)
    demand(Fraction(stats['cutoffs'], 1 << depth) <= eps, 'mass at cutoff')
    return tree, dict(stats, horizon=horizon, cutoff=depth, fee=program.fee)
