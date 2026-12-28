"""Proper learning via two comparison paths.

All external input to the learner consists of the dimension, leaf bound,
tolerance and membership oracle. The last numeric arguments set the
constants for the structural guarantee. Neither a formula nor its cherry
numbers enter the search.
"""
from collections import Counter
from fractions import Fraction

from catalogue import catalogue
from learner import (Allowed, as_chain, binary_refinement, ceil_log, chain_partition,
                     controls, demand, direct, family, hierarchy, inside, price,
                     quotient, recover, schedule, union, write)


def scale(denominator=4, spread=1):
    """An intentionally conservative upper bound. No power of two of this size
    is formed. The actual fee below determines the output depth.
    """
    demand(type(denominator) is int and denominator >= 4 and
           type(spread) is int and spread >= 0, 'invalid structural constants')
    return (1 << 60)*denominator*(spread+1)


def controlled(pair, area, outer, parts, pieces, plans, budget, horizon, stats,
               cap):
    costs = {c & -c: len(pieces[c]) for c in parts}
    picked, z = controls(outer, costs, budget, stats, 3)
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
    legal = catalogue(refined, representatives, chosen, children, cap, stats)
    return schedule(refined, chosen, children, Allowed(representatives, legal),
                    horizon, stats)


def plan(pair, active, horizon, bound, stats, cap):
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
                    special = controlled(pair, area, outer, parts, pieces, plans,
                                         budget, horizon, stats, cap)
                    if special is not None and (current is None or special.fee < current.fee):
                        current = special
                        selected.add(area)
                        stats['wins'] += 1
                        stats['new_only'] += int(ordinary is None)
                if current is None:
                    stats['dead_trials'] += 1
                    break
            plans[area] = current
        else:
            if plans[active].fee <= bound:
                stats['accepted_wins'] = len(selected)
                stats['new_root'] = int(active in selected)
                stats['planning_budget'] = budget
                return plans[active]
            stats['fee_restarts'] += 1
    raise ValueError('no plan within the certified fee')


def learn(n, size, epsilon, oracle, *, denominator=4, spread=1):
    """Return an ordinary tree and search counts. gamma = 1/denominator."""
    eps = Fraction(epsilon)
    demand(0 < eps < 1 and size >= 1 and n >= 0, 'invalid learning parameters')
    factor = scale(denominator, spread)
    stats = Counter()
    pair = recover(n, size, oracle, stats, order=3)
    active = union(pair[1])
    if not active:
        return int(bool(pair[1])), dict(stats, fee=0, cutoff=0, leaves=1, depth=0)
    cap = ceil_log(size)
    bound, margin = 9*factor*cap, ceil_log(1/eps)
    horizon = min(active.bit_count(), 3*(bound+margin))
    program = plan(pair, active, horizon, bound, stats, cap)
    demand(1 <= program.fee <= bound, 'uncertified root')
    depth = min(horizon, 3*(program.fee+margin))
    tree = write(program, active, depth, stats)
    demand(Fraction(stats['cutoffs'], 1 << depth) <= eps, 'mass at cutoff')
    return tree, dict(stats, horizon=horizon, cutoff=depth, fee=program.fee)
