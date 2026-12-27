"""Families of data requests after fixing at most three relevant positions per address.

Only representatives of blocks occur in masks. A control status is a pair
(fixed, high) with high a subset of fixed. We need no price of a hidden
comparison. The table of all complete addresses is part of the search.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'two-data' / 'code'))
from learner import bits, demand, residual, submasks, union


def at(rows, high):
    return int(any(p & ~high == 0 for p in rows))


def profiles(pair, controls):
    """Return minimal positive rows and supports for the addresses."""
    table = {}
    for high in submasks(controls):
        neg, pos = residual(pair, controls, high)
        support = union(pos)
        demand(support == union(neg) and support.bit_count() <= 3,
               'the selected control set leaves more than three positions')
        table[high] = (support, pos)
    return table


def edges(support, rows, large):
    """All oriented partner pairs in a section hiding this large input."""
    if support.bit_count() != 3 or (large & support).bit_count() != 1:
        return ()
    g = large & support
    pair = support ^ g
    # Both homogeneous partner assignments must hide g.
    if at(rows, g) or not at(rows, pair):
        return ()
    return tuple((a, pair ^ a) for a in bits(pair)
                 if at(rows, a | g) and not at(rows, a))


def groups(fees):
    """All price prefixes. One heavy child might already have been removed."""
    yield 0
    prefix = 0
    for i in sorted(fees, key=lambda j: (-fees[j], j)):
        prefix |= i
        yield prefix
        for hole in bits(prefix ^ i):
            yield prefix ^ hole


def initial_pins(supports, fees, light):
    """Every enabling data pin must appear whenever its heavy input is relevant."""
    masks = {0}
    for i in fees:
        common = light
        for s in supports:
            if s & i:
                common &= s
        demand(common.bit_count() <= 2, 'missing heavy input')
        masks.update(submasks(common))
    return masks


def cylinders(table, controls, large, light):
    """Distinct pairs of graphs on the partial control records."""
    graph = {}
    for address, (support, rows) in table.items():
        arcs = edges(support, rows, large)
        if not arcs:
            continue
        pair = support & ~large
        if not pair & ~light:
            graph[address] = (pair, 0, 0)
        elif not pair & light:
            graph[address] = (0, union(a for a, _ in arcs),
                              union(b for _, b in arcs))
    if not graph:
        return
    seen = set()
    for fixed in submasks(controls):
        for high in submasks(fixed):
            pairs, sources, sinks = set(), 0, 0
            for address, (edge, a, b) in graph.items():
                if address & fixed == high:
                    if edge:
                        pairs.add(edge)
                    sources |= a
                    sinks |= b
            key = tuple(sorted(pairs)), sources & sinks
            if key not in seen:
                seen.add(key)
                yield key


def matched(pairs, removed=0):
    selected = 0
    for pair in pairs:
        if not pair & (selected | removed):
            selected |= pair
    return selected


def families(table, controls, fees, light, cap, stats):
    """The proof can use different control records for the two sets.

    Pooling sets across guesses only enlarges the permitted family.
    The fixed cap bounds the logarithm of the target's leaf budget.
    """
    supports = {s for s, _ in table.values()}
    pins = initial_pins(supports, fees, light)
    covers, conflicts = set(pins), {0}
    for large in groups(fees):
        if not large:
            continue
        stats['prefixes'] += 1
        for pairs, common in cylinders(table, controls, large, light):
            stats['graphs'] += 1
            if common.bit_count() <= cap:
                conflicts.add(common)
            for fixed in pins:
                chosen = matched(pairs, fixed)
                if chosen.bit_count() <= 2*(1+cap):
                    covers.add(chosen | fixed)
    stats['max_cover'] = max(stats['max_cover'], max(x.bit_count() for x in covers))
    stats['max_conflict'] = max(stats['max_conflict'], max(x.bit_count() for x in conflicts))
    return covers, conflicts, supports


def subsets(covers, conflicts, supports):
    """Close under taking subsets. A maximal mask is expanded only once."""
    upper = {b | u | s for b in covers for u in conflicts for s in supports}
    legal = set()
    for mask in sorted(upper, key=lambda i: -i.bit_count()):
        if mask not in legal:
            legal.update(submasks(mask))
    return legal


def catalogue(pair, controls, parts, children, cap, stats):
    """Build the data table passed to the ordinary cost minimizer."""
    fees = {block & -block: plan.fee for block, plan in zip(parts, children)
            if not plan.chain}
    light = union(pair[1]) & ~(controls | union(fees))
    table = profiles(pair, controls)
    families0 = families(table, controls, fees, light, cap, stats)
    legal = subsets(*families0)
    previous = subsets({0}, {0}, families0[-1])
    demand(previous <= legal, 'support removed')
    stats['catalogues'] += 1
    stats['extras'] += len(legal - previous)
    stats['largest'] = max(stats['largest'], len(legal))
    return legal
