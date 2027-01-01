"""Weighted search in stages for hidden monotone formulas.

Only the learner uses membership answers. The inner game takes explicit
monotone rows. A bit and a group of bits are both represented by masks.
A group is asked as an AND, and an earlier merge is never undone.
"""
from collections import Counter
from functools import cache
from typing import NamedTuple

import guards
import incidence
import paired
import sandwich as sn
import slot_search as ss
from trees import bits, demand


class Move(NamedTuple):
    group: int
    low: object
    high: object
    extra: int  # zero for an ordinary move, or the scale of a scan


class Limit(Exception):
    """This trial exhausted its explicit allowance of states."""


def cost(mask, prices):
    return sum(prices[i] for i in bits(mask))


def partition(rows, groups, cheap):
    """Group equal columns within one price class, keeping old groups intact."""
    into = Counter()
    cols = incidence.columns(rows)
    for g in groups:
        signature = cols[g & -g]
        demand(all(cols[i] == signature for i in bits(g)), 'split old group')
        demand(g & cheap in (0, g), 'mixed group')
        if signature:
            into[signature, bool(g & cheap)] |= g
    return tuple(sorted(into.values()))


def first(rows, zero, one, total, cap, num, den):
    """Find a qualifying row, using all original positions, including ones.

    A row of price u qualifies if u < cap and each position also occurs
    in a surviving row of price strictly greater than u * num / den.
    The empty result is None. A true row is signaled by 0.
    """
    live = [v for v in rows if not v & zero]
    top = Counter()
    for v in live:
        if not v & ~one:
            return 0
        for i in bits(v):
            top[i] = max(top[i], total(v))
    for v in sorted(live, key=lambda x: (total(x), x)):
        u = total(v)
        if u >= cap:
            break
        if all(top[i]*den > num*u for i in bits(v)):
            return v
    return None


def search(rows, fees, price, room, cap, cheap, *, limit=None, stats=None):
    """Return (fee, plan), or None if no allowed exact strategy fits.

    Only ordinary moves consume room. A scan begins when their cumulative
    cheap price first reaches a new interval [q,2q) for a power of two q.
    Plans are internal. Each returned hypothesis is expanded separately.
    """
    demand(room >= 1 and cap >= 1, 'bad parameters')
    initial = incidence.minimal(rows)
    active = sn.union(initial)
    groups = tuple(bits(active))
    demand(all(fees[i] >= 1 and price[i] >= 1 and
               (i & cheap or price[i] >= cap) for i in groups), 'price class')
    if stats is None:
        stats = Counter()
    started = 0

    @cache
    def total(x):
        return cost(x, price)

    @cache
    def charge(x):
        return cost(x, fees)

    def phase(p, live, left, earned):
        return p, live, left, earned, 0, 0, 0

    def play(p, live, left, earned, q, zero, one):
        nonlocal started
        started += 1
        if limit is not None and started > limit:
            raise Limit
        if not p or 0 in p:
            return 0, int(0 in p)
        if q:
            row = first(p, zero, one, total, cap, room*room, q*q)
            if row == 0:
                return 0, 1
            if row is None:
                rest = incidence.project(p, zero, one)
                after = partition(rest, live, cheap)
                stats['regrouped'] += len(tuple(g for g in live
                                           if g & sn.union(rest))) - len(after)
                return (yield phase(rest, after, left, earned))
            g = next(g for g in live if g & row and not g & one)
            demand(g & ~cheap == 0 and g & row == g, 'bad scan group')
            stats['scan_moves'] += 1
            a = yield p, live, left, earned, q, zero | g, one
            if a is None:
                return None
            b = yield p, live, left, earned, q, zero, one | g
            if b is None:
                return None
            return charge(g)+max(a[0], b[0]), Move(g, a[1], b[1], q)

        best = None
        for g in live:
            if total(g) > left or (best is not None and charge(g) >= best[0]):
                continue
            nxt = earned + (total(g) if g & cheap else 0)
            level = 1 << (nxt.bit_length()-1) if nxt.bit_length() > earned.bit_length() else 0
            branches = []
            for reply in (0, 1):
                rest = incidence.project(p, 0 if reply else g, g if reply else 0)
                support = sn.union(rest)
                after = tuple(x for x in live if x & support)
                sol = yield rest, after, left-total(g), nxt, level, 0, 0
                if sol is None:
                    break
                branches.append(sol)
            if len(branches) == 2:
                a, b = branches
                fee = charge(g)+max(a[0], b[0])
                if best is None or fee < best[0]:
                    best = fee, Move(g, a[1], b[1], 0)
        return best

    try:
        result, states = ss.solve(phase(initial, groups, room, 0), play)
        demand(states == started, 'state count')
        return result
    finally:
        stats['stage_states'] += started
        stats['stage_max'] = max(started, stats['stage_max'])


def follow(plan, read):
    while isinstance(plan, Move):
        plan = plan.high if all(read(i) for i in bits(plan.group)) else plan.low
    demand(plan in (0, 1), 'missing answer')
    return plan


def parameters(horizon, largest):
    """Include the theoretical levels without receiving the hidden bounds."""
    base = 2
    while base*base <= horizon:
        room = base*base
        while room <= horizon:
            scale = 1
            while True:
                yield room, room//base, scale
                if scale >= largest:
                    break
                scale *= 2
            room *= base
        base += 1


def plan_game(rows, slots, horizon, stats):
    """Choose a minimax plan before seeing any game answers."""
    p = incidence.minimal(rows)
    if not p or 0 in p:
        return int(0 in p)
    active = sn.union(p)
    fees = {i: slots[i].fee for i in bits(active)}
    best = None
    limit = 3**horizon
    seen = set()
    for room, cap, scale in parameters(horizon, max(fees.values())):
        price = {i: min(cap, (f+scale-1)//scale) for i, f in fees.items()}
        cheap = sum(i for i, f in fees.items() if f < cap*scale)
        key = room, cap, tuple(price.values()), cheap
        if key in seen:
            continue
        seen.add(key)
        stats['stage_trials'] += 1
        try:
            plan = search(p, fees, price, room, cap, cheap, limit=limit, stats=stats)
        except Limit:
            stats['stage_timeouts'] += 1
            continue
        if plan is not None and (best is None or plan[0] < best[0]):
            best = plan
    if best is not None:
        stats['stage_games'] += 1
        return best[1]
    stats['stage_fallbacks'] += 1
    return None


def play_or_scan(p, read, solution):
    if solution is not None:
        return follow(solution, read)
    return any(all(read(i) for i in bits(v)) for v in p)


def one_gate(pair, raw, parts, plans, horizon, data, weights, budget, trace=None):
    """Try the two orientations and the earlier symmetry strategy.

    Replay may visit the same high game under different low histories.
    Reuse the instructions, never the output nodes or their labels.
    """
    choices = []
    memo = {}

    def finish(rows, slots, read, limit, stats):
        p = incidence.minimal(rows)
        if p not in memo:
            memo[p] = plan_game(p, slots, limit, stats)
        return play_or_scan(p, read, memo[p])

    for sign in (1, 0):
        choices.extend(paired.offered(pair, raw, parts, plans, sign, horizon,
                                      data, weights, budget, finisher=finish))
    symmetric = guards.symmetric(pair, plans, horizon, data)
    if symmetric is not None:
        choices.append((symmetric, 'classes', 1))
    plan, method, sign = min(choices, key=lambda a: a[0].fee)
    data[method] += 1
    data['dual'] += 1-sign
    plan.fee = max(1, plan.fee)
    if trace is not None:
        trace.append((horizon, sn.union(parts.values()), method, sign,
                      tuple(p.fee for p, _, _ in choices)))
    return plan


def learn(n, size, epsilon, ask, stats=None, *, trace=None):
    """Ask only for target labels. Return an ordinary tree on the original bits."""
    demand(size >= 1 and 0 < epsilon < 1, 'bad size or tolerance')
    pair = guards.recover(n, size, ask, stats)
    return paired.compile_lists(pair, size, epsilon, stats, trace=trace,
                                gate=one_gate)
