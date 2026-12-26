"""Compile and validate a tree on partially disclosed disjoint compositions.

The outer programs use Node with *instructions* as probes, never as
output. Expansion and validation at the bottom of this file return
only ordinary, fresh tests with every occurrence materialized.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache

from chain_cover import frequencies, lift
from sandwich import Missing, add, close, closures, hierarchy, inside, lists, union
from trees import Node, bits, ceil_log, demand, summary, unfold


@dataclass(slots=True, frozen=True)
class Scan:
    # Return sign if any of the bits has that value, else return 1-sign.
    mask: int
    sign: int


@dataclass(slots=True, frozen=True)
class Plan:
    area: int
    pair: tuple
    fee: int
    program: object


class Sparse(Exception):
    """The selected grouping could not certify progress at this horizon."""


def policy(pair, parts, lower_scale, k, horizon, stats):
    """Try one top gate, treating each given child plan as one slot."""
    stats['policies'] += 1
    blocks = tuple(p.area for p in parts)
    inner = {p.area: p.pair for p in parts}
    slots = {p.area & -p.area: p for p in parts}
    covers = tuple(lift(pair, blocks, inner, b) for b in (0, 1))
    stats['chains'] += sum(len(paths) for _, paths in covers)
    start = {(b, i): (0 if len(p.pair[b]) == 1 else
                      max(1, (p.fee+lower_scale-1)//lower_scale))
             for i, p in slots.items() for b in (0, 1)}
    denom = covers[0][0]*covers[1][0]

    def prices_at(zero, one, prices):
        return tuple(frequencies(covers[b], zero | one, bad,
                                 {i: prices[b, i] for i in slots})
                     for b, bad in enumerate((one, zero)))

    a, b = prices_at(0, 0, start)
    upper = a[0]*b[0]
    units = 4*k*(ceil_log(Fraction(upper, denom))+1)

    def step(state):
        zero, one, prices, left, previous, charged, bill = state
        prices = prices.copy()
        while True:
            stats['logical'] += 1
            either = prices_at(zero, one, prices)
            weight = either[0][0]*either[1][0]
            demand(weight <= previous and (not charged or
                   4*k*weight <= (4*k-1)*previous), 'potential')
            demand(bill <= units, 'fee certificate')
            if not weight:
                return int(not either[0][0])
            demand(weight >= denom, 'insufficient coverage')
            if not left:
                return 0  # no raw expansion before reaching the global horizon
            choices = []
            for sign, (total, core, private) in enumerate(either):
                for i, value in (core+private).items():
                    choices.append((Fraction(total, value), sign, i))
            demand(bool(choices), 'two compatible constant rows')
            recip, sign, i = min(choices)
            if recip > k:
                stats['sparse'] += 1
                raise Sparse
            _, core, private = either[sign]
            part = slots[i]
            both = False
            if private[i] > core[i]:
                demand(all(t.bit_count() == 1 for t in part.pair[sign]), 'disjunction')
                prog = Scan(union(part.pair[sign]), sign)
                mark = sign
                stats['private'] += 1
            elif len(part.pair[sign]) == 1:
                prog = Scan(part.pair[sign][0], 1-sign)
                mark = 1-sign
                stats['cube'] += 1
            else:
                prices[sign, i] -= 1
                demand(prices[sign, i] >= 0, 'exhausted position')
                stats['decrements'] += 1
                if prices[sign, i]:
                    previous, charged, bill = weight, True, bill+1
                    continue
                both = True
                mark = -1
                prog = part.program
                stats['paid'] += 1
            pay0 = both or mark == 0
            pay1 = both or mark == 1
            return (prog, (zero | i, one, prices, left-1, weight, pay0, bill+pay0),
                    (zero, one | i, prices, left-1, weight, pay1, bill+pay1))

    program = unfold((0, 0, start, horizon, upper, False, 0), step)
    return Plan(union(blocks), pair, lower_scale*units, program)


def frontier(tree, area, ready):
    """Maximal ready descendants, with one merge of ready siblings per complete node."""
    stack = [area]
    while stack:
        v = stack.pop()
        kids, complete = tree[v]
        group = tuple(child for child in kids if child in ready)
        if complete and len(group) > 1:
            yield group
        else:
            for child in group:
                yield (child,)
        stack.extend(child for child in reversed(kids) if child not in ready)


def compile_lists(pair, tree, k, horizon, stats, max_height=None):
    """Recover a valid partial strategy or fail the current parameter trial."""
    nodes = tuple(tree)
    active = nodes[-1]
    ready = {i: Plan(i, ((i,), (i,)), 1, Scan(i, 1)) for i in bits(active)}
    level = 0
    factor = 64*k
    scale = 1
    while active not in ready:
        if max_height is not None and level >= max_height:
            return None
        level += 1
        added = {}
        for v in nodes:
            if v in ready:
                continue
            parts = []
            for group in frontier(tree, v, ready):
                if len(group) == 1:
                    parts.append(ready[group[0]])
                else:
                    stats['merges'] += 1
                    merged = policy(inside(pair, union(group)), [ready[x] for x in group],
                                    scale, 1, horizon, stats)
                    parts.append(merged)
            try:
                added[v] = parts[0] if len(parts) == 1 else policy(
                    inside(pair, v), parts, factor*scale, k, horizon, stats)
            except Sparse:
                pass
        if not added:
            return None
        ready.update(added)
        scale *= factor**2
    return level, ready[active]


def write(plan, n, horizon, ask, stats):
    """A stack of pending outer nodes, expanded separately per path."""
    full = (1 << n)-1
    frontier_count = 0

    def step(state):
        nonlocal frontier_count
        lo, hi, left, prog, stack = state
        stats['visited'] += 1
        if not left:
            if ask(lo):
                return 1
            if not ask(hi):
                return 0
            frontier_count += 1
            return 0
        while not isinstance(prog, Scan):
            if isinstance(prog, Node):
                stack = (prog, stack)
                prog = prog.bit
                continue
            if not stack:
                x = hi if prog == 0 else lo
                if ask(x) != prog:
                    raise Missing(1-prog, x)
                return prog
            parent, stack = stack
            prog = parent.high if prog else parent.low
        i = prog.mask & -prog.mask
        demand(i and i & (lo ^ hi), 'repeated test')
        later = Scan(prog.mask ^ i, prog.sign) if prog.mask != i else 1-prog.sign
        return (i, (lo, hi ^ i, left-1, later if prog.sign else 0, stack),
                (lo | i, hi, left-1, 1 if prog.sign else later, stack))

    tree = unfold((0, full, horizon, plan.program, ()), step)
    return tree, frontier_count


def learn(n, size, epsilon, ask, *, limit=None, max_k=None, max_height=None, stats=None):
    """Learn by increasing raw horizon and frequency denominator.

    No formula, lists, structural promise or numeric bound is required.
    Optional caps make this a sound trial, returning None on exhaustion.
    The exact option epsilon=0 is for diagnostics.
    """
    demand(n >= 0 and size >= 1 and 0 <= epsilon < 1 and (limit is None or limit >= 0)
           and (max_k is None or max_k >= 1) and (max_height is None or max_height >= 0),
           'problem parameters')
    eps = Fraction(epsilon)
    query = cache(ask)
    full = (1 << n)-1
    if query(0) == query(full):
        if stats is not None:
            stats.update(depth=0, leaves=1, queries=query.cache_info().misses)
        return query(0)
    known = (set(), set())
    add(known, full, query, 1, full, size)
    out = Counter()
    answer = None
    while True:
        out['rounds'] += 1
        try:
            active = close(known, full, query, size)
            pair = lists(known)
            closures(pair, active, query)
            blocks = hierarchy(pair, active)
            for depth in range(1, 1+(n if limit is None else min(n, limit))):
                stop = min(active.bit_count(), max_k if max_k is not None else n)
                for k in range(1, stop+1):
                    out['attempts'] += 1
                    proposal = compile_lists(pair, blocks, k, depth, out, max_height)
                    if proposal is None:
                        continue
                    height, plan = proposal
                    h, mass = write(plan, n, depth, query, out)
                    if mass <= eps*(1 << depth):
                        out.update(level=height, k=k, cap=depth, unresolved=mass, fee=plan.fee)
                        answer = h
                        break
                if answer is not None:
                    break
            break
        except Missing as error:
            add(known, full, query, *error.args, size)
    if stats is not None:
        stats.update(out)
        stats.update(negatives=len(known[0]), positives=len(known[1]),
                     queries=query.cache_info().misses)
        if answer is not None:
            stats['leaves'], stats['depth'] = summary(answer)
    return answer
