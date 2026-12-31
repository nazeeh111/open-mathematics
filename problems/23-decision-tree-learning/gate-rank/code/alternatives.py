"""Find marks and evaluate repeated calls, including overlapping groups.

Every group of mixed rows has a private marked slot. Other marked
slots may be shared between groups. Unmarked conditions are tested
first, keeping all possible alternatives until actually refuted.
"""
from collections import Counter
from fractions import Fraction

import guards
import incidence
import sandwich as sn
import slot_search as ss
from trees import bits, demand


def anchored(rows, high):
    """Each distinct nonempty high trace must have its own marked slot."""
    seen = other = 0
    groups = {row & high for row in rows} - {0}
    for group in groups:
        other |= seen & group
        seen |= group
    return all(g & ~other for g in groups)


def partition(block, columns):
    """Represent this row mask as a disjoint union of entire columns.

    Return the chosen slots as a bit set. At each step the column
    covering the first uncovered row must lie inside the remainder.
    """
    options = [(i, rows) for i, rows in columns.items() if rows and not rows & ~block]
    ready = {block: 0}
    stack = [block]
    while stack:
        left = stack.pop()
        if left == 0:
            return ready[0]
        first = left & -left
        for i, rows in options:
            if rows & first and not rows & ~left and left ^ rows not in ready:
                ready[left ^ rows] = ready[left] | i
                stack.append(left ^ rows)
    return None


def complete(rows, columns, forced):
    """Test if some valid marking contains forced nonchain slots."""
    blocks = {}
    for j, row in enumerate(rows):
        key = row & forced
        if key:
            blocks[key] = blocks.get(key, 0) | (1 << j)
    selected = forced
    for block in blocks.values():
        cover = partition(block, columns)
        if cover is None:
            return None
        selected |= cover
    demand(anchored(rows, selected), 'missing private slot')
    return selected


def mark(rows, cost, horizon):
    """Minimize the proof index. Cost has one entry per nonchain.

    At an orientation above the horizon use no marks in this trial.
    This keeps the total search time single exponential in the horizon.
    """
    columns = incidence.columns(rows)
    deg = max(v.bit_count() for v in columns.values())
    step = deg.bit_length()  # ceil(log2(deg+1))
    largest = max(cost.values(), default=0)
    hi = largest + step
    if deg > horizon:
        return hi, 0
    lo = max(step, largest)
    chosen = 0
    while lo < hi:
        mid = (lo+hi)//2
        forced = sum(i for i, v in cost.items() if v+step > mid)
        witness = complete(rows, columns, forced)
        if witness is None:
            lo = mid+1
        else:
            hi = mid
            chosen = witness
    return lo, chosen


def minimal(groups):
    """Shrink an enabling set. Each alternative is a set of low positions."""
    pool = sn.union(u for group in groups.values() for u in group)
    for i in bits(pool):
        smaller = pool ^ i
        if all(any(not u & ~smaller for u in options) for options in groups.values()):
            pool = smaller
    return pool


def finish(mixed, high, status, scan, trace):
    """Choose all alternatives before scanning. Keep the observed ones
    in the row labels and eliminate only rows hit by observed zeros.
    """
    demand(anchored(mixed, high), 'missing private slot')
    while True:
        zero, one = status()
        groups = {}
        for row in mixed:
            if not row & zero:
                groups.setdefault(row & high, []).append(row & ~high)
        undecided = [g for g, opts in groups.items() if not any(not u & ~one for u in opts)]
        if not undecided:
            return tuple(groups)
        V = minimal(groups)
        if trace is not None:
            trace.append(('cover', V))
        choices = [(g, next(u for u in groups[g] if not u & ~V)) for g in undecided]
        for g, u in choices:
            # A zero from an earlier scan already defeats this choice.
            known_zero, known_one = status()
            if not u & known_zero and not any(not v & ~known_one for v in groups[g]):
                scan(u)


def one_gate(pair, raw, parts, plans, costs, horizon, data, trace=None):
    cost = {i: costs[i] for i in plans if not plans[i].chain}
    options = []
    simple = guards.symmetric(pair, plans, horizon, data)
    if simple is not None:
        options.append((simple, 'classes', 1, 0))
    bound = max(cost.values(), default=0) if simple is not None else None
    for sign in (1, 0):
        price, high = mark(pair[sign], cost, horizon)
        if bound is None or price < bound:
            bound = price
        occurrence = incidence.columns(pair[sign])
        if any(occurrence[i].bit_count() > 1 for i in bits(high)):
            data['repeated'] += 1
        if high & ~sum(cost):
            data['helpers'] += 1
        data['largest_mark'] = max(data['largest_mark'], high.bit_count())
        for plan, method, side in guards.priced(pair, raw, parts, plans, sign, horizon,
                                                data, selected=high, resolver=finish):
            options.append((plan, method, side, high))
    # The repeated and helper counters above include losing candidates.
    # The best actual fee is at most the fee of the choice proving bound.
    out, which, b, marked = min(options, key=lambda q: q[0].fee)
    if trace is not None:
        trace.append((horizon, sn.union(parts.values()), which, b, marked,
                      cost, tuple(p.fee for p, _, _, _ in options)))
    out.fee = max(1, out.fee)
    data[which] += 1
    data['dual'] += 1-b
    return out, bound


def compile_nodes(pair, hierarchy, horizon, data, trace=None):
    programs = {}
    costs = {}
    for area, (blocks, _) in hierarchy.items():
        raw = sn.inside(pair, area)
        line = ss.as_chain(area, lambda x: any(p & x == p for p in raw[1]))
        if line:
            demand(sum(i for i, _ in line) == area, 'unused bit in a chain')
            programs[area] = ss.direct(line)
            programs[area].fee = 4
            costs[area] = 0
            continue
        parts = {c & -c: c for c in blocks}
        slots = {i: programs[c] for i, c in parts.items()}
        labels = {i: costs[c] for i, c in parts.items()}
        outer = sn.quotient(raw, blocks)
        programs[area], costs[area] = one_gate(outer, raw, parts, slots, labels, horizon, data, trace)
    final = sn.union(pair[1])
    data['index'] = costs[final]
    return programs[final]


def compile_lists(pair, size, epsilon, stats=None, *, trace=None):
    """Try increasing horizons. Count every interrupted occurrence."""
    eps = Fraction(epsilon)
    demand(size >= 1 and 0 < eps < 1, 'bad size or tolerance')
    active = sn.union(pair[1])
    n = active.bit_count()
    if not n or ss.as_chain(active, lambda x: any(p & x == p for p in pair[1])):
        return guards.compile_lists(pair, size, eps, stats)
    data = Counter()
    nodes = sn.hierarchy(pair, active)
    horizon = 1
    while True:
        data['rounds'] += 1
        program = compile_nodes(pair, nodes, horizon, data, trace)
        chosen = guards.cutoff(program, n, horizon, eps)
        if chosen is not None:
            break
        demand(horizon < n, 'failed after reading the whole input')
        horizon = min(2*horizon, n)
    depth, risk = chosen
    tree = guards.write(program, active, depth, data)
    if stats is not None:
        stats.update(data)
        stats.update(horizon=horizon, cutoff=depth, fee=program.fee,
                     cutoffs=data['cutoffs'], error=guards.matroid.error_text(risk))
    return tree


def learn(n, size, epsilon, ask, stats=None, *, trace=None):
    """Use only a leaf bound, an error tolerance and membership queries."""
    demand(0 < epsilon < 1, 'accuracy outside (0,1)')
    pair = guards.recover(n, size, ask, stats)
    return compile_lists(pair, size, epsilon, stats, trace=trace)
