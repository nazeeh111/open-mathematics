"""Proper learning with bounded sections and hidden lower-level slots.

Inputs are a dimension, leaf promise, tolerance and adaptive membership
oracle. cap and levels fix a learner. No decomposition, prices, controls,
levels of individual nodes or search budget are inputs.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations

import sandwich as sn
import sections as sc
import slot_search as ss
from trees import bits, ceil_log, demand, summary, unfold


def obstruction(ask, active, known, cap):
    """Return a small bad restriction or the section support at each word."""
    cells = {}
    data = active ^ known
    for x in sc.subsets(known):
        slots = sc.support(ask, x, data, cap)
        if slots is not None:
            cells[x] = slots
            continue
        base, free = x, data
        for i in bits(data):
            if free.bit_count() <= 2*cap+1:
                break
            for pin in (0, i):
                if sc.support(ask, base | pin, free ^ i, cap) is None:
                    free ^= i
                    base |= pin
                    break
        demand(cap < free.bit_count() <= 2*cap+1, 'bad restriction')
        return free, None
    return None, cells


def select(pair, low, budget, cap, stats):
    """Controls can only be chosen from low. A gap can interrupt any word."""
    active = sn.union(pair[1])

    @cache
    def ask(x):
        return sc.covered(pair, x)

    todo, seen = [0], set()
    while todo:
        picked = todo.pop()
        if picked in seen:
            continue
        seen.add(picked)
        stats['control_trials'] += 1
        bad, cells = obstruction(ask, active, picked, cap)
        if cells is not None:
            return picked, cells
        if picked.bit_count() < budget:
            todo.extend(picked | i for i in reversed(tuple(bits(bad & low))))
    return None


def complete(pair, blocks, budget, cap, ask, stats):
    for area, (parts, pure) in blocks.items():
        if not parts or pure:
            continue
        logical = sn.quotient(sn.inside(pair, area), parts)
        try:
            if select(logical, sn.union(logical[1]), budget, cap, stats) is None:
                return False
        except sc.Gap as hole:
            x = ss.expose(pair, area, parts, hole.args[0])
            stats['gaps'] += 1
            raise sn.Missing(ask(x), x) from None
    return True


def _recover(n, size, ask, cap, stats):
    full = (1 << n)-1
    if ask(0) == ask(full):
        return ((0,), ()) if not ask(0) else ((), (0,))
    chain = ss.as_chain(full, ask)
    if chain:
        return ss.chain_rows(chain)
    known = set(), set()
    sn.add(known, full, ask, 1, full, size)
    budget = 0
    while True:
        stats['passes'] += 1
        try:
            active = sn.close(known, full, ask, size)
            pair = sn.lists(known)
            sn.closures(pair, active, ask)
            blocks = sn.hierarchy(pair, active)
            while not complete(pair, blocks, budget, cap, ask, stats):
                budget += 1
                demand(budget <= n, 'exhausted search')
            stats['recovery_budget'] = budget
            return pair
        except sn.Missing as error:
            sn.add(known, full, ask, *error.args, size)


def recover(n, size, ask, stats=None, *, cap=3):
    demand(n >= 0 and size >= 1 and cap >= 2, 'invalid parameters')
    query = cache(ask)
    data = Counter()
    pair = _recover(n, size, query, cap, data)
    demand(sum(map(len, pair)) <= size, 'invalid leaf promise')
    if stats is not None:
        stats.update(data)
        stats.update(queries=query.cache_info().misses, positives=len(pair[1]),
                     negatives=len(pair[0]))
    return pair


def select_hits(edges, weights):
    """Weighted hitting set. Select one tight vertex even on a zero step."""
    left = weights.copy()
    take = 0
    for e in sorted(set(edges)):
        if not e or e & take:
            continue
        delta = min(left[i] for i in bits(e))
        for i in bits(e):
            left[i] -= delta
        take |= next(i for i in bits(e) if not left[i])
    return take


def cubes(controls, limit):
    """Possible records at a hit. Continuing prefixes leave both values open."""
    for k in range(min(controls.bit_count(), limit)+1):
        for mask in combinations(bits(controls), k):
            for ones in sc.subsets(sum(mask)):
                yield sum(mask), ones


def experiment(cap):
    return 16*(1 << cap)*(cap+4)


def charge(scale, cap):
    return 9*scale*experiment(cap)*(1+cap)*(2*cap+1)*((1 << cap)+2)


def next_scale(scale, cap):
    return 32*charge(scale, cap)


def top_scale(levels, cap):
    return 4*next_scale(1, cap)**(2*levels)


def menus(pair, cells, high, absent=0):
    """The function on high slots at each control and relevant low word.

    Each table is (support, bit). The bit distinguishes OR from AND on
    two or more positions. For constants it is the value of the table.
    """
    @cache
    def ask(x):
        return sc.covered(pair, x)

    records = {}
    for word, slots in cells.items():
        visible = slots & ~high
        rest = slots & high & ~absent
        row = {}
        for y in sc.subsets(visible):
            base = word | y
            live = sc.support(ask, base, rest, rest.bit_count())
            if not live:
                row[y] = 0, ask(base)
            elif all(ask(base | i) for i in bits(live)):
                row[y] = live, 1
            elif all(not ask(base | (live ^ i)) for i in bits(live)):
                row[y] = live, 0
            else:
                return None
        records[word] = (visible, row)
    return records


def edges_at(records, predicate, read, ones):
    """Compute all low data supports under actual pins. No artificial pins."""
    out = {}
    for word, (visible, row) in records.items():
        free = visible & ~read
        base = visible & ones
        # The predicate can be nonmonotone. Inspect both ends of every edge.
        out[word] = sum(i for i in bits(free) if any(
            predicate(row[base | x]) != predicate(row[base | x | i])
            for x in sc.subsets(free ^ i)))
    return out


class Masks:
    """Downward closure, represented by generators. Controls are unrestricted."""

    def __init__(self, controls, groups):
        self.controls = controls
        self.groups = tuple(sorted(set(groups)))

    def __contains__(self, mask):
        data = mask & ~self.controls
        return any(not data & ~group for group in self.groups)


def enumerate_hits(records, picked, weights, high_cost, scale0, bound, cap, stats):
    """All low data masks in the gap phases and the final identification.

    A threshold dispatches to one of the gap predicates, using the same
    supports for a predicate and its complement. The last phase can use
    any visible table for an identity test.
    """
    count = picked.bit_count()
    scale = next_scale(scale0, cap)
    limit = 16*charge(scale0, cap)
    tables = tuple(sorted({t for _, row in records.values() for t in row.values()}))
    scores = {t: sum(high_cost[i] for i in bits(t[0])) for t in tables}

    @cache
    def choices(target, read, ones, width):
        stats['history_states'] += 1
        if isinstance(target, int):
            def predicate(t):
                return scores[t] >= 9*scale*target
        else:
            def predicate(t):
                return t == target
        edges = edges_at(records, predicate, read, ones)
        values = set()
        for fixed, word in cubes(picked, width):
            hits = select_hits((edge for x, edge in edges.items() if x & fixed == word),
                               weights)
            if hits:
                values.add(hits)
        return sorted(values)

    def extend(start, q, tests, rounds, width):
        current = frontier = start
        for _ in range(rounds):
            fresh = set()
            for read, ones in sorted(frontier):
                for test in tests:
                    for hits in choices(test, read, ones, width):
                        cost = sum(weights[i] for i in bits(hits))
                        if cost > 9*cap*scale0*experiment(cap)*q:
                            stats['over_budget_hits'] += 1
                            continue
                        stats['hit_extensions'] += 1
                        fresh.update((read | hits, ones | z) for z in sc.subsets(hits))
            frontier = fresh - current
            if not frontier:
                break
            current = current | frontier
        return current

    initial = {(0, 0)}
    possible = initial.copy()
    if high_cost:
        for g in range(bound+1):
            current = initial
            q = 1
            while q < g:
                tests = (g-q, g-(cap+1)*q)
                # For q >= g the gap test has no hits. Earlier stops are
                # included because extend also allows zero new hits.
                current = extend(current, q, tests, 2*cap+1, min(count, limit*q))
                q *= 2
            possible.update(current)
    stats['preliminary'] += len(possible)
    # Permit the largest cap on weight for the final, constant number of tests.
    final = extend(possible, 2*max(1, count, bound), tables,
                   ((1 << cap)+1)*(2*cap+1), count)
    return {read for read, _ in final}, {s for s, _ in tables}


def histories(pair, picked, cells, high, programs, cap, scale0, bound, stats):
    """A None result rejects an impure high section. No true prices are used."""
    scale = next_scale(scale0, cap)
    weights = {i: 4 if p.chain else max(1, p.fee)
               for i, p in programs.items() if not high & i}
    groups = set()
    for absent in (0, *bits(high)):
        records = menus(pair, cells, high, absent)
        if records is None:
            demand(not absent, 'lost restriction closure')
            stats['shape_failures'] += 1
            return None
        # In the subcube case all preliminary data pins lie in ANY
        # original section in which the designated high slot matters.
        extra = next(z & ~high for z in cells.values() if z & absent) if absent else 0
        if absent:
            groups.add(extra | absent)
        high_cost = {i: programs[i].fee+4*scale for i in bits(high ^ absent)}
        masks, supports = enumerate_hits(records, picked, weights, high_cost,
                                         scale0, bound, cap, stats)
        groups.update(read | extra | support for read in masks for support in supports)
        stats['max_high'] = max(stats['max_high'], max(x.bit_count() for x in supports))
    stats['generators'] += len(groups)
    stats['max_data'] = max(stats['max_data'], max(g.bit_count() for g in groups))
    return Masks(picked, groups)


def direct(chain):
    plan = ss.direct(chain)
    plan.fee = 3
    return plan


def schedule(pair, parts, children, keep, horizon, stats):
    """Interleave chains, or ask for a nonchain slot at its certified fee.

    Each entry is 0 if untouched, a prefix length if positive, or -1/-2
    once the value (0/1 respectively) has been found.
    """
    labels = tuple(c & -c for c in parts)

    def play(life, state):
        high = sum(i for i, v in zip(labels, state) if v == -2)
        low = sum(i for i, v in zip(labels, state) if v == -1)
        if any(p & high == p for p in pair[1]):
            return 0, 1
        if any(p & low == p for p in pair[0]):
            return 0, 0
        if not life:
            return 0, None
        touched = sum(i for i, v in zip(labels, state) if v)
        best = None
        for k, (v, i, child) in enumerate(zip(state, labels, children)):
            if v < 0 or touched | i not in keep:
                continue
            a, b = -1, -2
            key = child
            if child.chain:
                key, stop = child.chain[v]
                if stop == 0:
                    b = v+1
                if stop == 1:
                    a = v+1
            left = yield life-1, state[:k]+(a,)+state[k+1:]
            if left is None:
                continue
            right = yield life-1, state[:k]+(b,)+state[k+1:]
            if right is None:
                continue
            x, y = left[0], right[0]
            guess = int(y > x)
            if child.chain:
                cost = max(0, x+4*guess-1, y+4*(1-guess)-1)
            else:
                cost = max(x, y)+child.fee
            if best is None or cost < best[0]:
                best = cost, ss.Action(key, guess, left[1], right[1])
        return best

    got, states = ss.solve((horizon, (0,)*len(parts)), play)
    stats['schedule_states'] += states
    if got is None:
        return None
    return ss.Plan(got[1], got[0])


def partition(blocks, root, certified, merge):
    """Coarsen all accepted siblings at a complete node, including weak unions."""
    parts = []
    todo = [root]
    while todo:
        area = todo.pop()
        if area in certified:
            parts.append(area)
            continue
        children, pure = blocks[area]
        demand(children, 'unrecognized literal')
        good = tuple(c for c in children if c in certified)
        if pure and good:
            parts.append(merge(good))
        else:
            parts.extend(good)
        todo.extend(c for c in children if c not in certified)
    demand(len(parts) >= 2 and sum(parts) == root, 'partition')
    return tuple(sorted(parts))


def plan(pair, active, cap, levels, bound, horizon, stats):
    blocks = sn.hierarchy(pair, active)

    @cache
    def raw(area):
        return sn.inside(pair, area)

    @cache
    def chain(area):
        return ss.as_chain(area, lambda x: int(any(p & x == p for p in raw(area)[1])))

    def combine(parts, store):
        # All parts are siblings of one complete block.
        queue = list(parts)
        while len(queue) > 1:
            new = []
            for j in range(1, len(queue), 2):
                left, right = queue[j-1:j+1]
                area = left | right
                if area not in store:
                    if chain(area):
                        prog = direct(chain(area))
                    else:
                        outer = sn.quotient(raw(area), (left, right))
                        prog = schedule(outer, (left, right), (store[left], store[right]),
                                        Masks(0, [area]), horizon, stats)
                    demand(prog is not None, 'binary failure')
                    store[area] = prog
                new.append(area)
            if len(queue) % 2:
                new.append(queue[-1])
            queue = new
        return queue[0]

    def attempt(area, parts, store, high, scale0, budget):
        outer = sn.quotient(raw(area), parts)
        got = select(outer, sn.union(outer[1]) ^ high, budget, cap, stats)
        if got is None:
            return None
        picked, cells = got
        data = {c & -c: store[c] for c in parts}
        demand(all(not data[i].chain for i in bits(high)), 'high chain')
        stats['high_plans' if high else 'low_plans'] += 1
        stats['whole_controls'] += sum(not data[i].chain for i in bits(picked))
        keep = histories(outer, picked, cells, high, data, cap, scale0, bound, stats)
        if keep is None:
            return None
        return schedule(outer, parts, tuple(store[c] for c in parts), keep, horizon, stats)

    base = {}
    for area, (parts, pure) in blocks.items():
        if chain(area):
            base[area] = direct(chain(area))
        elif pure and all(c in base for c in parts):
            combine(parts, base)
    for budget in range(active.bit_count()+1):
        prev, scale0 = base.copy(), 4
        stats['attempts'] += 1
        for level in range(1, levels+1):
            single = {}
            for area in blocks:
                if area in prev:
                    single[area] = prev[area]
                    continue
                parts = partition(blocks, area, prev, lambda cs: combine(cs, prev))
                stats['weak_blocks'] += sum(p not in blocks for p in parts)
                candidate = attempt(area, parts, prev, 0, scale0, budget)
                if candidate is not None:
                    single[area] = candidate
            scale0 = next_scale(scale0, cap)
            current = single.copy()
            for area, (parts, pure) in blocks.items():
                if area in current or not all(c in current for c in parts):
                    continue
                if pure:
                    combine(parts, current)
                else:
                    high = sum(c & -c for c in parts if c not in single)
                    candidate = attempt(area, parts, current, high, scale0, budget)
                    if candidate is not None:
                        current[area] = candidate
            prev, scale0 = current, next_scale(scale0, cap)
            if active in prev and prev[active].fee <= 9*scale0*bound:
                stats['compile_budget'] = budget
                stats['compile_level'] = level
                return prev[active]
    raise ValueError('no affordable plan')


def write(program, active, depth, stats):
    """Each execution path has its own stack of continuation frames."""
    def step(state):
        prog, stack, used, mistakes = state
        stats['max_mistakes'] = max(stats['max_mistakes'], mistakes)
        charge_so_far = 4*mistakes-used.bit_count()
        stats['max_charge'] = max(stats['max_charge'], charge_so_far)
        demand(charge_so_far <= program.fee, 'discounted prefix fee exceeded')
        while True:
            if isinstance(prog, int):
                if not stack:
                    return prog
                call, stack = stack
                prog = call.right if prog else call.left
            elif used.bit_count() == depth:
                stats['cutoffs'] += 1
                return 0
            elif prog is None:
                raise ValueError('premature cutoff')
            elif isinstance(prog.source, ss.Plan):
                stack = (prog, stack)
                prog = prog.source.root
            else:
                i = prog.source
                demand(active & i and not used & i, 'invalid or repeated probe')
                return (i, (prog.left, stack, used | i, mistakes+prog.guess),
                        (prog.right, stack, used | i, mistakes+1-prog.guess))

    tree = unfold((program.root, (), 0, 0), step)
    stats['leaves'], stats['depth'] = summary(tree)
    return tree


def compile_lists(pair, size, epsilon, stats=None, *, cap=3, levels=1):
    """Complete prime lists to an ordinary unshared tree."""
    demand(size >= 1 and 0 < epsilon < 1 and cap >= 2 and levels >= 1, 'parameters')
    active = sn.union(pair[1])
    if not active:
        if stats is not None:
            stats.update(leaves=1, depth=0, fee=0, cutoffs=0, cutoff=0, horizon=0)
        return int(bool(pair[1]))
    data = Counter()
    bound = ceil_log(size)
    margin = ceil_log(1/Fraction(epsilon))
    limit = 9*top_scale(levels, cap)*bound
    horizon = min(active.bit_count(), 8*(limit+margin))
    program = plan(pair, active, cap, levels, bound, horizon, data)
    demand(0 <= program.fee <= limit, 'root fee')
    depth = min(horizon, 8*(program.fee+margin))
    tree = write(program, active, depth, data)
    demand(Fraction(data['cutoffs'], 1 << depth) <= epsilon, 'unfinished mass')
    if stats is not None:
        stats.update(data)
        stats.update(horizon=horizon, cutoff=depth, cutoffs=data['cutoffs'], fee=program.fee)
    return tree


def learn(n, size, epsilon, ask, stats=None, *, cap=3, levels=1):
    """Bit zero is least significant. cap and levels fix the learner."""
    demand(0 < epsilon < 1 and levels >= 1, 'invalid parameters')
    first, second = {}, {}
    pair = recover(n, size, ask, first, cap=cap)
    tree = compile_lists(pair, size, epsilon, second, cap=cap, levels=levels)
    if stats is not None:
        stats.update(first)
        stats.update(second)
        stats['control_trials'] = first.get('control_trials', 0)+second.get('control_trials', 0)
    return tree
