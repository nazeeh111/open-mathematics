"""Exact learning of selectors with interchangeable controls.

Inputs are a dimension, a leaf bound, accuracy and a bit-mask oracle.
The widths, classes, modules and comparison prices are not supplied.
Logical names are the low bits of the child masks. Class costs measure
the number of states, not the number of leaves in the expanded tree.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product

import sandwich as sn
import slot_search as ss
from count_classes import Group, groups, swap
from trees import bits, demand, summary, unfold


@dataclass(eq=False, slots=True)
class Test:
    bit: int
    low: object
    high: object


def partition(pair):
    return groups(tuple(map(set, pair)))


def choose(rows, weights):
    """Minimum cost of a cover in whole units, including loops."""
    masks = tuple(weights)
    required = set()
    for row in rows[0]+rows[1]:
        met = []
        for g in masks:
            if g & row:
                met.append(g)
                if (g & row).bit_count() >= 2:
                    required.add((g,))
        for j, g in enumerate(met):
            required.update((g, h) for h in met[j+1:])
    edges = sorted(required, key=lambda e: (len(e), e))
    for budget in range(sum(weights.values())+1):
        todo = [(0, budget)]
        while todo:
            picked, left = todo.pop()
            for edge in edges:
                if not any(g & picked for g in edge):
                    todo.extend((picked | g, left-weights[g])
                                for g in reversed(edge) if weights[g] <= left)
                    break
            else:
                return picked, budget
    raise ValueError('no cover')


def representative(mask, count):
    return sum(i for j, i in enumerate(bits(mask)) if j < count)


def gap(rows, parts, picked, stats):
    """One word per category. Surviving rows elsewhere have size <=1."""
    choices = [[representative(g.mask, t) for t in (0, *g.levels)]
               for g in parts if g.mask & picked]
    for entry in product(*choices):
        x = sum(entry)
        stats['categories'] += 1
        # To avoid rows of sign b assign 1-b to their residual singletons.
        fixed = [0, 0]
        for b, side in enumerate(rows):
            adverse = x ^ (picked if b else 0)
            for row in side:
                if row & adverse:
                    continue
                u = row & ~picked
                if not u:
                    break
                demand(not u & (u-1), 'uncovered pair')
                fixed[1-b] |= u
            else:
                continue
            break
        else:
            if not fixed[0] & fixed[1]:
                return x | fixed[1]
    return None


def swaps(pair, n, query, size, checked, stats):
    """Saturate under single raw transpositions that give primes."""
    full = (1 << n)-1
    changed = False
    for b, side in enumerate(pair):
        todo = sorted(side - checked[b])
        while todo:
            p = todo.pop()
            checked[b].add(p)
            def forces(r):
                return query(r if b else full ^ r) == b
            for i in bits(p):
                for j in bits(full ^ p):
                    r = swap(p, i, j)
                    if r in side or not forces(r) or any(forces(r ^ k) for k in bits(r)):
                        continue
                    demand(sum(map(len, pair)) < size, 'transposition leaf promise')
                    side.add(r)
                    stats['new_swaps'] += 1
                    todo.append(r)
                    changed = True
    return changed


def collect(n, size, query, stats):
    full = (1 << n)-1
    if query(0) == query(full):
        return ((), (0,)) if query(0) else ((0,), ())
    known, checked = (set(), set()), (set(), set())
    sn.add(known, full, query, 1, full, size)
    while True:
        stats['passes'] += 1
        try:
            active = sn.close(known, full, query, size)
            if swaps(known, n, query, size, checked, stats):
                continue
            pair = sn.lists(known)
            sn.closures(pair, active, query)
            for area, (children, pure) in sn.hierarchy(pair, active).items():
                if not children or pure:
                    continue
                rows = sn.quotient(sn.inside(pair, area), children)
                classes = partition(rows)
                weights = {g.mask: len(g.levels).bit_length() for g in classes}
                picked, cost = choose(rows, weights)
                stats['discovery'] = max(stats['discovery'], cost)
                z = gap(rows, classes, picked, stats)
                if z is not None:
                    x = ss.expose(pair, area, children, z)
                    stats['gaps'] += 1
                    raise sn.Missing(query(x), x)
            return pair
        except sn.Missing as exc:
            sn.add(known, full, query, *exc.args, size)


def recover(n, size, ask, stats=None):
    demand(n >= 0 and size >= 1, 'parameters')
    query = cache(ask)
    info = Counter(discovery=0, new_swaps=0, categories=0, gaps=0, passes=0)
    pair = collect(n, size, query, info)
    demand(sum(map(len, pair)) <= size, 'invalid leaf promise')
    if stats is not None:
        stats.update(info)
        stats.update(queries=query.cache_info().misses, positives=len(pair[1]),
                     negatives=len(pair[0]))
    return pair


def short(g):
    return all(t == 1 or t == g.mask.bit_count() for t in g.levels)


def controls(pair, children):
    """Full lists. Keep nontrivial children separate even when gates are symmetric."""
    rows = sn.quotient(pair, children)
    units = {}
    singles = 0
    for child in children:
        if child & (child-1):
            units[child & -child] = partition(sn.inside(pair, child))
        else:
            singles |= child
    for g in partition(rows):
        group = g.mask & singles
        if group:
            levels = tuple(sorted({(row & group).bit_count() for row in rows[1]
                                   if row & group}))
            units[group] = (Group(group, levels),)
    weights = {u: sum(1 if short(g) else g.mask.bit_count().bit_length() for g in parts)
               for u, parts in units.items()}
    picked, width = choose(rows, weights)
    return tuple(g for u, parts in units.items() if picked & u for g in parts), width


def label(pair, remaining, data, x):
    """0 or 1 for a constant. The name h+1 codes the child on raw mask h."""
    if any(not p & ~x for p in pair[1]):
        return 1
    if any(not p & (x | remaining) for p in pair[0]):
        return 0
    return next(c+1 for c in data if any(not p & ~(x | c) for p in pair[1]))


def chain(group, stop, done, other):
    for i in reversed(group):
        other = Test(i, other, done) if stop else Test(i, done, other)
    return other


def optimize(pair, children, blocks, done, stats):
    """State per class is (number tested, number of ones). Always charge copies."""
    active = sn.union(g.mask for g in blocks)
    data = [c for c in children if not c & active]
    rest = sum(data)
    order = tuple(tuple(bits(g.mask)) for g in blocks)
    sizes = tuple(map(len, order))
    compact = tuple(short(g) for g in blocks)
    names = set()

    @cache
    def lookup(x):
        value = label(pair, rest, data, x)
        if value > 1:
            names.add(value)
        return value

    def search(*state):
        lo = sum(sum(group[:a]) for group, (_, a) in zip(order, state))
        hi = sum(sum(group[:a+len(group)-j]) for group, (j, a) in zip(order, state))
        z = lookup(lo)
        if z == lookup(hi):
            return (1, z) if z <= 1 else done[z-1]
        best = None
        for p, (j, a) in enumerate(state):
            m = sizes[p]
            if j == m:
                continue

            def at(t, ones):
                return state[:p]+((t, ones),)+state[p+1:]

            if compact[p] and j:
                demand(j == 1 and a <= 1, 'endpoint state')
                # The first reply was zero for a residual OR, one for AND.
                stop = 1-a
                cost, exit_to = yield at(m, a+stop)
                tail, keep = yield at(m, a+(m-j)*a)
                total = (m-j)*cost+tail
                stats['chain_tests'] += 1
                if best is None or total < best[0]:
                    best = total, chain(order[p][j:], stop, exit_to, keep)
            else:
                v, low = yield at(j+1, a)
                w, high = yield at(j+1, a+1)
                if best is None or v+w < best[0]:
                    best = v+w, Test(order[p][j], low, high)
        demand(best is not None, 'missing test')
        return best

    result, states = ss.solve(((0, 0),)*len(order), search)
    stats['states'] += states
    stats['max_names'] = max(stats['max_names'], len(names))
    return result


def plans(pair, stats):
    active = sn.union(pair[1])
    if not active:
        return 1, int(bool(pair[1]))
    done = {}
    for area, (children, _) in sn.hierarchy(pair, active).items():
        if not children:
            done[area] = 2, Test(area, 0, 1)
            continue
        rows = sn.inside(pair, area)
        blocks, cost = controls(rows, children)
        stats['gates'] += 1
        stats['width'] = max(stats['width'], cost)
        stats['raw'] = max(stats['raw'], sum(g.mask.bit_count() for g in blocks))
        done[area] = optimize(rows, children, blocks, done, stats)
    return done[active]


def compile_lists(pair, size, stats=None):
    info = Counter(width=0, raw=0, gates=0, states=0, max_names=0, chain_tests=0)
    billed, program = plans(pair, info)
    n = sn.union(pair[1]).bit_count()
    demand(billed == 1 or 2*billed <= n*size**2, 'leaf inequality')

    def step(t):
        if isinstance(t, Test):
            return t.bit, t.low, t.high
        return t

    tree = unfold(program, step)
    actual, depth = summary(tree)
    demand(actual == billed, 'incorrect expansion')
    if stats is not None:
        stats.update(info)
        stats.update(leaves=actual, depth=depth)
    return tree


def learn(n, size, epsilon, ask, stats=None):
    """The oracle receives an integer input. Uses no error allowance."""
    demand(0 < Fraction(epsilon) < 1, 'accuracy')
    pair = recover(n, size, ask, stats)
    return compile_lists(pair, size, stats)
