"""Exact learning from one of two hidden prime graphs.

For a chosen orientation the lower function is an OR of the currently
known positive primes. An admissible cut is tested on every assignment.
A missing global row aborts the pass. A returned plan has separate
ordinary leaf occurrences even at paths of tiny probability.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product

import integrity as vi
from incidence import minimal, shrink
from sections import subsets
from slot_search import solve as optimize
from trees import bits, demand, summary, unfold


def prime_graph(n, rows):
    """The union of the cliques on the given masks, including isolates."""
    a = [0]*n
    for p in rows:
        for i in bits(p):
            a[i.bit_length()-1] |= p ^ i
    return tuple(a)


def factors(rows, cut, x, pieces):
    """None means constant one. An empty tuple means constant zero."""
    terms = minimal(row & ~cut for row in rows if not row & (cut ^ x))
    if 0 in terms:
        return None
    grouped = []
    used = 0
    for m in pieces:
        here = tuple(p for p in terms if p & m)
        if here:
            demand(all(not p & ~m for p in here), 'term crosses components')
            grouped.append((m, here))
            used += len(here)
    demand(used == len(terms), 'term missing from decomposition')
    return tuple(grouped)


def holds(terms, x):
    return any(not p & ~x for p in terms)


def maxima(mask, terms):
    for x in subsets(mask):
        if not holds(terms, x) and all(holds(terms, x | i) for i in bits(mask ^ x)):
            yield x


def gap(full, cut, pieces, rows, negative, info):
    """A gap escapes both lists. Count even the last, uncovered tuple."""
    for x in subsets(cut):
        info['cells_checked'] += 1
        groups = factors(rows, cut, x, pieces)
        if groups is None:
            continue
        ceiling = sum(m for m, _ in groups)
        fixed = x | (full ^ (cut | ceiling))
        lists = [tuple(maxima(m, h)) for m, h in groups]
        count = 0
        for entries in product(*lists):
            y = fixed | sum(entries)
            count += 1
            info['tuples'] += 1
            info['largest_cell'] = max(info['largest_cell'], count)
            if not any(not p & y for p in negative):
                return y
    return None


def local(mask, terms, suffix, info):
    """Optimize zeros first, then ones. Plug the same suffix at each zero."""
    def search(free, x):
        if holds(terms, x):
            return 0, 1, 1
        if not holds(terms, x | free):
            return 1, 0, suffix
        best = None
        for i in bits(free):
            a, b, low = yield free ^ i, x
            c, d, high = yield free ^ i, x | i
            cost = a+c, b+d
            if best is None or cost < best[:2]:
                best = a+c, b+d, (i, low, high)
        return best
    result, states = optimize((mask, 0), search)
    info['states'] += states
    return result


def compile_cells(n, size, rows, cut, pieces, dual, info):
    plans = {}
    total = 0
    for x in subsets(cut):
        groups = factors(rows, cut, x, pieces)
        if groups is None:
            plans[x] = 1
            total += 1
            continue
        child = 0
        zeros, cost = 1, 1
        for m, terms in reversed(groups):
            a, b, child = local(m, terms, child, info)
            demand(1 <= a and b <= m.bit_count()*a, 'exit charge')
            zeros *= a
            cost = a*cost+b
        demand(zeros <= size and cost <= (n+1)*zeros, 'cell budget')
        info['zero_product'] = max(info['zero_product'], zeros)
        total += cost
        plans[x] = child
    # Build a decision over the controls in increasing mask order.
    for i in reversed(tuple(bits(cut))):
        plans = {x: (i, plans[x], plans[x | i]) for x in plans if not x & i}

    def step(t):
        if not dual:
            return t
        if isinstance(t, int):
            return 1-t
        i, lo, hi = t
        return i, hi, lo

    tree = unfold(plans[0], step)
    count, depth = summary(tree)
    demand(count == total and count <= (1 << cut.bit_count())*(n+1)*size,
           'expanded leaves')
    info['leaves'], info['depth'] = count, depth
    return tree


def learn(n, size, epsilon, ask, *, cap=None, stats=None, signs=(1, 0)):
    """An exact tree, or None on exhaustion of a supplied parameter cap.

    size bounds the leaves of an unknown exact tree. Use a positive
    integer size and rational accuracy. No graph or witness lists are
    input. The sign order may be restricted in tests of one graph.
    """
    demand(n >= 0 and size >= 1 and 0 < Fraction(epsilon) < 1, 'parameters')
    if cap is None:
        cap = n
    demand(isinstance(cap, int) and 0 <= cap and signs and all(z in (0, 1) for z in signs), 'search bounds')
    cap = min(cap, n)
    full = (1 << n)-1
    known = set(), set()
    query = cache(ask)
    info = Counter()

    def finish(tree):
        records = dict(info)
        records.update(queries=query.cache_info().misses, positive=len(known[1]),
                       negative=len(known[0]), solved=tree is not None)
        demand(records['queries'] <= (n+1)*sum(map(len, known)), 'query count')
        if stats is not None:
            stats.update(records)
        return tree

    for level in range(cap+1):
        for k in range(level+1):
            order = level-k
            for b in signs:
                while True:
                    info['attempts'] += 1
                    rows, negative = known[b], known[1-b]
                    graph = prime_graph(n, rows)
                    cut = vi.solve(graph, k, order, 1, stats=info)
                    if cut is None:
                        break
                    pieces = tuple(vi.parts(graph, full ^ cut))
                    z = gap(full, cut, pieces, rows, negative, info)
                    if z is None:
                        info['level'], info['orientation'] = level, b
                        info['controls'], info['order'] = cut.bit_count(), order
                        info['largest_component'] = max((m.bit_count() for m in pieces), default=0)
                        tree = compile_cells(n, size, rows, cut, pieces, b == 0, info)
                        return finish(tree)
                    x = z if b else full ^ z
                    label = int(query(x))
                    demand(label in (0, 1), 'oracle value')
                    row = shrink(x, query) if label else shrink(full ^ x, lambda y: 1-query(full ^ y))
                    demand(row not in known[label] and sum(map(len, known)) < size,
                           'prime or size promise')
                    known[label].add(row)
                    info['discoveries'] += 1
    demand(cap < n, 'full enumeration must succeed')
    return finish(None)
