"""Combine hidden gate discovery with four-bit obstruction search.

The last gate can have many classes. Its exact tree is verified through
the full composition before being used to direct the raw evaluations.
"""
from fractions import Fraction
from functools import cache

import local
from learner import ClassPlan
from modules import Op, disagreement, extremize, pack, propose
from orbits import OrbitGate
from trees import Node, bits, ceil_log, demand, leaves, unfold


def identify(n, size, ask, h, stats=None):
    """Return (formula, optional terminal tree, optional obstruction)."""
    examples = []
    while True:
        result = []

        def finish(live, fixed, names):
            t = local.attempt(live, fixed, ask)
            result.append((live, fixed, t))
            if isinstance(t, local.Obstruction):
                return None
            # Each live coordinate is essential. The logical tree is
            # indexed by the surviving raw names. Its gate uses compact
            # slot numbers, with one explicit list for each polarity.
            slots = tuple(bits(live))
            fam = [[], []]
            for mask, ones, b in leaves(t):
                fam[b].append(pack(ones if b else mask ^ ones, slots))
            table = OrbitGate(tuple(fam[1]), tuple(fam[0]), tuple(bits((1 << len(slots))-1)))
            return Op(tuple(names[i] for i in slots), table)

        candidate = propose(n, n, examples, ask, None, classes=(h, size), finish=finish)
        if candidate is None:
            return None, None, result[0]
        x = disagreement(candidate, n, size, ask)
        if x is None:
            return candidate, (result[0] if result else None), None
        pair = extremize(x, n, ask)
        demand(pair not in examples and len(examples) < size, 'nonprogressing solution')
        examples.append(pair)
        if stats is not None:
            stats['lessons'] = stats.get('lessons', 0) + 1
            if result:
                stats['failed_outer'] = stats.get('failed_outer', 0) + 1


def substitute(root, terminal, n, depth, stats=None):
    """Substitute standalone plans and unroll every occurrence to the raw cap."""
    def write(u):
        plan = ClassPlan(u, n, depth)
        if stats is not None:
            stats['states'] = stats.get('states', 0) + len(plan.cache)
        return plan.write()
    if terminal is None:
        return write(root)
    if depth == 0:
        return 0
    live, _, t = terminal
    demand(isinstance(root, Op) and len(root.children) == live.bit_count(), 'logical slots')
    programs = {i: write(child) for i, child in zip(bits(live), root.children)}
    if stats is not None:
        stats['outer'] = stats.get('outer', 0) + 1
        stats['substitutions'] = stats.get('substitutions', 0) + sum(
            isinstance(h, Op) for h in root.children)
    # At depths < depth every requested child returning a bit is exact.
    # On reaching the raw cap, a child's local abort is possible only if
    # it began at depth zero. That path is in the cutoff event.
    def step(state):
        outer, part, fuel = state
        if part is None:
            if not isinstance(outer, Node):
                return outer
            part = programs[outer.bit]
        elif not isinstance(part, Node):
            outer = outer.high if part else outer.low
            if not isinstance(outer, Node):
                return outer
            part = programs[outer.bit]
        demand(isinstance(part, Node), 'constant logical input')
        if not fuel:
            return 0
        return part.bit, (outer, part.low, fuel-1), (outer, part.high, fuel-1)
    return unfold((t, None, depth), step)


def trial(n, size, epsilon, ask, h, budget=None, *, trace=None, stats=None):
    """After a separated obstruction, restart in every genuine subcube."""
    demand(n >= 0 and size >= 1 and 0 < epsilon < 1, 'invalid parameters')
    demand(h >= 1, 'invalid class budget')
    h = min(h, max(1, n))
    cap = 3*(17*ceil_log(size) + ceil_log(1/Fraction(epsilon)))
    def step(state):
        free, ones, paid, tests = state
        if tests:
            i = tests & -tests
            child = tests ^ i
            return i, (free ^ i, ones, paid, child), (free ^ i, ones | i, paid, child)
        if stats is not None:
            stats['calls'] = stats.get('calls', 0) + 1
            stats['max_blocks'] = max(stats.get('max_blocks', 0), paid)

        def current(x):
            return ask(ones | (x & free))

        root, terminal, failure = identify(n, size, current, h, stats)
        if failure is None:
            if stats is not None:
                stats['regions'] = stats.get('regions', 0) + 1
            return substitute(root, terminal, n, min(free.bit_count(), cap), stats)
        if budget is not None and paid == budget:
            return None
        live, fixed, bad = failure
        demand(not live & ~free and not bad.free & ~live and 3 <= bad.free.bit_count() <= 4,
               'bad witness support')
        if trace is not None:
            trace(free, ones, live, fixed, bad)
        return step((free, ones, paid+1, bad.free))

    # step can install an already expanded tree or terminate a failed trial.
    pending = [((1 << n)-1, 0, 0, 0)]
    done = []
    while pending:
        item = pending.pop()
        if isinstance(item, Node):
            item.high = done.pop()
            item.low = done.pop()
            done.append(item)
            continue
        move = step(item)
        if move is None:
            return None
        if isinstance(move, tuple):
            i, low, high = move
            pending.extend((Node(i, None, None), high, low))
        else:
            done.append(move)
    demand(len(done) == 1, 'incomplete construction')
    return done[0]


def learn(n, size, epsilon, ask, *, stats=None):
    """Automatically budget both the number of classes and obstruction packing."""
    oracle = cache(ask)
    attempts = 0
    for total in range(max(1, n)):
        for h in range(1, total+2):
            budget = total+1-h
            record = {} if stats is not None else None
            attempts += 1
            t = trial(n, size, epsilon, oracle, h, budget, stats=record)
            if t is not None:
                if stats is not None:
                    stats.update(record, h=h, budget=budget, trials=attempts,
                                 queries=oracle.cache_info().misses)
                return t
    raise ValueError('no successful trial under the target promise')
