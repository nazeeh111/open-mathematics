"""Learning from hidden matroid dependence tests and their Boolean duals.

A word is a bit mask, with the first position in bit 0. Each returned
tree is ordinary, even when the plan used to build it reuses work.
"""
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from functools import cache
from math import comb

import sandwich as sn
import slot_search as ss
from sections import Gap, covered, subsets
from trees import bits, ceil_log, demand, summary, unfold


def pivot(ask, low, high):
    """Find a relevant coordinate by walking between disagreeing corners."""
    for i in bits(low ^ high):
        low |= i
        if ask(low):
            return i
    raise ValueError('ordered endpoints needed')


def basis_exchange(bases):
    """The empty list is reserved for constant dependence."""
    if len({x.bit_count() for x in bases}) > 1:
        return False
    pool = set(bases)
    # Uniform on the union, with loops elsewhere. Equal size and the
    # count certify that every subset of the required size is present.
    if not pool or len(pool) == comb(sn.union(pool).bit_count(), next(iter(pool)).bit_count()):
        return True
    return all(any((x ^ i | j) in pool for j in bits(y & ~x))
               for x in bases for y in bases for i in bits(x & ~y))


def recognize(ask, fixed, free, dual, size):
    """Return the support, or None on failure. Propagate any missing label.

    The argument 'fixed' contains just the pinned ones. Normalize the sign
    so that we want the zero words to be the independent sets.
    """
    def label(x):
        return 1-ask(fixed | (free ^ x)) if dual else ask(fixed | x)

    pending = [(0, free)]
    bases = []
    while pending:
        low, high = pending.pop()
        lower, upper = label(low), label(high)
        if lower:
            continue
        if not upper:
            # A zero leaf must end at a maximal original zero.
            if any(not label(high | i) for i in bits(free ^ high)):
                return None
            bases.append(high)
            demand(len(bases) <= size, 'more maximal points than leaves')
        else:
            i = pivot(label, low, high)
            pending.extend(((low | i, high), (low, high ^ i)))
    if not basis_exchange(bases):
        return None
    return sn.union(free ^ x for x in bases)


def witness(ask, fixed, free, dual, size):
    """Shrink a failing section to the three positions of Kaiser's minor."""
    for i in bits(free):
        if free.bit_count() == 3:
            break
        if recognize(ask, fixed, free ^ i, dual, size) is None:
            free ^= i
        elif recognize(ask, fixed | i, free ^ i, dual, size) is None:
            fixed |= i
            free ^= i
    demand(free.bit_count() == 3, 'unexpected obstruction size')
    return fixed, free


@dataclass(frozen=True, slots=True)
class Choice:
    cost: int
    controls: int
    dual: int


def search(ask, size, cost, child, limit, stats):
    """Find one feasible choice. Search both orientations, one per gate.

    cost[i] pays for testing i as a control, child[i] for retaining it
    as data. Extra controls cannot improve an already valid choice.
    """
    full = sum(cost)
    table = cache(ask)
    for dual in (0, 1):
        pending = [(0, 0)]
        seen = set()
        while pending:
            chosen, spent = pending.pop()
            if chosen in seen:
                continue
            seen.add(chosen)
            stats['trials'] += 1
            free = full ^ chosen
            worst = 0
            for x in subsets(chosen):
                stats['cells'] += 1
                live = recognize(table, x, free, dual, size)
                if live is None:
                    _, triple = witness(table, x, free, dual, size)
                    stats['triples'] += 1
                    for i in reversed(tuple(bits(triple))):
                        if spent+cost[i] <= limit:
                            pending.append((chosen | i, spent+cost[i]))
                    break
                worst = max(worst, sum(child[i] for i in bits(live)))
            else:
                if spent+worst <= limit:
                    return Choice(spent+worst, chosen, dual)
    return None


def minimum(ask, size, cost, child, stats):
    for limit in range(sum(cost.values())+1):
        choice = search(ask, size, cost, child, limit, stats)
        if choice is not None:
            demand(choice.cost == limit, 'budget search skipped an optimum')
            return choice
    raise ValueError('all slots may be used as controls')


def learn_flat(n, size, ask, stats=None):
    """Exact tree with at most (n+1) times size times 2^k leaves.

    Here k is a minimum number of raw controls with one common orientation.
    """
    demand(n >= 0 and size >= 1, 'bad parameters')
    full = (1 << n)-1
    data = Counter()
    query = cache(ask)
    unit = {i: 1 for i in bits(full)}
    choice = minimum(query, size, unit, dict.fromkeys(unit, 0), data)

    def step(state):
        low, high = state
        remaining = (high ^ low) & choice.controls
        if remaining:
            i = remaining & -remaining
        else:
            if query(low) == query(high):
                return query(low)
            i = pivot(query, low, high)
        return i, (low, high ^ i), (low | i, high)

    tree = unfold((0, full), step)
    count, depth = summary(tree)
    demand(count <= (n+1)*size << choice.cost, 'flat leaf bound')
    if stats is not None:
        stats.update(data)
        stats.update(k=choice.cost, controls=choice.controls, dual=choice.dual,
                     queries=query.cache_info().misses, leaves=count, depth=depth)
    return tree


def first_pass(full, query, size, data):
    """Try one exact greedy tree, with a hard limit on its leaf count.

    Each terminal supplies a certificate. Removing supersets recovers
    every prime if the tree finishes. Otherwise discard this trial.
    """
    rows = [], []
    cap = (full.bit_count()+1)*size
    pending = [(0, full)]
    while pending:
        low, high = pending.pop()
        b = query(low)
        if b != query(high):
            i = pivot(query, low, high)
            pending.extend(((low | i, high), (low, high ^ i)))
            continue
        data['preliminary_leaves'] += 1
        if data['preliminary_leaves'] > cap:
            return None
        rows[b].append(low if b else full ^ high)
    data['preliminary_success'] = 1
    minimal = [], []
    for b in (0, 1):
        for p in sorted(set(rows[b]), key=int.bit_count):
            if not any(p & q == q for q in minimal[b]):
                minimal[b].append(p)
    return sn.lists(minimal)


def recover(n, size, ask, stats=None, *, shortcut=True, locate=search):
    """Discover both sets of minimal certificates. Only gaps use the oracle
    during provisional quotient tests. Each gap restarts the decomposition.
    """
    demand(n >= 0 and size >= 1, 'bad parameters')
    full = (1 << n)-1
    query = cache(ask)
    data = Counter()
    limit = 0
    if query(0) == query(full):
        pair = ((), (0,)) if query(0) else ((0,), ())
    elif chain := ss.as_chain(full, query):
        pair = ss.chain_rows(chain)
    elif shortcut and (complete := first_pass(full, query, size, data)) is not None:
        pair = complete
    else:
        known = set(), set()
        sn.add(known, full, query, 1, full, size)
        while True:
            data['passes'] += 1
            try:
                active = sn.close(known, full, query, size)
                pair = sn.lists(known)
                sn.closures(pair, active, query)
                for area, (parts, pure) in sn.hierarchy(pair, active).items():
                    if not parts or pure:
                        continue
                    outer = sn.quotient(sn.inside(pair, area), parts)
                    unit = {p & -p: 1 for p in parts}
                    try:
                        while locate(lambda x: covered(outer, x), size, unit,
                                     dict.fromkeys(unit, 0), limit, data) is None:
                            limit += 1
                            demand(limit <= n, 'discovery exceeded the dimension')
                    except Gap as gap:
                        z = ss.expose(pair, area, parts, gap.args[0])
                        data['gaps'] += 1
                        raise sn.Missing(query(z), z) from None
                break
            except sn.Missing as gap:
                sn.add(known, full, query, *gap.args, size)
    demand(sum(map(len, pair)) <= size, 'invalid leaf promise')
    if stats is not None:
        # Do not overwrite search counters when compilation adds its own.
        for name in ('trials', 'cells', 'triples'):
            data['discovery_'+name] = data.pop(name, 0)
        for name in ('small_minors', 'middle_minors', 'center_minors',
                     'max_minor', 'whole_tables'):
            if name in data:
                data['discovery_'+name] = data.pop(name)
        stats.update(data)
        stats.update(queries=query.cache_info().misses, positives=len(pair[1]),
                     negatives=len(pair[0]), discovery_budget=limit)
    return pair


def setup(pair, size, stats, *, choose=minimum):
    """Choose controls bottom up. The default minimizes the common-sign budget."""
    active = sn.union(pair[1])
    blocks = sn.hierarchy(pair, active)
    pieces = ss.chain_partition(pair, blocks)
    choices = {}
    for area, (parts, pure) in blocks.items():
        if not parts:
            choice = Choice(0, 0, 0)
        else:
            inner = sn.inside(pair, area)
            outer = sn.quotient(inner, parts)
            if pure:
                choice = Choice(sum(choices[c].cost for c in parts), 0, 0)
            else:
                cost = {p & -p: len(pieces[p]) for p in parts}
                child = {p & -p: choices[p].cost for p in parts}
                choice = choose(lambda x: covered(outer, x), size, cost, child, stats)
                stats['prime_gates'] += 1
                stats['dual_gates'] += int(choice.dual == 1)
                if choice.dual == 2:
                    stats['switching_gates'] += 1
            demand(all(choices[c].cost <= choice.cost for c in parts),
                   'decreasing control budget')
        demand(choice.cost <= len(pieces[area]), 'chain partition bound')
        choices[area] = choice
    return blocks, pieces, choices


def residual(pair, ones, free):
    """Minimal rows after pinning the complement of free at ones."""
    sides = []
    for b in (0, 1):
        adverse = ~(ones | free) if b else ones
        rows = {p & free for p in pair[b] if not p & adverse}
        sides.append(tuple(sorted(p for p in rows
                                  if not any(q != p and p & q == q for q in rows))))
    return tuple(sides)


def priority(pair, raw, parts, programs, stats):
    """When exactly one child is not a chain, is it enabled on a subcube?

    Every compatible pair of opposite rows through i gives a subcube
    where i is pivotal. Take their hull, then check the two worst corners.
    """
    live = sn.union(pair[1])
    heavy = [i for i in bits(live) if not programs[parts[i]].chain]
    if len(heavy) != 1:
        return 0
    i, = heavy
    required = pins(pair, raw, parts, i)
    if required is None:
        return 0
    mask = required[0] | required[1]
    stats['pin_plans'] += 1
    stats['max_pins'] = max(stats['max_pins'], mask.bit_count())
    return mask


def pins(pair, raw, parts, i):
    """Return slots required low and high to enable i, or None."""
    live = sn.union(pair[1])
    hi = lo = live ^ i
    for a in pair[1]:
        if not a & i:
            continue
        for b in pair[0]:
            if a & b == i:
                hi &= a
                lo &= b
    demand(not hi & lo, 'no pivotal witness')
    if covered(pair, live ^ lo ^ i) or not covered(pair, hi | i):
        return None
    for j in bits(hi | lo):
        if len(sn.inside(raw, parts[j])[int(bool(j & hi))]) != 1:
            return None
    return lo, hi


def attach(program, low, high):
    """Inline a chain, choosing the cheaper prediction at each raw test.
    A nonchain request pays its full fee on both logical answers.
    """
    if not program.chain:
        return (program.fee+max(low[0], high[0]),
                ss.Action(program, 0, low[1], high[1]))
    tail = None
    for i, stop in reversed(program.chain):
        left = tail if stop == 1 else low
        right = tail if stop == 0 else high
        guess = int(right[0] > left[0])
        tail = (max(left[0]+guess, right[0]+1-guess),
                ss.Action(i, guess, left[1], right[1]))
    return tail


def section(pair, raw, parts, programs, stats):
    """At each step choose a currently relevant slot. Respect priority pins."""
    first = priority(pair, raw, parts, programs, stats)
    live = sn.union(pair[1])

    def task(ones, free):
        allowed = first & free
        if allowed:
            eligible = allowed & sn.union(residual(pair, ones, free)[1])
        else:
            eligible = 0
        high = ones | free
        if any(p & ones == p for p in pair[1]):
            return 0, 1
        if not any(p & high == p for p in pair[1]):
            return 0, 0
        if eligible:
            i = eligible & -eligible
        else:
            i = pivot(lambda x: covered(pair, x), ones, high)
        left = yield ones, free ^ i
        right = yield ones | i, free ^ i
        return attach(programs[parts[i]], left, right)

    plan, states = ss.solve((0, live), task)
    stats['logical_nodes'] += states
    return plan


def build(pair, active, size, stats, *, choose=minimum):
    blocks, pieces, choices = setup(pair, size, stats, choose=choose)
    programs = {}
    for area, (children, _) in blocks.items():
        raw = sn.inside(pair, area)
        chain = ss.as_chain(area, lambda z: covered(raw, z))
        if chain:
            programs[area] = ss.direct(chain)
            continue
        parts = {c & -c: c for c in children}
        gate = sn.quotient(raw, children)
        controls = choices[area].controls
        free = sum(parts) ^ controls
        groups = tuple(p for i in bits(controls) for p in pieces[parts[i]])
        scans = []
        for p in groups:
            local = sn.inside(pair, p)
            scan = ss.as_chain(p, lambda z: covered(local, z))
            demand(scan and sum(i for i, _ in scan) == p, 'missing chain piece')
            scans.append(ss.direct(scan))
        stats['control_pieces'] += len(groups)
        stats['control_slots'] += controls.bit_count()

        def stage(index, word):
            if index == len(groups):
                # A constant word on a piece realizes its answer. All pieces
                # are modules, so this also gives each control its true value.
                x = sum(i for i in bits(controls)
                        if covered(sn.inside(pair, parts[i]), word))
                return section(residual(gate, x, free), raw, parts, programs, stats)
            low = yield index+1, word
            high = yield index+1, word | groups[index]
            return attach(scans[index], low, high)

        (fee, root), _ = ss.solve((0, 0), stage)
        programs[area] = ss.Plan(root, fee)
    return programs[active], choices[active].cost


def profile(program):
    """Number of exact leaves of each sign at each depth, before expansion.

    Count every copy by multiplication. States belong to the acyclic
    program, while the numbers count occurrences in its ordinary tree.
    """
    if program.chain:
        # A direct list exits once at each proper prefix. Its last
        # literal contributes two leaves. Avoid retaining every suffix.
        n = len(program.chain)
        counts = {(stop, j): 1 for j, (_, stop) in enumerate(program.chain[:-1], 1)}
        counts[(0, n)] = counts[(1, n)] = 1
        return counts

    def visit(action):
        if isinstance(action, int):
            return {(action, 0): 1}
        left = yield action.left,
        right = yield action.right,
        if isinstance(action.source, ss.Plan):
            source = yield action.source.root,
        else:
            source = {(0, 1): 1, (1, 1): 1}
        out = Counter()
        for (b, d), a in source.items():
            continuation = right if b else left
            for (c, j), count in continuation.items():
                out[c, d+j] += a*count
        return out

    return ss.solve((program.root,), visit)[0]


def pure_list(pair, active):
    """An OR or AND on all active variables needs no module search."""
    for stop in (0, 1):
        if pair[1-stop] == (active,):
            chain = [(i, stop) for i in bits(active)]
            chain[-1] = (chain[-1][0], None)
            return ss.direct(tuple(chain))
    return None


def error_text(value):
    """Render arbitrarily small dyadic errors without changing interpreter limits."""
    def decimal(n):
        return format(Decimal(n), 'f')
    if value.denominator == 1:
        return decimal(value.numerator)
    return decimal(value.numerator)+'/'+decimal(value.denominator)


def compile_lists(pair, size, epsilon, stats=None, *, choose=minimum):
    """Write each occurrence separately, with zero on interrupted paths."""
    demand(size >= 1 and 0 < epsilon < 1, 'bad parameters')
    active = sn.union(pair[1])
    if not active:
        if stats is not None:
            stats.update(leaves=1, depth=0, fee=0, budget=0, cutoff=0, cutoffs=0,
                         exact_leaves=1, error='0')
        return int(bool(pair[1]))
    data = Counter()
    program = pure_list(pair, active)
    budget = 0
    if program is None:
        program, budget = build(pair, active, size, data, choose=choose)
    bound = 288*ceil_log(size)+budget
    return materialize(program, active, epsilon, bound, data, stats, budget)


def materialize(program, active, epsilon, bound, data, stats, budget=None):
    """Charge every copy, including continuations after child calls."""
    demand(1 <= program.fee <= bound, 'root fee')
    counts = profile(program)
    n = active.bit_count()
    demand(all(0 <= d <= n for _, d in counts), 'invalid depth profile')
    demand(sum(c << (n-d) for (_, d), c in counts.items()) == 1 << n, 'invalid volume')
    missed = 0
    cutoff = n
    eps = Fraction(epsilon)
    for d in range(n, 0, -1):
        more = missed + (counts.get((1, d), 0) << (n-d))
        if more*eps.denominator > eps.numerator << n:
            break
        missed, cutoff = more, d-1
    demand(cutoff <= 3*(program.fee+ceil_log(1/eps)), 'tail estimate')
    tree = ss.write(program, active, cutoff, data)
    resolved = sum(v for (_, d), v in counts.items() if d <= cutoff)
    demand(data['leaves'] == resolved+data['cutoffs'], 'lost a leaf occurrence')
    if stats is not None:
        stats.update(data)
        if budget is not None:
            stats.update(budget=budget)
        stats.update(fee=program.fee, cutoff=cutoff, cutoffs=data['cutoffs'],
                     exact_leaves=sum(counts.values()), error=error_text(Fraction(missed, 1 << n)))
    return tree


def learn(n, size, epsilon, ask, stats=None):
    """Return an ordinary tree with uniform error at most epsilon."""
    demand(0 < epsilon < 1, 'bad tolerance')
    pair = recover(n, size, ask, stats)
    return compile_lists(pair, size, epsilon, stats)
