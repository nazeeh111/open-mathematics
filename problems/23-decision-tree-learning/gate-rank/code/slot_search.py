"""Membership learning by searching subsets of inputs to hidden monotone gates.

Bit positions are singleton masks. The caller supplies no decomposition,
prime lists, cherry counts or upper bound on the subset search. Only the
running time depends on the structural parameter of the paper.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from math import ceil

from sandwich import Missing, add, close, closures, hierarchy, inside, lists, quotient, union
from trees import bits, ceil_log, demand, summary, unfold


def price(pair):
    """A lower bound on exact cherries from equal-size prime rows."""
    best = 1
    for side in pair:
        degree = Counter(p ^ i for p in side for i in bits(p))
        classes = defaultdict(Fraction)
        for p in side:
            d = max(degree[p ^ i] for i in bits(p))
            classes[p.bit_count()] += Fraction(1, d)
        best = max(best, *(ceil(a) for a in classes.values()))
    return best


def supports(prices, width):
    """Keep the first width subsets at each size and insist on all subsets."""
    demand(width > 0, 'empty trial')
    # A surviving j-set needs 2^j distinct retained sets.
    top = min(len(prices), ((len(prices)+1)*width).bit_length()-1)
    layer = [[(1, 0)]] + [[] for _ in range(top)]
    for j, (i, w) in enumerate(prices.items(), 1):
        for k in range(min(top, j), 0, -1):
            extra = [(a*w, q | i) for a, q in layer[k-1]]
            layer[k] = sorted(layer[k]+extra)[:width]
    good = set()
    for level in layer:
        for _, q in level:
            if all(q ^ i in good for i in bits(q)):
                good.add(q)
    return good


def family(parts, prices, width, stats):
    labels = {p & -p: prices[p] for p in parts}
    if len(parts) == 2:
        return {0, sum(labels), *labels}
    keep = supports(labels, width)
    stats['largest_family'] = max(stats['largest_family'], len(keep))
    stats['largest_arity'] = max(stats['largest_arity'], len(parts))
    return keep


def control_set(pair, costs, limit):
    """Find one vertex cover of the known row graph within a weight limit.

    A row with two uncovered positions provides the next branching edge.
    Positive integer prices bound the search by a binary tree of depth limit.
    """
    todo = [(0, limit)]
    rows = pair[0]+pair[1]
    while todo:
        used, left = todo.pop()
        for row in rows:
            pending = row & ~used
            if pending & (pending-1):
                a = pending & -pending
                other = pending ^ a
                b = other & -other
                for bit in (b, a):
                    if costs[bit] <= left:
                        todo.append((used | bit, left-costs[bit]))
                break
        else:
            return used
    return None


def covered_sets(all_slots, controls):
    """All subsets of controls together with at most one data slot."""
    data = (0, *bits(all_slots ^ controls))
    now = controls
    keep = set()
    while True:
        keep.update(now | i for i in data)
        if not now:
            return keep
        now = (now-1) & controls


def solve(start, task):
    """Run a finite memoized game. A suspended task asks for another state."""
    table = {}
    work = [(start, task(*start))]
    value = None
    while work:
        state, call = work[-1]
        try:
            child = call.send(value)
        except StopIteration as done:
            work.pop()
            value = table[state] = done.value
        else:
            if child in table:
                value = table[child]
            else:
                work.append((child, task(*child)))
                value = None
    return value, len(table)


def separates(pair, keep, stats):
    """Return a logical separator with every visited set in keep, or None."""
    active = union(pair[1])

    def play(known, high):
        if not any(not p & high for p in pair[0]):
            return 1
        if not any(not p & (known ^ high) for p in pair[1]):
            return 0
        for i in bits(active ^ known):
            more = known | i
            if more not in keep:
                continue
            left = yield more, high
            if left is None:
                stats['failed_splits'] += 1
                continue
            right = yield more, high | i
            if right is not None:
                return i, left, right
            stats['failed_splits'] += 1
        return None

    tree, states = solve((0, 0), play)
    stats['separation_states'] += states
    return tree


def hole(pair, tree, stats):
    """A logical word outside both lists, or None if the lists are complete."""
    pending = [(tree, 0, union(pair[1]))]
    while pending:
        t, low, high = pending.pop()
        stats['logical_nodes'] += 1
        if isinstance(t, int):
            corner = low if t else high
            if not any((p & corner == p if t else not p & corner) for p in pair[t]):
                return corner
        else:
            i, left, right = t
            pending.extend(((right, low | i, high), (left, low, high ^ i)))
    return None


def expose(pair, area, children, z):
    """Lift through a simultaneous pivotal exterior. Unmentioned bits are low."""
    i = area & -area
    p = next(p for p in pair[1] if p & i and any(p & q == i for q in pair[0]))
    x = (p & ~area) | sum(c for c in children if c & z)
    demand(not any(p & x == p for p in pair[1]) and all(q & x for q in pair[0]),
           'lost gap on lift')
    return x


def complete(pair, blocks, width, ask, stats, ranked_only):
    prices = {}
    for area, (parts, pure) in blocks.items():
        raw = inside(pair, area)
        if parts and not pure:
            logical = quotient(raw, parts)
            keep = family(parts, prices, width, stats)
            if not ranked_only:
                costs = {p & -p: 1 for p in parts}
                control = control_set(logical, costs, width.bit_length()-1)
                if control is not None:
                    keep.update(covered_sets(sum(costs), control))
                    stats['cover_separations'] += 1
                    stats['largest_union'] = max(stats['largest_union'], len(keep))
            tree = separates(logical, keep, stats)
            if tree is None:
                return False
            z = hole(logical, tree, stats)
            if z is not None:
                x = expose(pair, area, parts, z)
                stats['gaps'] += 1
                raise Missing(ask(x), x)
        prices[area] = price(raw)
    return True


def as_chain(active, ask):
    """Peel constant cofactors. Some bits may become irrelevant."""
    low, high = 0, active
    steps = []
    while low != high:
        for i in bits(low ^ high):
            if ask(low | i):
                steps.append((i, 1))
                high ^= i
                break
            if not ask(high ^ i):
                steps.append((i, 0))
                low |= i
                break
        else:
            return ()
        if ask(low) or not ask(high):
            # The last test is a literal. Variables not tested are unused.
            steps[-1] = (i, None)
            return tuple(steps)
    raise ValueError('nonconstant chain expected')


def chain_rows(chain):
    rows = [], []
    core = [0, 0]
    for i, exit_at in chain:
        if exit_at is None:
            for b in (0, 1):
                rows[b].append(core[b] | i)
        else:
            rows[exit_at].append(core[exit_at] | i)
            core[1-exit_at] |= i
    return lists(rows)


def _recover(n, size, ask, stats, ranked_only):
    full = (1 << n)-1
    if ask(0) == ask(full):
        return ((0,), ()) if not ask(0) else ((), (0,))
    chain = as_chain(full, ask)
    if chain:
        return chain_rows(chain)
    known = set(), set()
    add(known, full, ask, 1, full, size)
    width = 1
    while True:
        stats['passes'] += 1
        try:
            active = close(known, full, ask, size)
            pair = lists(known)
            closures(pair, active, ask)
            blocks = hierarchy(pair, active)
            while not complete(pair, blocks, width, ask, stats, ranked_only):
                width *= 2
                demand(width <= 1 << n, 'no logical separator')
            stats['recovery_width'] = width
            return pair
        except Missing as error:
            add(known, full, ask, *error.args, size)


def recover(n, size, ask, stats=None, *, ranked_only=False):
    """Return the two complete lists in order (negative, positive)."""
    demand(n >= 0 and size >= 1, 'bad input')
    query = cache(ask)
    data = Counter()
    pair = _recover(n, size, query, data, ranked_only)
    demand(sum(map(len, pair)) <= size, 'invalid leaf promise')
    if stats is not None:
        stats.update(data)
        stats.update(queries=query.cache_info().misses, positives=len(pair[1]),
                     negatives=len(pair[0]))
    return pair


@dataclass(eq=False, slots=True)
class Action:
    source: object  # a raw singleton or a request for another program
    guess: int      # used for raw tests only
    left: object
    right: object


@dataclass(eq=False, slots=True)
class Plan:
    root: object
    fee: int
    chain: tuple = ()


def direct(chain):
    prog = Action(chain[-1][0], 0, 0, 1)
    for i, b in reversed(chain[:-1]):
        prog = Action(i, 1-b, prog if b else 0, 1 if b else prog)
    return Plan(prog, 1, chain)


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
            cost = max(x+guess, y+1-guess) if child.chain else max(x, y)+child.fee
            if best is None or cost < best[0]:
                best = cost, Action(key, guess, left[1], right[1])
        return best

    got, states = solve((horizon, (0,)*len(parts)), play)
    stats['schedule_states'] += states
    if got is None:
        return None
    return Plan(got[1], got[0])


def binary_refinement(blocks):
    """Refine AND/OR nodes by grouping adjacent children in pairs."""
    for area, (parts, pure) in blocks.items():
        if pure:
            while len(parts) > 2:
                nxt = []
                for k in range(1, len(parts), 2):
                    a, b = parts[k-1:k+1]
                    yield a | b, (a, b)
                    nxt.append(a | b)
                if len(parts) % 2:
                    nxt.append(parts[-1])
                parts = tuple(nxt)
        yield area, parts


def chain_partition(pair, blocks):
    """Minimum partition into chain modules at every strong node.

    At a complete node, children computing the same connective on raw
    bits can all join one other chain child. Crossings are impossible
    at a prime node. The returned masks are allowed to be weak modules.
    """
    pieces = {}
    forms = {}
    for area, (parts, pure) in blocks.items():
        raw = inside(pair, area)
        forms[area] = tuple(len(side) == 1 for side in raw)
        if not parts:
            pieces[area] = (area,)
            continue
        if not pure:
            pieces[area] = tuple(b for c in parts for b in pieces[c])
            continue
        # AND has one positive row, OR one negative, in the quotient.
        sign = int(len(quotient(raw, parts)[1]) == 1)
        merged = sum(c for c in parts if forms[c][sign])
        other = [c for c in parts if not c & merged]
        if merged:
            one = next((c for c in other if len(pieces[c]) == 1), None)
            if one is not None:
                merged |= one
                other.remove(one)
        pieces[area] = ((merged,) if merged else ()) + tuple(b for c in other for b in pieces[c])
    return pieces


def controlled(pair, area, outer, parts, pieces, subplans, limit, horizon, stats):
    prices = {c & -c: len(pieces[c]) for c in parts}
    picked = control_set(outer, prices, limit)
    if picked is None:
        return None
    controls = tuple(p for c in parts if c & picked for p in pieces[c])
    data = tuple(c for c in parts if not c & picked)
    chosen = controls+data
    demand(len(controls) <= limit and sum(chosen) == area, 'control partition')
    slot_bits = sum(c & -c for c in controls)
    keep = covered_sets(sum(c & -c for c in chosen), slot_bits)
    refined = quotient(inside(pair, area), chosen)
    inputs = []
    for block in controls:
        positives = inside(pair, block)[1]
        chain = as_chain(block, lambda x: int(any(p & x == p for p in positives)))
        demand(chain and sum(i for i, _ in chain) == block, 'invalid control chain')
        inputs.append(direct(chain))
    inputs.extend(subplans[c] for c in data)
    stats['cover_trials'] += 1
    stats['proper_refinements'] += int(len(chosen) > len(parts))
    stats['largest_cover_family'] = max(stats['largest_cover_family'], len(keep))
    return schedule(refined, chosen, inputs, keep, horizon, stats)


def plan(pair, active, horizon, bound, stats, ranked_only):
    def output(x):
        return int(any(p & x == p for p in pair[1]))

    chain = as_chain(active, output)
    if chain:
        return direct(chain)
    blocks = hierarchy(pair, active)
    pieces = None if ranked_only else chain_partition(pair, blocks)
    data = []
    prices = {}
    for area, parts in binary_refinement(blocks):
        raw = inside(pair, area)
        prices[area] = price(raw)
        chain = as_chain(area, lambda x: int(any(p & x == p for p in raw[1])))
        data.append((area, parts, chain, None if chain else quotient(raw, parts)))
    width = 1
    while True:
        subplans = {}
        stats['compile_attempts'] += 1
        for area, parts, chain, outer in data:
            if chain:
                current = direct(chain)
            else:
                children = [subplans[c] for c in parts]
                keep = family(parts, prices, width, stats)
                current = schedule(outer, parts, children, keep, horizon, stats)
                if not ranked_only and len(parts) > 2:
                    alternative = controlled(pair, area, outer, parts, pieces, subplans,
                                             width.bit_length()-1, horizon, stats)
                    if alternative is not None and (current is None or alternative.fee < current.fee):
                        current = alternative
                        stats['cover_wins'] += 1
                if current is None:
                    stats['schedule_failures'] += 1
                    break
            subplans[area] = current
        else:
            result = subplans[active]
            if result.fee <= bound:
                stats['compile_width'] = width
                return result
            stats['fee_failures'] += 1
        width *= 2
        demand(width <= 1 << active.bit_count(), 'no affordable plan')


def write(program, active, depth, stats):
    """Each execution path has its own stack of continuation frames."""
    def step(state):
        prog, stack, used, mistakes = state
        stats['max_mistakes'] = max(stats['max_mistakes'], mistakes)
        demand(mistakes <= program.fee, 'prefix fee exceeded')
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
            elif isinstance(prog.source, Plan):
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


def compile_lists(pair, size, epsilon, stats=None, *, ranked_only=False):
    """Compile complete lists. No oracle or comparison tree is used here."""
    demand(size >= 1 and 0 < epsilon < 1, 'bad leaf bound or tolerance')
    data = Counter()
    active = union(pair[1])
    if not active:
        if stats is not None:
            stats.update(leaves=1, depth=0, fee=0, cutoffs=0)
        return int(bool(pair[1]))
    bound = (9 if ranked_only else 18)*ceil_log(size)
    margin = ceil_log(1/Fraction(epsilon))
    horizon = min(active.bit_count(), 3*(bound+margin))
    program = plan(pair, active, horizon, bound, data, ranked_only)
    demand(1 <= program.fee <= bound, 'bad root fee')
    depth = min(horizon, 3*(program.fee+margin))
    tree = write(program, active, depth, data)
    demand(Fraction(data['cutoffs'], 1 << depth) <= epsilon, 'mass at cutoff')
    if stats is not None:
        stats.update(data)
        stats.update(horizon=horizon, cutoff=depth, cutoffs=data['cutoffs'], fee=program.fee)
    return tree


def learn(n, size, epsilon, ask, stats=None, *, ranked_only=False):
    """Explicit ordinary tree. Oracle inputs use the low n bits of an integer."""
    demand(0 < epsilon < 1, 'bad tolerance')
    pair = recover(n, size, ask, stats, ranked_only=ranked_only)
    return compile_lists(pair, size, epsilon, stats, ranked_only=ranked_only)
