"""Local control budgets for nested matroid dependence tests.

This variant need not add the number of controls over all visited gates.
It guesses the affordable local search width and measures the fees of
the programs it actually found. No optimal-tree prices are queried.
"""
from collections import Counter
from functools import cache

import matroid as mt
import sandwich as sn
import slot_search as ss
from sections import covered, subsets
from trees import bits, ceil_log, demand


def candidates(pair, cost, size, budget, stats):
    """Return all first successes of the obstruction searches within budget."""
    active = sum(cost)
    passed = set()
    query = cache(lambda x: covered(pair, x))
    for dual in (0, 1):
        todo = [(0, 0)]
        seen = set()
        while todo:
            used, spent = todo.pop()
            if used in seen:
                continue
            seen.add(used)
            stats['local_trials'] += 1
            free = active ^ used
            for x in subsets(used):
                if mt.recognize(query, x, free, dual, size) is None:
                    _, triple = mt.witness(query, x, free, dual, size)
                    for i in bits(triple):
                        if spent+cost[i] <= budget:
                            todo.append((used | i, spent+cost[i]))
                    break
            else:
                if used not in passed:
                    passed.add(used)
                    yield used


def scan(raw, parts):
    """An alternative costing at most the number of chain parts."""
    chains = []
    for piece in parts:
        inner = sn.inside(raw, piece)
        order = ss.as_chain(piece, lambda z: covered(inner, z))
        demand(order and sum(i for i, _ in order) == piece, 'invalid chain part')
        chains.append(ss.direct(order))

    def visit(index, ones):
        if index == len(parts):
            return 0, covered(raw, ones)
        low = yield index+1, ones
        high = yield index+1, ones | parts[index]
        return mt.attach(chains[index], low, high)
    plan, _ = ss.solve((0, 0), visit)
    demand(plan[0] <= len(parts), 'chain partition fee')
    return ss.Plan(plan[1], plan[0])


def options(gate, raw, parts, programs, controls, stats):
    """The base plan and its alternatives with one decisive child tested last
    after first checking its raw enabling subcube. No raw probes are replayed.
    """
    full = sum(parts)

    def standard(pinned, ones):
        left = tuple(bits(controls & ~pinned))
        remaining = full & ~(controls | pinned)

        def phase(j, high):
            if j == len(left):
                rows = mt.residual(gate, high, remaining)
                return mt.section(rows, raw, parts, programs, stats)
            i = left[j]
            low = yield j+1, high
            yes = yield j+1, high | i
            return mt.attach(programs[parts[i]], low, yes)
        return ss.solve((0, ones), phase)[0]

    base = standard(0, 0)
    yield ss.Plan(base[1], base[0]), False
    for i in bits(full ^ controls):
        child = programs[parts[i]]
        if child.chain:
            continue
        required = mt.pins(gate, raw, parts, i)
        if required is None:
            continue
        zeros, ones = required
        pending = zeros | ones
        stats['whole_guards'] += 1
        # Construct from the back. On failure, enable exactly the pins
        # from the prefix and suppress the now irrelevant child i.
        passed = (child.fee, child.root)
        for j in reversed(tuple(bits(pending))):
            block = programs[parts[j]]
            demand(block.chain, 'a required pin must have a pure fiber')
            rejected = standard(pending | i, (pending & ones) ^ j)
            if j & ones:
                passed = mt.attach(block, rejected, passed)
            else:
                passed = mt.attach(block, passed, rejected)
            pending ^= j
        yield ss.Plan(passed[1], passed[0]), True


def trial(pair, blocks, pieces, active, size, budget, stats, *, propose=candidates):
    built = {}
    for area, (children, pure) in blocks.items():
        raw = sn.inside(pair, area)
        chain = ss.as_chain(area, lambda z: covered(raw, z))
        if chain:
            built[area] = ss.direct(chain)
            continue
        gate = sn.quotient(raw, children)
        parts = {p & -p: p for p in children}
        costs = {i: len(pieces[p]) for i, p in parts.items()}
        choices = (0,) if pure else propose(gate, costs, size, budget, stats)
        best, guarded = None, False
        for used in choices:
            stats['first_successes'] += 1
            for plan, test in options(gate, raw, parts, built, used, stats):
                if best is None or plan.fee < best.fee:
                    best, guarded = plan, test
        if len(pieces[area]) <= budget:
            plain = scan(raw, pieces[area])
            if best is None or plain.fee < best.fee:
                best, guarded = plain, False
                stats['partition_savings'] += 1
        if best is None:
            return None
        stats['selected_guards'] += int(guarded)
        built[area] = best
    return built[active]


def compile_lists(pair, size, epsilon, stats=None, *, propose=candidates):
    """Compile the complete lists with local searches at increasing widths."""
    demand(size >= 1 and 0 < epsilon < 1, 'bad parameters')
    active = sn.union(pair[1])
    if not active:
        if stats is not None:
            stats.update(leaves=1, depth=0, fee=0, width=0, cutoff=0,
                         cutoffs=0, exact_leaves=1, error='0')
        return int(bool(pair[1]))
    data = Counter()
    program = mt.pure_list(pair, active)
    if program is not None:
        data['width'] = 0
        return mt.materialize(program, active, epsilon, 1, data, stats)
    blocks = sn.hierarchy(pair, active)
    pieces = ss.chain_partition(pair, blocks)
    log = ceil_log(size)
    demand(log >= 1, 'nonconstant full target needs at least two leaves')
    for width in range(active.bit_count()+1):
        a = (width+log)//(1+log)
        bound = 9*(32+2*a)*log
        program = trial(pair, blocks, pieces, active, size, width, data, propose=propose)
        if program is not None and program.fee <= bound:
            data['width'] = width
            return mt.materialize(program, active, epsilon, bound, data, stats)
    raise ValueError('all-chain partition should fit')


def learn(n, size, epsilon, ask, stats=None):
    """The input bits of a queried word are in its n low positions."""
    demand(0 < epsilon < 1, 'bad tolerance')
    pair = mt.recover(n, size, ask, stats)
    return compile_lists(pair, size, epsilon, stats)
