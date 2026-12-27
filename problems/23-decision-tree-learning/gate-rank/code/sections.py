"""Learning from hidden control inputs and small remaining functions.

The default cap 2 allows any remaining function of at most two inputs.
For larger caps the learner tries pure and mixed sections separately.
A separate trial allows longer conjunctions or longer disjunctions.
No controls, decomposition or search budget are supplied.
"""
from collections import Counter
from fractions import Fraction
from functools import cache

import sandwich as sn
import slot_search as ss
from trees import bits, ceil_log, demand


def subsets(mask):
    cur = mask
    while True:
        yield cur
        if not cur:
            return
        cur = (cur-1) & mask


def support(ask, base, free, cap):
    """Exact relevant set, or None after finding cap+1 pivotal edges.

    Success queries both corners of every remaining cylinder. A partial
    oracle can interrupt the search on an uncovered logical word.
    """
    found = 0
    while True:
        for ones in subsets(found):
            x = base | ones
            if ask(x) == ask(x | free):
                continue
            for i in bits(free):
                if ask(x | i):
                    found |= i
                    free ^= i
                    if found.bit_count() > cap:
                        return None
                    break
                x |= i
            else:
                raise ValueError('missing pivotal input')
            break
        else:
            return found


def nonzero(ask, base, free):
    """Nonzero coefficient on the support, also after further restrictions.

    The initial section has at most cap relevant slots. This test inspects
    restrictions of its small table, keeping the other inputs fixed low.
    """
    for pins in subsets(free):
        for ones in subsets(pins):
            rest = free ^ pins
            mask = support(ask, base | ones, rest, rest.bit_count())
            if mask and not sum((-1)**x.bit_count()*ask(base | ones | x)
                                for x in subsets(mask)):
                return False
    return True


def sparsify(pair, costs, picked, density):
    """Add controls until the remaining graph peels at degree 4*density.

    All residual weights have a common denominator, cleared each round.
    No linear programming oracle is needed.
    """
    edges = {i: 0 for i in costs}
    for row in pair[0]+pair[1]:
        for i in bits(row):
            edges[i] |= row ^ i
    remaining = dict(costs)
    while True:
        live = sum(costs) ^ picked
        while live:
            small = sum(i for i in bits(live)
                        if (edges[i] & live).bit_count() <= 4*density)
            if not small:
                break
            live ^= small
        if not live:
            return picked
        deg = {i: (edges[i] & live).bit_count() for i in bits(live)}
        key = min(deg, key=lambda i: Fraction(remaining[i], deg[i]))
        num, den = remaining[key], deg[key]
        for i in bits(sum(costs) ^ picked):
            remaining[i] = den*remaining[i]-num*deg.get(i, 0)
            demand(remaining[i] >= 0, 'negative residual weight')
            if not remaining[i]:
                picked |= i


def obstruction(ask, active, controls, cap, mixed=False):
    """Find a restriction of at most 2*cap+1 slots with a bad section."""
    data = active ^ controls
    cells = {}
    for ones in subsets(controls):
        area = support(ask, ones, data, cap)
        if area is None:
            fixed, live = ones, data
            for i in bits(data):
                if live.bit_count() <= 2*cap+1:
                    break
                if support(ask, fixed, live ^ i, cap) is None:
                    live ^= i
                elif support(ask, fixed | i, live ^ i, cap) is None:
                    live ^= i
                    fixed |= i
            return live, None
        if mixed:
            if not nonzero(ask, ones, area):
                return area, None
        elif area and not (all(ask(ones | i) for i in bits(area)) or
                           all(not ask(ones | (area ^ i)) for i in bits(area))):
            return area, None
        cells[ones] = area
    return None, cells


def controls_for(ask, costs, limit, cap, stats, mixed=False):
    """Branch on an obstruction, charging each selected slot its full weight."""
    active = sum(costs)
    table = cache(ask)
    todo = [(0, limit)]
    seen = set()
    while todo:
        used, left = todo.pop()
        if used in seen:
            continue
        seen.add(used)
        stats['control_trials'] += 1
        bad, cells = obstruction(table, active, used, cap, mixed)
        if cells is not None:
            return used, cells
        demand(0 < bad.bit_count() <= 2*cap+1 and not bad & used, 'bad obstruction')
        for i in reversed(tuple(bits(bad))):
            if costs[i] <= left:
                todo.append((used | i, left-costs[i]))
    return None


class Gap(Exception):
    """A formal word outside both known cones."""


def covered(pair, x):
    if any(p & x == p for p in pair[1]):
        return 1
    if any(not p & x for p in pair[0]):
        return 0
    raise Gap(x)


def one_sign(pair, costs, limit, sign):
    """Cover just the rows of one sign. On a partial pair return the first gap.

    A row is favorable when all its slots have the indicated value. After
    fixing the chosen controls, the surviving rows are empty or singletons.
    """
    picked = ss.control_set((pair[sign], ()), costs, limit)
    if picked is None:
        return None
    data = sum(costs) ^ picked
    cells = {}
    for x in subsets(picked):
        adverse = picked ^ x if sign else x
        residual = [row & data for row in pair[sign] if not row & adverse]
        if 0 in residual:
            cells[x] = 0
        else:
            group = sn.union(residual)
            other = x | (data ^ group if sign else group)
            demand(covered(pair, other) == 1-sign, 'inconsistent section')
            cells[x] = group
    return picked, cells


def finish(pair, blocks, width, cap, ask, stats):
    prices = {}
    for area, (parts, pure) in blocks.items():
        raw = sn.inside(pair, area)
        if parts and not pure:
            outer = sn.quotient(raw, parts)
            costs = {p & -p: 1 for p in parts}
            try:
                got = controls_for(lambda x: covered(outer, x), costs,
                                   width.bit_length()-1, cap, stats, mixed=cap > 2)
                if got is None:
                    for sign in (0, 1):
                        got = one_sign(outer, costs, width.bit_length()-1, sign)
                        if got is not None:
                            stats['one_sign_certificates'] += 1
                            break
                if got is not None:
                    stats['section_certificates'] += 1
                else:
                    keep = ss.family(parts, prices, width, stats)
                    sep = ss.separates(outer, keep, stats)
                    if sep is None:
                        return False
                    z = ss.hole(outer, sep, stats)
                    if z is not None:
                        stats['price_gaps'] += 1
                        raise Gap(z)
            except Gap as gap:
                (z,) = gap.args
                x = ss.expose(pair, area, parts, z)
                stats['gaps'] += 1
                raise sn.Missing(ask(x), x) from None
        prices[area] = ss.price(raw)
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
    width = 1
    while True:
        stats['passes'] += 1
        try:
            active = sn.close(known, full, ask, size)
            pair = sn.lists(known)
            sn.closures(pair, active, ask)
            blocks = sn.hierarchy(pair, active)
            while not finish(pair, blocks, width, cap, ask, stats):
                width *= 2
                demand(width <= 1 << n, 'exhausted search')
            stats['recovery_width'] = width
            return pair
        except sn.Missing as error:
            sn.add(known, full, ask, *error.args, size)


def recover(n, size, ask, stats=None, *, cap=2):
    """Recover both lists of minimal certificates by membership queries."""
    demand(n >= 0 and size >= 1 and cap >= 1, 'bad parameters')
    data = Counter()
    query = cache(ask)
    pair = _recover(n, size, query, cap, data)
    demand(sum(map(len, pair)) <= size, 'invalid leaf promise')
    if stats is not None:
        stats.update(data)
        stats.update(queries=query.cache_info().misses, positives=len(pair[1]),
                     negatives=len(pair[0]))
    return pair


def scale(cap, density=1):
    """One uniform power for the fee invariant, independent of formula height."""
    a = 1 << cap
    if cap > 2:
        words = 1 << (4*density+1)
        gap = 1+cap*(cap+2)**cap
        rounds = (cap+1)*words**2*(gap+2)*(1+words*a)
        locate = (a+1)*words*a*(gap+2)
        return 2*(2*(2*rounds+locate)+1+cap)
    rounds = 6+4*a*(cap+3)
    locate = 2*(a+1)*a*(cap+3)
    return 2*(2*(2*rounds+locate)+1+cap)


def allowed(controls, cells, cap):
    """Include a section for the preliminary pins and one for the continuation."""
    groups = set(cells.values())
    # At most cap-1 preliminary data inputs, even after a failed agreement.
    pairs = {a | b for a in groups for b in groups}
    data = set()
    for both in pairs:
        data.update(x for x in subsets(both) if x.bit_count() < 2*cap)
    return {c | x for c in subsets(controls) for x in data}


def section_plan(pair, area, outer, parts, pieces, programs, limit, cap, horizon, stats,
                 mixed=False, density=1, sign=None):
    costs = {c & -c: len(pieces[c]) for c in parts}
    def ask(x):
        return covered(outer, x)

    if sign is None:
        got = controls_for(ask, costs, limit, cap, stats, mixed)
    else:
        got = one_sign(outer, costs, limit, sign)
    if got is None:
        return None
    picked, cells = got
    if sign is not None:
        span = max(x.bit_count() for x in cells.values())
        if span <= cap or span > limit:
            return None
        stats['one_sign_trials'] += 1
        cap = span
    if mixed:
        stats['mixed_trials'] += 1
        more = sparsify(outer, costs, picked, density)
        if more != picked:
            if sum(costs[i] for i in bits(more)) > 5*limit:
                return None
            stats['augmented'] += 1
            picked = more
            bad, cells = obstruction(ask, sum(costs), picked, cap, True)
            demand(bad is None, 'lost hereditary condition')
        limit *= 5
    controls = tuple(p for c in parts if c & picked for p in pieces[c])
    data = tuple(c for c in parts if not c & picked)
    chosen = controls+data
    demand(len(controls) <= limit and sum(chosen) == area, 'control partition')
    keep = allowed(sum(c & -c for c in controls), cells, cap)
    refined = sn.quotient(sn.inside(pair, area), chosen)
    inputs = []
    for block in controls:
        positives = sn.inside(pair, block)[1]
        chain = ss.as_chain(block, lambda x: int(any(p & x == p for p in positives)))
        demand(chain and sum(i for i, _ in chain) == block, 'invalid chain')
        inputs.append(ss.direct(chain))
    inputs.extend(programs[c] for c in data)
    stats['section_trials'] += 1
    stats['refinements'] += int(len(chosen) > len(parts))
    stats['largest_family'] = max(stats['largest_family'], len(keep))
    stats['max_section'] = max(stats['max_section'], max(x.bit_count() for x in cells.values()))
    return ss.schedule(refined, chosen, inputs, keep, horizon, stats)


def plan(pair, active, horizon, bound, cap, stats, density):
    def output(x):
        return int(any(p & x == p for p in pair[1]))

    chain = ss.as_chain(active, output)
    if chain:
        return ss.direct(chain)
    blocks = sn.hierarchy(pair, active)
    pieces = ss.chain_partition(pair, blocks)
    levels, prices = [], {}
    for area, parts in ss.binary_refinement(blocks):
        raw = sn.inside(pair, area)
        prices[area] = ss.price(raw)
        chain = ss.as_chain(area, lambda x: int(any(p & x == p for p in raw[1])))
        levels.append((area, parts, chain, None if chain else sn.quotient(raw, parts)))
    width = 1
    while True:
        programs = {}
        stats['compile_attempts'] += 1
        for area, parts, chain, outer in levels:
            if chain:
                programs[area] = ss.direct(chain)
                continue
            best = None
            if len(parts) > 2:
                best = section_plan(pair, area, outer, parts, pieces, programs,
                                    width.bit_length()-1, cap, horizon, stats)
                if cap > 2:
                    alt = section_plan(pair, area, outer, parts, pieces, programs,
                                       width.bit_length()-1, cap, horizon, stats,
                                       mixed=True, density=density)
                    if alt is not None and (best is None or alt.fee < best.fee):
                        best = alt
                        stats['mixed_choices'] += 1
                for sign in (0, 1):
                    alt = section_plan(pair, area, outer, parts, pieces, programs,
                                       width.bit_length()-1, cap, horizon, stats, sign=sign)
                    if alt is not None and (best is None or alt.fee < best.fee):
                        best = alt
            keep = ss.family(parts, prices, width, stats)
            ranked = ss.schedule(outer, parts, [programs[c] for c in parts], keep,
                                 horizon, stats)
            if best is not None and (ranked is None or best.fee <= ranked.fee):
                stats['section_wins'] += 1
            else:
                best = ranked
            if best is None:
                stats['schedule_failures'] += 1
                break
            programs[area] = best
        else:
            root = programs[active]
            if root.fee <= bound:
                stats['compile_width'] = width
                return root
            stats['fee_failures'] += 1
        width *= 2
        demand(width <= 1 << active.bit_count(), 'no affordable program')


def compile_lists(pair, size, epsilon, stats=None, *, cap=2, density=1):
    """Compile complete prime lists into one ordinary unshared tree."""
    demand(size >= 1 and 0 < epsilon < 1 and cap >= 1 and density >= 1, 'invalid parameters')
    active = sn.union(pair[1])
    if not active:
        if stats is not None:
            stats.update(leaves=1, depth=0, fee=0, cutoffs=0, cutoff=0, horizon=0)
        return int(bool(pair[1]))
    data = Counter()
    bound = 9*scale(cap, density)*ceil_log(size)
    margin = ceil_log(1/Fraction(epsilon))
    horizon = min(active.bit_count(), 3*(bound+margin))
    program = plan(pair, active, horizon, bound, cap, data, density)
    demand(1 <= program.fee <= bound, 'bad fee')
    depth = min(horizon, 3*(program.fee+margin))
    tree = ss.write(program, active, depth, data)
    demand(Fraction(data['cutoffs'], 1 << depth) <= epsilon, 'unfinished mass')
    if stats is not None:
        stats.update(data)
        stats.update(horizon=horizon, cutoff=depth, cutoffs=data['cutoffs'], fee=program.fee)
    return tree


def learn(n, size, epsilon, ask, stats=None, *, cap=2, density=1):
    """Ask only about the original n-bit target. Bit zero is least significant."""
    demand(0 < epsilon < 1 and density >= 1, 'invalid parameters')
    first, second = {}, {}
    pair = recover(n, size, ask, first, cap=cap)
    tree = compile_lists(pair, size, epsilon, second, cap=cap, density=density)
    if stats is not None:
        stats.update(first)
        stats.update(second)
        stats['control_trials'] = first.get('control_trials', 0)+second.get('control_trials', 0)
    return tree
