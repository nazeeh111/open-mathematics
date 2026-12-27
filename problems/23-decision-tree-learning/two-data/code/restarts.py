"""Dynamic program for discarding a verified prefix of heavy data inputs.

Each segment uses a position at most once. A deletion forgets completed
data but retains controls and debits their continuing prefixes. Expansion
uses recorded raw answers and completed child calls on the physical path.
"""
from functools import cache

from slot_search import Action, Plan, solve
from trees import bits, demand, summary, unfold


def subwords(mask):
    x = mask
    while True:
        yield x
        if not x:
            return
        x = (x-1) & mask


def matching(edges):
    endpoints = 0
    for e in sorted(edges):
        if not endpoints & e:
            endpoints |= e
    return endpoints


def cover_masks(cells, controls, prefixes, cap):
    """One matching per partial control word and interval in the fee order."""
    result = {0}
    for lo, seen in enumerate(prefixes[:-1]):
        for future in prefixes[lo+1:]:
            group = future ^ seen
            # A surviving triple came from the same original triple.
            # An edge needs two light inputs and exactly one member of group.
            triples = [(x, support & ~group) for x, support in cells.items()
                       if support.bit_count() == 3 and support & group and
                       (support & prefixes[-1]).bit_count() == 1]
            if not triples:
                continue
            for known in subwords(controls):
                by_word = {}
                for x, e in triples:
                    by_word.setdefault(known & x, set()).add(e)
                for edges in by_word.values():
                    chosen = matching(edges)
                    if chosen.bit_count() <= cap:
                        result.add(chosen)
    return frozenset(result)


def partner_masks(cells, controls, prefixes, cap):
    """Possible nonchain partners after the two homogeneous experiments."""
    heavy = prefixes[-1]
    result = {0}
    for lo, seen in enumerate(prefixes[:-1]):
        for future in prefixes[lo+1:]:
            triples = [(x, s & ~future) for x, s in cells.items()
                       if s.bit_count() == 3 and not s & ~heavy and not s & seen
                       and (s & future).bit_count() == 1]
            if not triples:
                continue
            for known in subwords(controls):
                unions = {}
                for x, e in triples:
                    word = x & known
                    unions[word] = unions.get(word, 0) | e
                result.update(b for b in unions.values() if b.bit_count() <= cap)
    return frozenset(result)


def remaining(horizon, controls_only):
    """The next segment starts with the unfinished controls already charged."""
    return horizon-sum(v for v in controls_only if v > 0)


def schedule(pair, parts, children, controls, horizon, log_size, stats, residual, support):
    """Optimize over logical deletions, declared only after an independence test."""
    labels = tuple(c & -c for c in parts)
    data = sum(labels) ^ controls
    light = sum(i for i, child in zip(labels, children) if child.chain)
    demand(not controls & ~light, 'a control must be a chain')
    heavy_order = sorted(((-child.fee, i) for i, child in zip(labels, children)
                          if not child.chain))
    masks = [0]
    for _, i in heavy_order:
        masks.append(masks[-1] | i)
    heavy = masks[-1]
    tables = {x: residual(pair, controls, x) for x in subwords(controls)}
    cells = {x: support(t[1]) for x, t in tables.items()}
    demand(all(s.bit_count() <= 3 for s in cells.values()), 'not a triple gate')
    groups = cover_masks(cells, controls, masks, 2*log_size+4)
    partners = partner_masks(cells, controls, masks, log_size)
    stats['partner_max'] = max(stats['partner_max'], max(r.bit_count() for r in partners))
    stats['matching_max'] = max(stats['matching_max'], max(b.bit_count() for b in groups))

    @cache
    def allowed(mask):
        return mask.bit_count() <= 3 or any((mask & ~b & ~r).bit_count() <= 3
                                            for b in groups for r in partners)

    @cache
    def affected(fixed, high):
        """Every position still relevant in at least one compatible profile."""
        live = 0
        for x, table in tables.items():
            if (x ^ high) & fixed & controls:
                continue
            residual_high = high & cells[x]
            residual_fixed = fixed & cells[x]
            live |= support(residual(table, residual_fixed, residual_high)[1])
        return live

    def search(life, count, state):
        demand(0 <= life <= remaining(horizon, state), 'unpaid continuing prefix')
        deleted = masks[count]
        high = sum(i for i, val in zip(labels, state) if val == -2)
        low = sum(i for i, val in zip(labels, state) if val == -1) | deleted
        if any(not p & ~high for p in pair[1]):
            return 0, 1
        if any(not p & ~low for p in pair[0]):
            return 0, 0
        if not life:
            return 0, None
        touched = data & sum(i for i, val in zip(labels, state) if val)
        best = None
        if count < len(masks)-1 and not touched & ~(low | high):
            live = affected(low | high, high)
            cleared = tuple(val if i & controls else 0 for i, val in zip(labels, state))
            for j in range(count+1, len(masks)):
                if (live | touched) & (masks[j] ^ deleted):
                    break
                stats['certified_jumps'] += 1
                allowance = remaining(horizon, cleared)
                if allowance != horizon:
                    stats['charged_prefixes'] += 1
                if touched & heavy:
                    stats['forgotten_calls'] += 1
                tail = yield allowance, j, cleared
                if tail is not None and (best is None or tail[0] < best[0]):
                    best = tail
        for z, (i, val, child) in enumerate(zip(labels, state, children)):
            if val < 0 or i & deleted or not allowed(touched | (i & data)):
                continue
            a, b = -1, -2
            key = child
            if child.chain:
                key, stop = child.chain[val]
                if stop == 0:
                    b = val+1
                if stop == 1:
                    a = val+1
            left = yield life-1, count, state[:z]+(a,)+state[z+1:]
            if left is None:
                continue
            right = yield life-1, count, state[:z]+(b,)+state[z+1:]
            if right is None:
                continue
            u, v = left[0], right[0]
            guess = int(v > u)
            fee = max(u+guess, v+1-guess) if child.chain else max(u,v)+child.fee
            if best is None or fee < best[0]:
                best = fee, Action(key, guess, left[1], right[1])
        return best

    result, states = solve((horizon, 0, (0,)*len(labels)), search)
    stats['reset_states'] += states
    return None if result is None else Plan(result[1], result[0])


def write(program, active, depth, stats, complete=None):
    """Unfold the selected program, reading every raw position at most once."""
    def step(state):
        prog, stack, used, ones, mistakes, done = state
        stats['max_mistakes'] = max(stats['max_mistakes'], mistakes)
        demand(mistakes <= program.fee, 'prefix fee exceeded')
        while True:
            if type(prog) is int:
                if not stack:
                    return prog
                site, stack = stack
                done = {**done, site.source: prog}
                prog = site.right if prog else site.left
            elif prog is None:
                demand(used.bit_count() == depth, 'premature local cutoff')
                if complete is not None:
                    return complete(ones)
                stats['cutoffs'] += 1
                return 0
            elif isinstance(prog.source, Plan):
                if prog.source in done:
                    stats['cached_calls'] += 1
                    prog = prog.right if done[prog.source] else prog.left
                    continue
                stack = (prog, stack)
                prog = prog.source.root
            else:
                i = prog.source
                demand(active & i and i & -i == i, 'invalid test')
                if used & i:
                    stats['replayed'] += 1
                    prog = prog.right if ones & i else prog.left
                    continue
                if used.bit_count() == depth:
                    if complete is not None:
                        return complete(ones)
                    stats['cutoffs'] += 1
                    return 0
                return (i, (prog.left, stack, used | i, ones, mistakes+prog.guess, done),
                        (prog.right, stack, used | i, ones | i, mistakes+1-prog.guess, done))

    tree = unfold((program.root, (), 0, 0, 0, {}), step)
    stats['leaves'], stats['depth'] = summary(tree)
    return tree
