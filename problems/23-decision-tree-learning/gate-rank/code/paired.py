"""Learning by separating failed rows from weighted decisions.

No decomposition, price or rank is supplied by the caller. All shared
continuations and memoized games are internal. The returned object
has fresh ordinary nodes, including below repeated child calls.
"""
from collections import Counter
from fractions import Fraction

import guards
import incidence
import sandwich as sn
import slot_search as ss
from trees import bits, demand


def components(rows):
    """Connected components after deleting redundant high conjunctions."""
    left = list(incidence.project(rows, 0, 0))
    while left:
        answer = [left.pop()]
        area = answer[0]
        while True:
            rest = []
            for row in left:
                if row & area:
                    area |= row
                    answer.append(row)
                else:
                    rest.append(row)
            if len(rest) == len(left):
                break
            left = rest
        yield tuple(sorted(answer)), area


def counts(pair, hierarchy):
    """Shortest prime of either sign, maximized over all modules below.

    At a complete AND, a union can reach b on both sides if children
    whose shortest zero certificates have length at least b suffice
    to supply b positive positions in total. Swap signs at an OR.
    """
    minima = {}
    witness = {}
    for area, (parts, complete) in hierarchy.items():
        raw = sn.inside(pair, area)
        minima[area] = tuple(min(row.bit_count() for row in side) for side in raw)
        floor = max([min(minima[area])]+[witness[block] for block in parts])
        if complete:
            outer = sn.quotient(raw, parts)
            sign = int(len(outer[1]) == 1)
            demand(len(outer[sign]) == 1, 'unrecognized complete quotient')
            total = 0
            for a, b in sorted(((minima[v][1-sign], minima[v][sign])
                                for v in parts), reverse=True):
                total += b
                floor = max(floor, min(a, total))
        witness[area] = floor
    return witness


def states(area, weights, budget):
    """Coefficient sum of product (1+2 z**w), truncated at budget."""
    v = [1]+[0]*budget
    for i in bits(area):
        d = weights[i]
        demand(d >= 1, 'unpaid high call')
        for j in range(budget, d-1, -1):
            v[j] += 2*v[j-d]
    return sum(v)


def game(rows, price, budget, weights=None):
    """Minimum worst bill with an exact tree under a weight cap.

    A position is a one-bit mask. Nonterminal replies have the form
    (test, continuation on zero, continuation on one). None means
    no exact tree fits. Returning the states used makes the search auditable.
    """
    if weights is None:
        weights = {i: 1 for i in price}

    def play(zero, one):
        possible = incidence.project(rows, zero, one)
        if not possible:
            return 0, 0
        if 0 in possible:
            return 0, 1
        left_over = budget - sum(weights[i] for i in bits(zero | one))
        best = None
        for i in bits(sn.union(possible)):
            if weights[i] > left_over:
                continue
            left = yield zero | i, one
            if left is None:
                continue
            right = yield zero, one | i
            if right is None:
                continue
            value = price[i] + max(left[0], right[0])
            if best is None or value < best[0]:
                best = value, (i, left[1], right[1])
        return best

    return ss.solve((0, 0), play)


def payment_order(row, slots, weights, factor=32):
    """Can the whole test prefix be paid for by any subsequent zero?

    Check every position, even if a particular execution would fail
    early. Equal comparison prices are broken by slot name.
    """
    total = 0
    order = sorted(bits(row), key=lambda i: (weights[i], i))
    for i in order:
        total += slots[i].fee
        if total > factor*weights[i]:
            return None
    return order


def strip(rows, slots, read, data, events=None, *, weights=None):
    """Clear eligible terms. Every attempt stops at its first zero.

    The basic version uses only the fixed cutoff 16. With prices also
    admit the cumulative test in Section 9. An unread suffix remains
    available to other surviving terms.
    """
    zero = one = 0
    while True:
        live = [row & ~one for row in rows if not row & zero]
        if not live or 0 in live:
            return (0,) if live else ()
        for selected in sorted(live, key=lambda p: (p.bit_count(), p)):
            if selected.bit_count() <= 16 and all(slots[i].fee <= 16 for i in bits(selected)):
                kind, order = 'short', bits(selected)
                break
            if weights is not None:
                order = payment_order(selected, slots, weights)
                if order is not None:
                    kind = 'priced'
                    data['priced_terms'] += 1
                    break
        else:
            return incidence.minimal(live)
        if events is not None:
            events.append((kind, selected))
        data['early_terms'] += 1
        for i in order:
            data['early_tests'] += 1
            if not read(i):
                zero |= i
                break
            one |= i
        else:
            return (0,)


def finish(enabled, slots, read, horizon, data, weights, budget, events=None, *, priced=False):
    """Offer an exact weighted game for each disjoint remaining part.

    With too small a trial cap we can still scan the terms directly.
    The prefix compiler checks this candidate in exactly the same way.
    """
    # If the original collection is small, use the unrestricted game.
    # A larger collection can benefit from a preliminary scan.
    if sn.union(enabled).bit_count() > horizon:
        enabled = strip(enabled, slots, read, data, events,
                        weights=weights if priced else None)
        if 0 in enabled:
            return True
    for rows, area in components(enabled):
        n = area.bit_count()
        price = {i: slots[i].fee for i in bits(area)}
        if n <= horizon:
            solution, used = game(rows, price, n)
        elif states(area, weights, budget) <= 3**horizon:
            solution, used = game(rows, price, budget, weights)
            data['weighted'] += 1
        else:
            solution, used = None, 0
        data['games'] += 1
        data['states'] += used
        data['largest'] = max(data['largest'], used)
        data['above'] += int(n > horizon)
        demand(used <= 3**horizon, 'partial input limit')
        if events is not None:
            events.append(('game', area, horizon, used,
                           None if solution is None else solution[0]))
        if solution is None:
            data['fallbacks'] += 1
            if any(all(read(i) for i in bits(row)) for row in rows):
                return True
        else:
            node = solution[1]
            while isinstance(node, tuple):
                node = node[1+read(node[0])]
            if node:
                return True
    return False


def strategy(rows, slots, sign, horizon, data, priority=None, *,
             threshold=None, events=None, weights=None, budget=None, priced=False, finisher=None):
    """Build a deterministic program, including the optional priority test.

    Maintain the original row identities even when two low parts become
    the same. All logical replies below are relative to the chosen sign.
    """
    flip = 1-sign
    high = sum(i for i, child in slots.items() if not child.chain)
    cheap = sum(i for i, child in slots.items() if guards.pure(child.chain, flip))
    unit = sum(i for i, child in slots.items() if guards.pure(child.chain, sign))
    degree = max(c.bit_count() for c in incidence.columns(rows).values())
    if weights is None:
        weights = {i: 1 for i in bits(high)}
    if budget is None:
        budget = len(slots)
    if threshold is None:
        threshold = 128*degree**3

    class Success(Exception):
        """A low-only row just became true inside a scan."""

    low = tuple(row for row in rows if not row & high)
    incident = {i: tuple(row for row in low if row & i) for i in bits(sn.union(low))}

    def execute(probe):
        zero = one = 0

        def read(i, singleton=False):
            nonlocal zero, one
            if (one | zero) & i:
                return int(bool(i & one))
            child = slots[i]
            if not child.chain:
                answer = probe(child, 0)
            else:
                for raw, stop in child.chain:
                    if singleton and unit & i:
                        prediction = flip
                    elif cheap & i:
                        prediction = sign
                    else:
                        prediction = 0 if stop is None else 1-stop
                    answer = probe(raw, prediction)
                    if stop is None or answer == stop:
                        break
            if answer == sign:
                one |= i
                if any(not row & ~one for row in incident.get(i, ())):
                    raise Success
                return 1
            zero |= i
            return 0

        def scan(mask):
            return all(read(i) for i in bits(mask))

        omit = 0
        if priority is not None:
            child, lo, hi = priority
            pins = ((x, b) for b, mask in enumerate((lo, hi))
                    for i in bits(mask) for x, _ in slots[i].chain)
            if all(probe(x, b) == b for x, b in pins):
                return probe(slots[child], 0)
            omit = child
            if events is not None:
                events.append(('miss', omit))

        mixed = tuple(row for row in rows if row & high and not row & omit)
        retired = set()
        while True:
            pending = tuple(row & ~high & ~one for row in low + mixed
                            if not row & zero and row & ~high & ~one)
            pos = next((i for i in pending if not i & (i-1) and i & unit), 0)
            if pos:
                if events is not None:
                    events.append(('singleton', pos))
                read(pos, True)
                continue
            offered = (p for p in mixed if p not in retired and not p & zero)
            votes = guards.vote(pending, offered, cheap & ~one)
            if not votes or max(votes.values()) <= threshold:
                break
            choice = min(votes, key=lambda p: (-votes[p], p))
            if events is not None:
                events.append(('vote', choice, votes[choice]))
            retired.add(choice)
            scan(choice & cheap & ~one)

        # The low answers of each enabled row are all known ones.
        enabled = []
        for row in mixed:
            if not row & zero and scan(row & ~high):
                enabled.append(row & high)
        if events is not None:
            events.append(('enabled', tuple(enabled)))
        # Evaluate the remaining low-only DNF after these pins. Minimize
        # here, and use original row prices for this whole final stage.
        rest = incidence.project(low, zero, one)
        if 0 in rest:
            return sign
        for row in rest:
            if not row & (row-1) and read(row, True):
                return sign
        costly = (p for p in rest if p.bit_count() >= 2)
        for row in sorted(costly, key=lambda p: ((p & ~cheap).bit_count(), p)):
            if not row & zero and scan(row):
                return sign
        if finisher is None:
            success = finish(enabled, slots, read, horizon, data, weights, budget, events,
                             priced=priced)
        else:
            success = finisher(enabled, slots, read, horizon, data)
        return sign if success else flip

    def program(probe):
        try:
            return execute(probe)
        except Success:
            return sign

    return program


def offered(pair, raw, parts, slots, sign, horizon, data, weights, budget, *, finisher=None):
    """Try all subcube-enabling tests. No unknown rank is used."""
    options = [None]
    for i, plan in slots.items():
        if plan.chain:
            continue
        pins = guards.matroid.pins(pair, raw, parts, i)
        if pins is not None:
            demand(all(guards.pure(slots[j].chain, 1-b) for b, mask in enumerate(pins)
                       for j in bits(mask)), 'impure priority pin')
            options.append((i, *pins))
    data['priorities'] += len(options)-1
    # If the union would already fit, or every possible high subterm
    # meets the fixed cutoff, a priced version is identical.
    high = sum(weights)
    different = len(weights) > horizon and (
        any(slots[i].fee > 16 for i in weights) or
        any((row & high).bit_count() > 16 for row in pair[sign]))
    for priced in ((False, True) if different and finisher is None else (False,)):
        for option in options:
            task = strategy(pair[sign], slots, sign, horizon, data, option,
                            weights=weights, budget=budget, priced=priced, finisher=finisher)
            method = 'priority' if option else 'pairs'
            if finisher is not None:
                method = 'staged_' + method
            if priced:
                method = 'priced_' + method
            yield guards.explicit(task, horizon, data), method, sign


def one_gate(pair, raw, parts, plans, horizon, data, weights, budget, trace=None):
    candidates = []
    for sign in (1, 0):
        candidates.extend(offered(pair, raw, parts, plans, sign, horizon, data, weights, budget))
    symmetric = guards.symmetric(pair, plans, horizon, data)
    if symmetric is not None:
        candidates.append((symmetric, 'classes', 1))
    plan, method, sign = min(candidates, key=lambda q: q[0].fee)
    if trace is not None:
        trace.append((horizon, sn.union(parts.values()), method, sign,
                      tuple(p.fee for p, _, _ in candidates)))
    plan.fee = max(1, plan.fee)
    data[method] += 1
    data['dual'] += 1-sign
    return plan


def compile_nodes(pair, hierarchy, horizon, data, bound, budget, trace=None, gate=one_gate):
    programs = {}
    for area, (blocks, _) in hierarchy.items():
        raw = sn.inside(pair, area)
        line = ss.as_chain(area, lambda x: any(p & x == p for p in raw[1]))
        if line:
            demand(sum(i for i, _ in line) == area, 'unused bit in a chain')
            programs[area] = ss.direct(line)
            programs[area].fee = 4
            continue
        parts = {c & -c: c for c in blocks}
        slots = {i: programs[c] for i, c in parts.items()}
        outer = sn.quotient(raw, blocks)
        weights = {i: max(1, bound[v]-1) for i, v in parts.items() if not slots[i].chain}
        programs[area] = gate(outer, raw, parts, slots, horizon, data, weights, budget, trace)
    final = sn.union(pair[1])
    return programs[final]


def compile_lists(pair, size, epsilon, stats=None, *, trace=None, gate=one_gate):
    """Try increasing horizons. Count every interrupted occurrence."""
    eps = Fraction(epsilon)
    demand(size >= 1 and 0 < eps < 1, 'bad size or tolerance')
    active = sn.union(pair[1])
    n = active.bit_count()
    if not n or ss.as_chain(active, lambda x: any(p & x == p for p in pair[1])):
        return guards.compile_lists(pair, size, eps, stats)
    data = Counter()
    nodes = sn.hierarchy(pair, active)
    bound = counts(pair, nodes)
    budget = min(n, max(1, (size-1).bit_length()))
    data['certificate'] = bound[active]
    horizon = 1
    while True:
        data['rounds'] += 1
        program = compile_nodes(pair, nodes, horizon, data, bound, budget, trace, gate)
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
