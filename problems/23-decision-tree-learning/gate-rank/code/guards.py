"""A deterministic membership learner for hidden gates with bounded occurrences.

Each slot is the least singleton mask in a disjoint block. At a gate,
shared slots feed several products. A nonchain in just one product can
itself have an arbitrary hierarchy of gates. See ../guards.tex.

Programs and shared continuations are internal. learn() returns a fresh
ordinary tree. All stopping decisions use exact integers or fractions.
"""
from collections import Counter
from fractions import Fraction
from functools import cache

import incidence
import learner
import matroid
import modules
import orbits
import sandwich as sn
import slot_search as ss
from trees import bits, demand, summary, unfold


def transversal_gap(side, other, stats):
    """A minimal hitting set missing from the other list, or None.

    Singleton rows force their unique positions. Every remaining position
    of a minimal hitting set can be assigned a distinct private row. Guess
    just the SET of private rows and compute all feasible suffix masks.
    """
    fixed = sum(p for p in side if p.bit_count() == 1)
    terms = tuple(p for p in side if p.bit_count() > 1)
    demand(not sn.union(terms) & fixed and 0 not in side, 'nonminimal row list')
    known = set(other)
    columns = incidence.columns(terms)
    full = (1 << len(terms))-1
    if not full:
        return None if fixed in known else fixed

    for chosen in range(1, full+1):
        stats['private_masks'] += 1
        buckets = {j: [] for j in bits(chosen)}
        for x, col in columns.items():
            j = col & chosen
            if j in buckets:
                buckets[j].append((x, col))
        if not all(buckets.values()):
            continue
        groups = list(buckets.values())
        missing = full ^ chosen

        # Restrict to non-private rows. Store the feasible covered masks.
        good = [{0}]
        for options in reversed(groups):
            good.append({u | (col & missing) for _, col in options for u in good[-1]})
            stats['suffix_masks'] += len(good[-1])
        if missing not in good[-1]:
            continue
        todo = [(0, missing, fixed)]
        while todo:
            j, need, hit = todo.pop()
            if j == len(groups):
                demand(not need, 'incomplete cover')
                stats['transversals'] += 1
                if hit not in known:
                    return hit
                continue
            permitted = good[len(groups)-1-j]
            for x, col in groups[j]:
                left = need & ~col
                if any(not left & ~u for u in permitted):
                    todo.append((j+1, left, hit | x))
    return None


class Gap(Exception):
    """An uncovered word in a provisional quotient."""


def certify(pair, size, budget, stats):
    """Total, missing word (exception), or trial budget insufficient."""
    b = min((1, 0), key=lambda s: sum(p.bit_count() > 1 for p in pair[s]))
    m = sum(p.bit_count() > 1 for p in pair[b])
    live = sn.union(pair[1])
    if m <= budget:
        hit = transversal_gap(pair[b], pair[1-b], stats)
        if hit is not None:
            raise Gap(live ^ hit if b else hit)
        return True

    slots = tuple(bits(live))

    def label(pattern):
        x = modules.place(pattern, slots)
        if any(p & x == p for p in pair[1]):
            return 1
        if any(not p & x for p in pair[0]):
            return 0
        raise Gap(x)

    stats['orbit_trials'] += 1
    return orbits.recover(len(slots), size, budget, label, stats) is not None


def recover(n, size, ask, stats=None, *, shortcut=True):
    """Use only genuine membership answers. Retain lessons on a restart."""
    demand(n >= 0 and size >= 1, 'bad dimension or size')
    data = Counter()
    query = cache(ask)
    full = (1 << n)-1
    budget = 1
    if query(0) == query(full):
        pair = ((), (0,)) if query(0) else ((0,), ())
    elif chain := ss.as_chain(full, query):
        pair = ss.chain_rows(chain)
    elif shortcut and (p := matroid.first_pass(full, query, size, data)) is not None:
        pair = p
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
                    try:
                        while not certify(outer, size, budget, data):
                            demand(budget < n, 'too many groups')
                            budget = min(2*budget, n)
                    except Gap as gap:
                        z = ss.expose(pair, area, parts, gap.args[0])
                        data['gaps'] += 1
                        raise sn.Missing(query(z), z) from None
                break
            except sn.Missing as missing:
                sn.add(known, full, query, *missing.args, size)
    demand(sum(map(len, pair)) <= size, 'invalid leaf bound')
    if stats is not None:
        stats.update(data)
        stats.update(queries=query.cache_info().misses, discovery=budget,
                     positives=len(pair[1]), negatives=len(pair[0]))
    return pair


def pure(chain, stop):
    """Whether this chain is a pure AND (stop 0) or pure OR (stop 1)."""
    return bool(chain) and all(b == stop for _, b in chain[:-1])


def vote(rows, possible, bare):
    """Each nonsingleton low row votes with its first two positions."""
    count = Counter()
    for p in rows:
        if p & (p-1):
            a = p & -p
            c = p ^ a
            count[a] += 1
            count[c & -c] += 1
    return {row: sum(count[i] for i in bits(row & bare)) for row in possible}


class Need(Exception):
    """The program asks for another raw answer or whole nonchain value."""


def explicit(task, horizon, data):
    """Replay a deterministic local strategy on both branches at each test.

    A prefix of a plan can finish early. Every raw test costs 4 per
    mistake with a deduction of one. A whole child pays its full fee.
    """
    def play(history):
        data['local_states'] += 1
        current = iter(history)
        seen = {}

        def read(source, prediction):
            if source in seen:
                return seen[source]
            reply = next(current, None)
            if reply is None:
                raise Need(source, prediction)
            seen[source] = reply
            return reply

        try:
            b = task(read)
        except Need as ask:
            source, guess = ask.args
            if len(history) >= horizon:
                return 0, None
        else:
            demand(next(current, None) is None, 'inconsistent replay')
            return 0, int(b)
        left = yield history+(0,),
        right = yield history+(1,),
        if isinstance(source, ss.Plan):
            fee = source.fee + max(left[0], right[0])
        else:
            fee = max(0, left[0]+4*guess-1, right[0]+3-4*guess)
        return fee, ss.Action(source, guess, left[1], right[1])

    (cost, root), _ = ss.solve(((),), play)
    return ss.Plan(root, cost)


def strategy(rows, slots, high, sign, threshold, priority=None, trace=None, resolver=None):
    """Fix one orientation and, optionally, one child to test for priority."""
    flip = 1-sign
    cheap = sum(i for i, h in slots.items() if pure(h.chain, flip))
    price = {i: (0 if cheap & i else 4 if h.chain else h.fee)
             for i, h in slots.items()}

    def program(read):
        one = zero = 0

        def get(i, unit=False):
            """All slot replies are in the chosen orientation."""
            nonlocal zero, one
            if (one | zero) & i:
                return int(bool(i & one))
            h = slots[i]
            if h.chain:
                for x, stop in h.chain:
                    # The final literal is part of the same pure scan.
                    if unit and pure(h.chain, sign):
                        guess = flip
                    elif cheap & i:
                        guess = sign
                    else:
                        guess = 0 if stop is None else 1-stop
                    value = read(x, guess)
                    if stop is None or value == stop:
                        break
            else:
                value = read(h, 0)
            if value == sign:
                one |= i
                return 1
            zero |= i
            return 0

        def scan(p):
            return all(get(i) for i in bits(p))

        omit = 0
        if priority is not None:
            child, lo, hi = priority
            required = tuple((x, b) for b, mask in enumerate((lo, hi))
                             for i in bits(mask) for x, _ in slots[i].chain)
            if all(read(x, b) == b for x, b in required):
                return read(slots[child], 0)
            # The child is irrelevant after a failed pin. A replay of
            # a preliminary bit uses its old value with no new test.
            omit = child

        low = tuple(p for p in rows if not p & high)
        mixed = tuple(p for p in rows if p & high and not p & omit)
        retired = set()
        while True:
            pending = incidence.project(low, zero, one)
            if 0 in pending:
                return sign
            offered = (p for p in mixed if p not in retired and not p & zero)
            scores = vote(pending, offered, cheap & ~one)
            if not scores or max(scores.values()) <= threshold:
                break
            guard = min(scores, key=lambda p: (-scores[p], p))
            if trace is not None:
                trace.append(('guard', guard, scores[guard]))
            retired.add(guard)
            scan(guard & cheap & ~high)

        for i in pending:
            if i.bit_count() == 1 and get(i, True):
                return sign
        # Keep original prices even when a slot is already known to be 1.
        for p in sorted((p for p in pending if p.bit_count() >= 2),
                        key=lambda p: (sum(price[i] for i in bits(p)), p)):
            if not p & zero:
                if trace is not None:
                    trace.append(('row', p))
                if scan(p):
                    return sign
        # Every failed group stops at the first zero, even on rare runs.
        if resolver is None:
            live = [p & high for p in mixed if not p & zero and scan(p & ~high)]
        else:
            live = resolver(mixed, high, lambda: (zero, one), scan, trace)
        return sign if any(scan(group) for group in live) else flip

    return program


def priced(pair, raw, parts, slots, sign, horizon, data, *, threshold=None,
           selected=None, resolver=None):
    """Generate the plain and subcube-priority versions."""
    occ = incidence.columns(pair[sign])
    degree = max(d.bit_count() for d in occ.values())
    if threshold is None:
        threshold = 128*degree**3
    high = (sum(i for i, h in slots.items() if not h.chain and occ[i].bit_count() == 1)
            if selected is None else selected)
    options = [None]
    for i in bits(high):
        if slots[i].chain:
            continue
        wanted = matroid.pins(pair, raw, parts, i)
        if wanted is not None:
            demand(all(pure(slots[j].chain, 1-b) for b, mask in enumerate(wanted)
                       for j in bits(mask)), 'pin outside a pure chain')
            options.append((i, *wanted))

    data['private_max'] = max(data['private_max'], high.bit_count())
    data['priority_trials'] += len(options)-1
    for priority in options:
        task = strategy(pair[sign], slots, high, sign, threshold, priority, resolver=resolver)
        plan = explicit(task, horizon, data)
        yield plan, ('priority' if priority else 'rows'), sign


class Symmetry(learner.ClassPlan):
    """Use the earlier four-choice game with child fees in units of four."""

    @staticmethod
    def initial(child):
        return child

    def __init__(self, gate, slots, horizon):
        self.depth = horizon
        self.cache = {}
        self.lines = {i: p.chain or None for i, p in slots.items()}
        self.runs = {i: learner.split_runs(h) for i, h in self.lines.items() if h}
        self.cost = {i: max(1, (p.fee+3)//4) for i, p in slots.items()}
        self.start = learner.ClassPlan.initial(gate)
        self.bound = 4*self.fill(self.start)

    def convert(self, slots):
        out = {}
        for key, (_, move) in self.cache.items():
            kind = move[0]
            if kind == 'return':
                out[key] = move[1]
                continue
            if kind == 'abort':
                out[key] = None
                continue
            _, source, a, b = move
            left, right = out[a], out[b]
            if kind == 'whole':
                stop = source[0][1]
                node = (left, right)[1-stop]
                for x, _ in reversed(source):
                    node = ss.Action(x, 1-stop, node if stop else left,
                                     right if stop else node)
            elif kind == 'call':
                node = ss.Action(slots[source], 0, left, right)
            else:
                demand(kind == 'test', 'unknown symmetric instruction')
                guess = int(self.cache[b][0] > self.cache[a][0])
                node = ss.Action(source, guess, left, right)
            out[key] = node
        return ss.Plan(out[self.start], self.bound)


def symmetric(pair, slots, horizon, data):
    labels = tuple(slots)
    neg, pos = (tuple(modules.pack(p, labels) for p in side) for side in pair)
    classes = orbits.partition(len(labels), (set(neg), set(pos)))
    if len(classes) > horizon:
        return None
    gate = modules.Op(labels, orbits.OrbitGate(pos, neg, classes))
    game = Symmetry(gate, slots, horizon)
    data['symmetric_states'] += len(game.cache)
    return game.convert(slots)


def compile_gate(outer, raw, parts, slots, horizon, data, symmetry):
    """Take the lowest certified fee. Ties retain a fixed deterministic order."""
    candidates = []
    if symmetry:
        extra = symmetric(outer, slots, horizon, data)
        if extra is not None:
            candidates.append((extra, 'classes', 1))
    for sign in (1, 0):
        candidates.extend(priced(outer, raw, parts, slots, sign, horizon, data))
    plan, method, sign = min(candidates, key=lambda item: item[0].fee)
    # The lower bound on the fee is useful when rounding whole calls.
    plan.fee = max(1, plan.fee)
    data[method] += 1
    data['dual'] += 1-sign
    return plan


def compile_nodes(pair, hierarchy, horizon, data, symmetry):
    programs = {}
    for area, (blocks, _) in hierarchy.items():
        raw = sn.inside(pair, area)
        line = ss.as_chain(area, lambda x: any(p & x == p for p in raw[1]))
        if line:
            demand(sum(i for i, _ in line) == area, 'irrelevant position in a strong node')
            programs[area] = ss.direct(line)
            programs[area].fee = 4
            continue
        parts = {c & -c: c for c in blocks}
        slots = {i: programs[c] for i, c in parts.items()}
        outer = sn.quotient(raw, blocks)
        programs[area] = compile_gate(outer, raw, parts, slots, horizon, data, symmetry)
    return programs[sn.union(pair[1])]


def profile(plan):
    """Unfold counts by depth. An interrupted call ends the entire run."""
    if plan.chain:
        return matroid.profile(plan)

    def visit(node):
        if node is None:
            return {(2, 0): 1}
        if isinstance(node, int):
            return {(node, 0): 1}
        low = yield node.left,
        high = yield node.right,
        if isinstance(node.source, ss.Plan):
            choices = yield node.source.root,
        else:
            choices = {(0, 1): 1, (1, 1): 1}
        counts = Counter()
        for (b, d), copies in choices.items():
            if b == 2:
                counts[2, d] += copies
            else:
                for (label, extra), n in (high if b else low).items():
                    counts[label, d+extra] += copies*n
        return counts

    return ss.solve((plan.root,), visit)[0]


def cutoff(plan, n, horizon, epsilon):
    counts = profile(plan)
    demand(all(d <= n and (b != 2 or d >= horizon)
               for b, d in counts), 'premature stop or repeated position')
    demand(sum(c << (n-d) for (_, d), c in counts.items()) == 1 << n,
           'missing input mass')
    missed = sum(c << (n-d) for (b, d), c in counts.items() if b)
    for d in range(horizon+1):
        missed -= counts.get((1, d), 0) << (n-d)
        if missed*epsilon.denominator <= epsilon.numerator << n:
            return d, Fraction(missed, 1 << n)
    return None


def write(plan, active, depth, stats):
    """The only materialization step. Both answer branches get fresh nodes."""
    def step(state):
        node, stack, tested, mistakes = state
        stats['max_mistakes'] = max(stats['max_mistakes'], mistakes)
        used = tested.bit_count()
        demand(4*mistakes-used <= plan.fee, 'unpaid raw prefix')
        while True:
            if isinstance(node, int):
                if not stack:
                    return node
                parent, stack = stack
                node = parent.right if node else parent.left
            elif used == depth:
                stats['cutoffs'] += 1
                return 0
            elif node is None:
                raise ValueError('local interruption before the global cutoff')
            elif isinstance(node.source, ss.Plan):
                stack = (node, stack)
                node = node.source.root
            else:
                i = node.source
                demand(active & i and not tested & i, 'illegal raw probe')
                return (i, (node.left, stack, tested | i, mistakes+node.guess),
                        (node.right, stack, tested | i, mistakes+1-node.guess))

    tree = unfold((plan.root, (), 0, 0), step)
    stats['leaves'], stats['depth'] = summary(tree)
    demand(stats['depth'] <= depth and stats['leaves'] <= 1 << depth, 'output bound')
    return tree


def compile_lists(pair, size, epsilon, stats=None, *, classes=True):
    """Compile total lists. Neither rank nor an occurrence bound is supplied."""
    eps = Fraction(epsilon)
    demand(size >= 1 and 0 < eps < 1, 'invalid parameters')
    active = sn.union(pair[1])
    n = active.bit_count()
    data = Counter()
    if not active:
        if stats is not None:
            stats.update(fee=0, horizon=0, cutoff=0, cutoffs=0, leaves=1, depth=0, error='0')
        return int(bool(pair[1]))
    simple = ss.as_chain(active, lambda x: any(p & x == p for p in pair[1]))
    if simple:
        plan = ss.direct(simple)
        plan.fee = 4
        horizon = n
        chosen = cutoff(plan, n, horizon, eps)
    else:
        blocks = sn.hierarchy(pair, active)
        horizon = 1
        while True:
            for symmetry in ((False, True) if classes else (False,)):
                data['rounds'] += 1
                plan = compile_nodes(pair, blocks, horizon, data, symmetry)
                chosen = cutoff(plan, n, horizon, eps)
                if chosen is not None:
                    break
            if chosen is not None:
                break
            demand(horizon < n, 'complete program lost mass')
            horizon = min(2*horizon, n)
    depth, risk = chosen
    tree = write(plan, active, depth, data)
    if stats is not None:
        stats.update(data)
        stats.update(fee=plan.fee, horizon=horizon, cutoff=depth,
                     cutoffs=data['cutoffs'], error=matroid.error_text(risk))
    return tree


def learn(n, size, epsilon, ask, stats=None):
    """Return an explicit tree of error at most epsilon on the uniform cube."""
    demand(0 < epsilon < 1, 'accuracy outside (0,1)')
    pair = recover(n, size, ask, stats)
    return compile_lists(pair, size, epsilon, stats)
