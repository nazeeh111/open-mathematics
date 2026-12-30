"""Find the hidden bits, certify disjoint factors and compile an ordinary tree.

Python 3.10+. A position is a one-bit mask. Words are masks of high bits.
The caller supplies an increasing oracle, a leaf bound s and r >= 1.
A factor is a tuple of masks for its minimal positive terms. A tuple of
factors is their conjunction. A tree is a bit or (mask, low, high).
This reference implementation uses ordinary recursion and explicit lists."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import comb


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask):
    item = 0
    while True:
        yield item
        if item == mask:
            break
        item = (item - mask) & mask


def short_sets(mask, r):
    names = tuple(bits(mask))
    for size in range(min(r, len(names)) + 1):
        for chosen in combinations(names, size):
            yield sum(chosen)


def union(masks):
    result = 0
    for mask in masks:
        result |= mask
    return result


def shrink(mask, test):
    assert test(mask)
    for i in bits(mask):
        if test(mask ^ i):
            mask ^= i
    return mask


def _enumerate(edges, cap):
    """One breadth-first level. Yield smaller instances to the driver."""
    if not edges:
        return [0]
    if 0 in edges:
        return []

    def hits(word):
        return all(word & e for e in edges)

    queue = [shrink(union(edges), hits)]
    seen = set(queue)
    if cap == 1:
        return queue
    for current in queue:
        for i in bits(current):
            reduced = [e ^ i for e in edges if e & current == i]
            batch = yield reduced
            for add in batch:
                target = shrink((current ^ i) | add, hits)
                assert target & ~current == add
                if target not in seen:
                    seen.add(target)
                    queue.append(target)
                    if len(queue) == cap:
                        return queue
    return queue


def transversals(edges, cap):
    """Enumerate minimal hitting sets with a cap and explicit work stack."""
    assert cap > 0
    todo = [_enumerate(edges, cap)]
    result = None
    while todo:
        try:
            smaller = todo[-1].send(result)
        except StopIteration as done:
            todo.pop()
            result = done.value
        else:
            todo.append(_enumerate(smaller, cap))
            result = None
    return result


def value(factors, word):
    """Empty product denotes one. A factor with no terms gives zero."""
    return int(all(any(not term & ~word for term in terms)
                   for terms in factors))


def discrepancy(f, ground, factors, s):
    """Return a different word, or None after exact equality."""
    count = 0
    for pieces in product(*factors):
        x = union(pieces)
        if not f(x):
            return x
        for i in bits(x):
            if f(x ^ i):
                return x ^ i
        count += 1
        assert count <= s
    count = 0
    for terms in factors:
        for n in transversals(terms, s + 1):
            if f(ground ^ n):
                return ground ^ n
            count += 1
            assert count <= s
    return None


@dataclass
class Obstruction(Exception):
    free: int
    high: int
    cause: str


class _Restart(Exception):
    pass


def recognize(f, ground, r, s, count=None):
    """Return exact factors or raise Obstruction on an explicit minor.

    f is queried only on subsets of ground. Its enclosing controller pins
    are applied by the caller and are absent from the local certificate.
    """
    assert r >= 1
    if not f(ground):
        return ((),)
    if f(0):
        return ()

    def record(event):
        if count is not None:
            count[event] = count.get(event, 0) + 1

    def obstruction(free, at_word, cause):
        record(cause)
        assert free and not free & ~ground and free.bit_count() <= 4 * r**2
        raise Obstruction(free, at_word & ~free, cause)

    p = shrink(ground, f)
    outside = ground ^ p
    groups = {i: 0 for i in bits(p)}  # reference block -> witness

    def merge(children, repairs, reason):
        c = union(children)
        witness = union(groups.pop(d) for d in children) | repairs
        assert witness.bit_count() <= 2 * r * (c.bit_count() - 1)
        if c.bit_count() > r:
            obstruction(c | witness, p, reason + "-oversize")
        groups[c] = witness
        record(reason)
        raise _Restart

    def long_repair(c, loss, exterior):
        data = p ^ loss
        x = shrink(exterior, lambda z: f(data | z))
        assert x.bit_count() > r
        if x.bit_count() <= r * loss.bit_count():
            obstruction(c | groups[c] | x, p, "long-in-block")
        for i in bits(loss):
            new = shrink(x, lambda z: f(data | i | z))
            drop = x ^ new
            if drop.bit_count() > r:
                selected = sum(tuple(bits(drop))[:r + 1])
                obstruction(i | selected, data | x, "long-single-step")
            data |= i
            x = new
        raise AssertionError("Restoration must have a large step")

    def attempt():
        used = {}
        locations = {}
        factors = {}
        for c in groups:
            rows = []
            used[c] = 0
            for loss in subsets(c):
                fixed = p ^ loss
                for x in short_sets(outside, r):
                    if not f(fixed | x):
                        continue
                    if any(f(fixed | (x ^ i)) for i in bits(x)):
                        continue
                    for i in bits(x):
                        if i in locations and locations[i][0] != c:
                            other, y = locations[i]
                            merge([c, other], x | y, "shared")
                        locations[i] = c, x
                    used[c] |= x
                    rows.append((c ^ loss) | x)
            minimal = []
            for a in sorted(set(rows), key=lambda z: (z.bit_count(), z)):
                if any(not u & ~a for u in minimal):
                    continue
                if a.bit_count() > r:
                    obstruction(c | groups[c] | (a & outside), p, "wide-term")
                minimal.append(a)
            factors[c] = tuple(minimal)

        g = tuple(factors.values())
        witness = discrepancy(f, ground, g, s)
        if witness is None:
            return g
        fails = p & ~witness
        x = witness & outside
        if f(witness):
            assert not value(g, witness)
            c = next(c for c in groups if not value((factors[c],), witness))
            long_repair(c, fails & c, x)
        assert value(g, witness)

        while True:
            word = (p ^ fails) | x
            move = next((i for i in bits(fails) if not f(word | i)), None)
            if move is not None:
                fails ^= move
                continue
            move = next((i for i in bits(x) if value(g, word ^ i)), None)
            if move is not None:
                x ^= move
                continue
            active = [(c, c & fails, x & used[c]) for c in groups if fails & c]
            undo = next(((b, y) for _, b, y in active
                         if not f((word | b) ^ y)), None)
            if undo is None:
                break
            b, y = undo
            fails ^= b
            x ^= y

        assert len(active) >= 2 and all(y for _, _, y in active)
        assert x == union(y for _, _, y in active)
        if len(active) <= r:
            children = [c for c, _, _ in active]
            if union(children).bit_count() > r:
                # Every loss is part of the OR test. Add only the old
                # witnesses needed to force more than r reference names.
                roles = fails
                witnesses = x
                for c in children:
                    if roles.bit_count() > r:
                        break
                    roles |= c
                    witnesses |= groups[c]
                assert roles.bit_count() > r
                obstruction(roles | witnesses, p, "joint-oversize")
            merge(children, x, "joint")
        b0 = next(bits(active[0][1]))
        free = b0
        for c, loss, y in active[1:r + 1]:
            for a in bits(y):
                if f((p ^ loss) | (x ^ a)):
                    long_repair(c, loss, x ^ a)
            free |= loss | y
        obstruction(free, word, "many-groups")

    while True:
        try:
            return attempt()
        except _Restart:
            continue


def discover(f, ground, r, s, k, count=None, audit=None):
    """Find one common address and exact factors, or return None."""
    assert s >= 1 and r >= 1 and k >= 0
    seen = set()

    pending = [0]
    while pending:
        controllers = pending.pop()
        if controllers in seen:
            continue
        seen.add(controllers)
        if count is not None:
            count["visits"] = count.get("visits", 0) + 1
        tables = {}
        for setting in subsets(controllers):
            try:
                tables[setting] = recognize(
                    lambda word: f(word | setting), ground ^ controllers, r, s, count)
            except Obstruction as ob:
                if audit is not None:
                    audit(ob.free, setting | ob.high, ob.cause)
                if controllers.bit_count() < k:
                    pending.extend(controllers | i for i in reversed(tuple(bits(ob.free))))
                break
        else:
            return controllers, tables
    return None


def ceil_log(x):
    y = Fraction(x)
    assert y >= 1
    return ((y.numerator - 1) // y.denominator).bit_length()


def high_budget(m, r):
    """Upper bound on high replies for m unsatisfied clauses of one factor."""
    assert r > 0 and m >= 0
    b = 0
    while m:
        m -= (m + r - 1) // r
        b += 1
    return b


def cutoff(b, epsilon):
    """First T for which fewer than b highs in T fair trials are rare."""
    eps = Fraction(epsilon)
    assert 0 < eps < 1
    if b == 0:
        return 0
    upper = 3 * (b + ceil_log(1 / eps))
    for t in range(b, upper + 1):
        bad = sum(comb(t, j) for j in range(b))
        if bad * eps.denominator <= (1 << t) * eps.numerator:
            return t
    raise AssertionError("The fair-coin bound guarantees a cutoff")


def compile_tree(result, r, s, epsilon):
    """Produce an ordinary tree. A cutoff may miss a yes, never accept a no."""
    controllers, tables = result
    eps = Fraction(epsilon)
    assert 0 < eps < 1 and r > 0 and s > 0
    e = ceil_log(1 / eps)

    def section(factors):
        if any(not rows for rows in factors):
            return 0
        required = union(rows[0] for rows in factors if len(rows) == 1)
        if required.bit_count() >= e:
            return 0
        negatives = [transversals(rows, s + 1) for rows in factors if len(rows) > 1]
        assert all(0 < len(ns) <= s for ns in negatives)
        b = sum(high_budget(len(ns), r) for ns in negatives)
        assert (1 << b) <= s ** (2 * r)
        t = cutoff(b, eps)

        # Postorder construction on an explicit stack. The low child of
        # a long clause may have thousands of tests even when r is one.
        pending = [(0, [], t)]
        ready = []
        while pending:
            task = pending.pop()
            if isinstance(task, int):
                high = ready.pop()
                low = ready.pop()
                ready.append((task, low, high))
                continue
            j, remaining, left = task
            # Clauses not hit by a high, with known lows removed.
            while not remaining and j < len(negatives):
                remaining = negatives[j]
                j += 1
            if not remaining:
                ready.append(1)
                continue
            if not left or 0 in remaining:
                ready.append(0)
                continue
            weights = {}
            for clause in remaining:
                for i in bits(clause):
                    weights[i] = weights.get(i, 0) + 1
            i = max(weights, key=lambda a: (weights[a], -a))
            assert r * weights[i] >= len(remaining)
            pending.append(i)
            pending.append((j, [a for a in remaining if not a & i], left - 1))
            pending.append((j, [a & ~i for a in remaining], left - 1))

        out, = ready
        for i in reversed(tuple(bits(required))):
            out = (i, 0, out)
        return out

    # A successful discovery has materialized all 2^k entries.
    pieces = {setting: section(rows) for setting, rows in tables.items()}
    for i in reversed(tuple(bits(controllers))):
        pieces = {setting: (i, left, pieces[setting | i])
                  for setting, left in pieces.items() if not setting & i}
    return pieces[0]


def learn(n, r, s, k, epsilon, oracle):
    """Return None if there is no valid common set of at most k controls."""
    if n < 0 or k < 0 or s < 1 or r < 1 or not 0 < epsilon < 1:
        raise ValueError("Invalid dimensions, width, leaf bound or error")
    mask = (1 << n) - 1
    r = min(r, max(1, n))
    result = discover(oracle, mask, r, s, min(k, n))
    if result is None:
        return None
    return compile_tree(result, r, s, epsilon)


def predict(tree, x):
    seen = 0
    while isinstance(tree, tuple):
        i, left, right = tree
        assert not (i & seen)
        seen |= i
        tree = right if x & i else left
    return tree
