"""Independent finite checks for missing.py. Run with python3 -B check_missing.py."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import islice, permutations, product

import missing as learner


def coordinates(n):
    return tuple(1 << i for i in range(n))


def increasing(n):
    edges = [(x, x | bit) for x in range(1 << n) for bit in coordinates(n) if not x & bit]
    for f in product((0, 1), repeat=1 << n):
        if all(f[x] <= f[y] for x, y in edges):
            yield f


def comparison(f, bits):
    """Find an exact smallest witness directly from its truth-table rows."""
    @lru_cache(None)
    def visit(words):
        if all(f[x] == f[words[0]] for x in words):
            return 1, f[words[0]]
        options = []
        for bit in bits:
            low = tuple(x for x in words if not x & bit)
            high = tuple(x for x in words if x & bit)
            if low and high:
                a, t = visit(low)
                b, u = visit(high)
                options.append((a + b, (bit, t, u)))
        return min(options)
    return visit(tuple(range(len(f))))


def inspect(tree, bits):
    todo = [(tree, 0)]
    seen = set()
    occurrences = Counter()
    leaves = depth = 0
    while todo:
        t, pins = todo.pop()
        if isinstance(t, tuple):
            assert id(t) not in seen
            seen.add(id(t))
            bit, low, high = t
            assert type(bit) is int and bit in bits and not bit & pins
            occurrences[bit] += 1
            todo.extend(((low, pins | bit), (high, pins | bit)))
        else:
            assert type(t) is int and t in (0, 1)
            leaves += 1
            depth = max(depth, pins.bit_count())
    return leaves, depth, max(occurrences.values(), default=1)


def error(tree, f):
    mistakes = 0
    for x, label in enumerate(f):
        t = tree
        while isinstance(t, tuple):
            t = t[1 + bool(x & t[0])]
        mistakes += t != label
    return F(mistakes, len(f))


def primes(f, bits, D):
    full = len(f) - 1
    pos = [x for x in range(len(f)) if f[x] and
           all(not f[x - bit] for bit in bits if x & bit)]
    neg = [full - x for x in range(len(f)) if not f[x] and
           all(f[x + bit] for bit in bits if not x & bit)]
    groups = {p | q for p in pos for q in neg if (p & q).bit_count() == 1
              and max(p.bit_count(), q.bit_count()) <= 2 * D}
    return len(pos) + len(neg), groups | {0}


def public_run(f, bits, s, r, epsilon):
    calls = []

    def ask(x):
        assert type(x) is int and 0 <= x < len(f)
        calls.append(x)
        return f[x]

    n = len(bits)
    out = learner.learn(n, ask, s=s, r=r, epsilon=epsilon)
    leaves, depth, _ = inspect(out.tree, bits)
    count, groups = primes(f, bits, out.parameters.D)
    assert leaves == out.leaves <= s and depth <= out.parameters.D
    assert len(calls) == out.queries <= (n + 1) * count <= (n + 1) * s
    assert out.primes == count and out.groups == tuple(sorted(groups))
    assert error(out.tree, f) == out.empirical_error <= epsilon  # exact sampling here
    return out


def check_public():
    sizes = []
    calls = restrictions = 0
    for n in range(5):
        bits = coordinates(n)
        count = 0
        for f in increasing(n):
            s, t = comparison(f, bits)
            r = inspect(t, bits)[2]
            out = public_run(f, bits, s, r, F(1, 4))
            assert out.leaves == s and out.empirical_error == 0
            calls += out.queries
            restrictions += out.restrictions
            count += 1
        sizes.append(count)
    assert sizes == [2, 3, 6, 20, 168]
    print(f"{sum(sizes)} increasing targets on 0 to 4 bits, {calls} queries, "
          f"{restrictions} restrictions, all exact at minimum size")

    for width in (3, 4):
        mask = (1 << width) - 1
        n = 2 * width
        f = tuple(int(x & mask == mask or x >> width == mask) for x in range(1 << n))
        out = public_run(f, coordinates(n), 1 + width + width**2, width, F(1, 4))
        assert out.empirical_error == 0 and out.leaves == 1 + width + width**2
        assert out.restrictions == {3: 728, 4: 6480}[width] < 3**n
        print(f"two {width}-bit conjunctions, {out.queries} queries, "
              f"{out.restrictions} of {3**n} restrictions, {out.leaves} leaves")

    f = (0,) * 511 + (1,)
    out = public_run(f, coordinates(9), 10, 1, F(3, 4))
    assert out.parameters.D == 8 and out.restrictions == 3**9 - 2**9
    assert out.tree == 0 and out.empirical_error == F(1, 512)
    print("9-bit conjunction at depth 8, one leaf, error 1/512")


def optimum(bits, positive, s):
    """Slow reference DP using conditional fractions and every budget split."""
    @lru_cache(None)
    def best(pins, ones, budget):
        p = positive[pins, ones]
        cost = min(p, 1 - p)
        for bit in bits:
            if pins & bit:
                continue
            low, high = (pins | bit, ones), (pins | bit, ones | bit)
            if low in positive and high in positive:
                for a in range(1, budget):
                    cost = min(cost, (best(*low, a) + best(*high, budget - a)) / 2)
        return cost
    return min((best(0, 0, b), b) for b in range(1, s + 1))


def restricted(f, bits, D, m, tau, counts):
    """Exercise the proof with stricter parameters than the learner uses."""
    s, witness = comparison(f, bits)
    _, groups = primes(f, bits, D)

    @lru_cache(None)
    def words(face):
        mask, value = face
        return tuple(x for x in range(len(f)) if x & mask == value)

    @lru_cache(None)
    def influence(face, bit):
        xs = words(face)
        return F(sum(f[x] != f[x ^ bit] for x in xs), len(xs))

    # Directly try whole orders and answer patterns, without merging histories.
    root = (0, 0)
    dictionary = {root}
    threshold = 3 * tau / 4
    for group in groups:
        for order in permutations(bits, min(D, len(bits))):
            for x in range(len(f)):
                pins = outside = 0
                for bit in order:
                    if not group & bit:
                        outside += 1
                        if outside > m or influence((pins, x & pins), bit) < threshold:
                            break
                    pins |= bit
                    dictionary.add((pins, x & pins))

    cache = learner._Cache(len(bits), f.__getitem__, s)
    frozen, estimates = learner._dictionary(cache, D, m, tau, 10 * D)
    assert set(frozen) == groups and set(estimates) == dictionary
    counts["dictionaries"] += 1

    def child(face, bit, label):
        return face[0] | bit, face[1] | (label * bit)

    def poor(raw, bit):
        return all(((raw[0] | bit) & ~g).bit_count() > m for g in groups)

    @lru_cache(None)
    def reserve(t, raw):
        # Includes unresolved stops and half the expected poor pivotal count.
        if isinstance(t, int):
            return F(0)
        if raw[0].bit_count() == D:
            return F(1)
        bit = t[0]
        charge = influence(raw, bit) if poor(raw, bit) else 0
        return (charge + sum(reserve(t[1 + b], child(raw, bit, b)) for b in (0, 1))) / 2

    def potential(t, raw, kept):
        xs = words(kept)
        mismatches = sum(f[x] != f[(x & ~raw[0]) | raw[1]] for x in xs)
        return F(mismatches, len(xs)) + reserve(t, raw)

    def prune(t, raw, kept):
        assert kept in dictionary
        d = raw[0].bit_count()
        if isinstance(t, int) or d == D:
            if not isinstance(t, int):
                counts["stops"] += 1
                t = 0
            return F(sum(f[x] != t for x in words(kept)), len(words(kept)))
        bit = t[0]
        h, g = influence(raw, bit), influence(kept, bit)
        bad = poor(raw, bit)
        skip = bad or min(h, g) < tau
        children = [(t[1 + b], child(raw, bit, b), kept if skip else child(kept, bit, b))
                    for b in (0, 1)]
        before = potential(t, raw, kept)
        after = [potential(*c) for c in children]
        if skip:
            counts["poor" if bad else "weak"] += 1
            assert sum(after) <= 2 * before + min(h, g) - bad * h
            err = prune(*children[int(after[1] < after[0])])
        else:
            counts["retained after skip"] += raw != kept
            assert sum(after) == 2 * before
            err = sum(prune(*c) for c in children) / 2
        assert err <= before + (D - d) * tau / 2
        return err

    pruned = prune(witness, root, root)
    positive = {a: F(sum(f[x] for x in words(a)), len(words(a))) for a in dictionary}
    for budget in sorted({1, min(3, s), s}):
        t, leaves, cost = learner._optimize(len(f) - 1, estimates, budget)
        assert (cost, leaves) == optimum(bits, positive, budget)
        assert error(t, f) == cost
        if budget == s:
            assert cost <= pruned
        counts["budgets"] += 1


def check_restricted():
    counts = Counter()
    bits = coordinates(4)
    for f in increasing(4):
        for D, m, tau in ((4, 0, F(1, 3)), (3, 1, F(2, 3)), (1, 0, F(1, 4))):
            restricted(f, bits, D, m, tau, counts)
    assert all(counts[k] for k in ("poor", "weak", "retained after skip", "stops"))
    print("restricted settings,", ", ".join(f"{v} {k}" for k, v in sorted(counts.items())))

    # With one triple in the group, at most one pin of the other triple
    # can be in it. Query the outside ones first and at most one outside zero.
    f = tuple(int(x & 7 == 7 or x >> 3 == 7) for x in range(64))
    for m, expected in enumerate(((329, 7, 3), (665, 10, 1), (728, 13, 0))):
        cache = learner._Cache(6, f.__getitem__, 13)
        _, estimates = learner._dictionary(cache, 6, m, F(1, 5), 60)
        faces = {(mask, ones) for mask in range(64) for ones in range(64)
                 if ones & ~mask == 0 and any((mask & block).bit_count() <= m + 1 and
                                              (mask & ~ones & block).bit_count() <= 2
                                              for block in (7, 56))}
        assert faces == set(estimates)
        t, leaves, cost = learner._optimize(63, estimates, 13)
        assert cost == error(t, f)
        assert (len(faces), leaves, 64 * cost) == expected
    print("two triples with m = 0, 1, 2, respective errors 3/64, 1/64, 0")


def field_rows(k):
    """Independent 32-element calculation using powers of X modulo X^5+X^2+1."""
    powers = [1]
    for _ in range(30):
        p = powers[-1] << 1
        powers.append(p ^ 37 if p >= 32 else p)
    logs = {x: i for i, x in enumerate(powers)}
    assert len(logs) == 31
    for a in range(32):
        for b in range(32):
            if not a or not b:
                yield b & 1
            else:
                yield sum((powers[(logs[b] + i * logs[a]) % 31] & 1) << i for i in range(k))


def check_sampling():
    parities = 0
    for k in (9, 10, 11, 15):
        # Noncontiguous free bits, both zero and one pins, and the size tie k=10.
        free = sum(1 << i for i in range(1, k + 2) if i != 6)
        expected = list(range(1 << k) if k == 9 else field_rows(k))
        actual = list(learner._samples(free, 1, 1))
        assert actual == [1 | ((x & 31) << 1) | ((x & ~31) << 2) for x in expected]
        # Walsh transform of the multiplicities checks every nonempty parity.
        hist = Counter(expected)
        values = [hist[x] for x in range(1 << k)]
        for bit in coordinates(k):
            for x in range(1 << k):
                if not x & bit:
                    a, b = values[x], values[x | bit]
                    values[x], values[x | bit] = a + b, a - b
        assert values[0] == len(expected)
        assert max(map(abs, values[1:])) <= (k - 1) * 32
        parities += len(values) - 1

    # The genuine precision branch is streamed. Do not enumerate its whole multiset.
    free = (1 << 127) - 1
    assert list(islice(learner._samples(free, 0, 50), 6)) == [0, 1, 0, 1, 0, 1]
    # Check a nonzero multiplier at full precision using the linear recurrence
    # for the low bits of 1, X, X^2, ... modulo the degree-57 polynomial.
    assert learner._degree(127, 50) == 57
    modulus = learner._modulus(57)
    sequence = [1] + [0] * 56
    for i in range(127 - 57):
        sequence.append(sum(sequence[i + j] for j in range(57) if modulus & (1 << j)) % 2)
    assert learner._field_word(free, 0, modulus, 2, 1) == sum(
        bit << i for i, bit in enumerate(sequence))

    # This reduced-precision run mixes field and uniform samples at different
    # depths. A new positive prime appears after the initial group freeze.
    n = 11
    full = (1 << n) - 1
    bits = coordinates(n)
    cache = learner._Cache(n, lambda x: int(x >= 63), 12)
    groups, estimates = learner._dictionary(cache, 3, 0, F(1, 8), 1)
    assert 63 in cache.positive and full in cache.groups(3) and full not in groups
    assert estimates[0, 0].visible == full ^ 63
    positive = {}
    rows = {k: list(field_rows(k)) for k in (10, 11)}
    for (pins, ones), e in estimates.items():
        free = [bit for bit in bits if not bit & pins]
        k = len(free)
        if k < 10:
            xs = [x for x in range(1 << n) if x & pins == ones]
        else:
            xs = [ones + sum(bit for j, bit in enumerate(free) if x & (1 << j))
                  for x in rows[k]]
        p = F(sum(x >= 63 for x in xs), len(xs))
        assert F(e.positives, 1 << e.exponent) == p
        if k >= 10:
            visible = sum(bit for bit in free
                          if F(sum((x >= 63) != ((x ^ bit) >= 63) for x in xs), len(xs))
                          >= F(3, 32))
            assert e.visible == visible
        positive[pins, ones] = p
    for s in (1, 2, 3, 12):
        _, leaves, cost = learner._optimize(full, estimates, s)
        assert (cost, leaves) == optimum(bits, positive, s)
    print(f"{parities} parity checks, {len(positive)} mixed-sample restrictions, "
          "frozen groups preserved")


def check_boundaries():
    tiny = F(1, 1 << 240)
    p = learner.parameters(1024, 1, F(1, 4))
    assert p == learner.Parameters(16, 12, 17, F(1, 2048))
    assert learner.parameters(1024, 1, F(1, 4) - tiny).D == 17
    cache = learner._Cache(3, lambda x: int(x == 7), 4)
    assert learner._estimate(cache, (0, 0), F(1, 3), 10, True).visible == 7
    assert learner._estimate(cache, (0, 0), F(1, 3) + tiny, 10, True).visible == 0

    # A synthetic chain exercises expansion past the usual Python recursion limit.
    depth = 1200
    table = {}
    for i in range(depth):
        pins = (1 << i) - 1
        bit = 1 << i
        table[pins, pins] = {depth + 1 - i: learner._Choice(0, bit, 1, depth - i)}
        table[pins | bit, pins] = {1: learner._Choice(0, 0, 0, 0)}
    full = (1 << depth) - 1
    table[full, full] = {1: learner._Choice(0, 0, 1, 0)}
    t = learner._expand(table, depth + 1)
    assert learner.predict(t, full) == 1 and learner.predict(t, full >> 1) == 0
    assert inspect(t, coordinates(depth)) == (depth + 1, depth, 1)


if __name__ == "__main__":
    check_boundaries()
    check_public()
    check_restricted()
    check_sampling()
