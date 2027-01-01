"""Independent finite checks for batches.py. Run with python3 -B check_batches.py."""

from fractions import Fraction
from itertools import islice, product

from batches import (allowed_bits, best_batch, discrepancy_words, learn_average,
                     learn_exact, pivots, _sample_label)


def tables(n):
    if not n:
        return [(0,), (1,)]
    smaller = tables(n - 1)
    return [lo + hi for lo, hi in product(smaller, repeat=2)
            if all(a <= b for a, b in zip(lo, hi))]


def positions(n):
    return [1 << i for i in range(n)]


def prime(n, f, sign, row):
    x = row if sign else (1 << n) - 1 - row
    return f(x) == sign and all(f(x ^ j) != sign for j in positions(n) if j & row)


def faces(n, tree):
    """Check fresh tests and count actual copies, including equal subtrees."""
    stack, nodes = [(tree, 0, 0)], set()
    while stack:
        node, zeros, ones = stack.pop()
        if type(node) is int:
            yield zeros, ones, node
        else:
            assert type(node) is tuple and id(node) not in nodes
            nodes.add(id(node))
            j, lo, hi = node
            assert 0 < j < 1 << n and j.bit_count() == 1
            assert not j & (zeros | ones)
            stack.extend(((lo, zeros | j, ones), (hi, zeros, ones | j)))


def predict(tree, x):
    while type(tree) is tuple:
        j, lo, hi = tree
        tree = hi if x & j else lo
    return tree


def test_learner(n, f, s, r, *, exact, epsilon=Fraction(1, 4), depth=None):
    full = (1 << n) - 1
    requests = set()

    def oracle(x):
        assert 0 <= x <= full and x not in requests
        requests.add(x)
        return f(x)

    if exact:
        D = n if depth is None else depth
        b = min(r - 1, max(0, D - 1))
        result = learn_exact(n, oracle, D=D, b=b)
        a = max(1, min(D, b + 1))
        height = 2 * a * (4 * D // a + 1)
        assert not result.marked_mass
    else:
        result = learn_average(n, oracle, s=s, q=r, epsilon=epsilon)
        a = 0
        while 2 ** a < 4 * min(s, r):
            a += 1
        height = 0
        while 2 ** (height // 2) * epsilon < 4 * s * s:
            height += 2 * a
        assert result.marked_mass <= epsilon / 4

    assert result.queries == len(requests) <= (n + 1) * len(result.primes)
    assert len(set(result.primes)) == len(result.primes) <= s
    assert all(prime(n, f, sign, row) for sign, row in result.primes)
    leaves = list(faces(n, result.tree))
    assert len(leaves) == result.leaves
    assert max((z | o).bit_count() for z, o, _ in leaves) == result.depth
    assert result.depth <= min(n, height)
    for zeros, ones, y in leaves:
        assert y in (0, 1)
        if exact:
            assert f(ones) == y == f(full ^ zeros)
    if n <= 10:
        # On these small examples even the approximation is exact.
        assert all(predict(result.tree, x) == f(x) for x in range(full + 1))
    return result


def cost(pairs, weighted, zeros=0, ones=0):
    total = 0
    for p, n in pairs:
        if not (p & zeros or n & ones):
            width = ((p | n) & ~(zeros | ones)).bit_count()
            total += (1 << width) if weighted else 1
    return total


def all_scores(pairs, weighted, remaining, depth, zeros=0, ones=0):
    """Enumerate every plan up to two questions deep, including early stops."""
    yield cost(pairs, weighted, zeros, ones)
    if depth:
        for j in remaining:
            others = remaining - {j}
            low = all_scores(pairs, weighted, others, depth - 1, zeros | j, ones)
            high = all_scores(pairs, weighted, others, depth - 1, zeros, ones | j)
            for left, right in product(low, high):
                yield max(left, right) if weighted else (left + right) * Fraction(1, 2)


def test_batches(n, pairs):
    checked = 0
    for weighted, delta in product((False, True), (0, Fraction(1, 2), Fraction(3, 4))):
        initial = cost(pairs, weighted)
        allowed = set()
        for bit in positions(n):
            relevant = [(p, m) for p, m in pairs if (p | m) & bit]
            if relevant and cost(relevant, weighted) >= delta * initial:
                allowed.add(bit)
        for depth in (0, 1, 2):
            plan = best_batch(pairs, depth, weighted=weighted, delta=delta)
            assert plan.initial == initial and plan.allowed == sum(allowed)
            score = 0
            for zeros, ones, residual in faces(n, plan.tree):
                pins = zeros | ones
                assert not pins & ~plan.allowed and pins.bit_count() <= depth
                assert residual == cost(pairs, weighted, zeros, ones)
                if weighted:
                    score = max(score, residual)
                else:
                    score += Fraction(residual, 1 << pins.bit_count())
            assert score == plan.score == min(all_scores(pairs, weighted, allowed, depth))
            checked += 1
    return checked


def small():
    targets = words = plans = 0
    for n in range(5):
        full = (1 << n) - 1
        for table in tables(n):
            f = table.__getitem__
            for exact in (False, True):
                test_learner(n, f, full + 1, max(1, (full + 1) // 2), exact=exact)
                words += len(table)
            rows = [(y, x) for y in (0, 1) for x in range(full + 1) if prime(n, f, y, x)]
            pairs = tuple((p, m) for y, p in rows if y for z, m in rows
                          if not z and p & m in positions(n))
            assert pairs == pivots(rows)
            assert pivots(rows, 1) == tuple((p, m) for p, m in pairs if p == m)
            plans += test_batches(n, pairs)
            targets += 1
    assert targets == 199
    print(f"{targets} increasing targets, both learners, {words} predictions, {plans} optima")


def examples():
    def gate(x):
        return int(bool(x & 8) and (x & 7).bit_count() >= 2)

    def chain(x):
        return int(bool(x & 1 or x & 2 and (x & 4 or x & 8 and
                                            (x & 16 or x & 32 and x & 64))))

    def blocks(x):
        return int(any(x & m == m for m in (3, 12, 48)))

    for n, f, s, r, depth in (
        (4, gate, 7, 2, 4),
        (7, chain, 8, 1, 7),
        (6, blocks, 15, 4, 6),
        (7, lambda x: x.bit_count() >= 4, 128, 64, 7),
        (10, lambda x: gate(x >> 6), 7, 2, 4),
    ):
        average, exact = (test_learner(n, f, s, r, exact=mode, depth=depth)
                          for mode in (False, True))
        if f is gate:
            pairs = pivots(average.primes)
            assert len(pairs) == 9
            a, b = best_batch(pairs, 1), best_batch(pairs, 1, weighted=True)
            assert (a.tree, a.score, b.tree, b.score) == ((8, 0, 6), 3, (1, 24, 32), 32)
            assert cost(pairs, True, ones=8) == 48
            assert cost(pairs, False, zeros=1) + cost(pairs, False, ones=1) == 8
            print("gate times majority, mean chooses mask 8, maximum chooses mask 1")
        if f is chain:
            a = best_batch(pivots(average.primes), 4, delta=Fraction(1, 64))
            b = best_batch(pivots(exact.primes), 2, weighted=True, delta=Fraction(1, 8))
            assert (a.initial, a.score, b.initial, b.score) == (16, Fraction(1, 4), 660, 140)
            assert (average.batches, exact.batches) == (2, 4)
            assert average.leaves == exact.leaves == 8
            print("7-bit chain, 2 mean batches, 4 maximum batches, 8 leaves each")
        if f is blocks:
            assert average.leaves == exact.leaves == 31

    # The pairs (3,1) and (5,1) coincide after pinning positions 2 and 4 high.
    test_batches(1, ((1, 1), (1, 1)))
    assert best_batch(((1, 1),), 10**6).tree == (1, 0, 0)

    for mode in (False, True):
        result = test_learner(25, bool, 26, 1, exact=mode, epsilon=Fraction(3, 4))
        # OR differs from the constant one only on the all-zero word.
        errors = 0
        for z, o, y in faces(25, result.tree):
            size = 1 << (25 - (z | o).bit_count())
            errors += (o == 0) if y else size - (o == 0)
        assert errors == (0 if mode else 1)
        assert result.marked_mass == (0 if mode else Fraction(1, 1 << 24))
        assert result.leaves == (26 if mode else 25)
    print("25-bit OR, 1 error in 2^25 for the mean, none for the maximum")

    def conjunction(x):
        return x == (1 << 96) - 1

    result = test_learner(96, conjunction, 97, 1, exact=False)
    assert result.tree == 0 and not result.marked_mass
    assert len(result.primes) == 4 and not pivots(result.primes, 59)
    assert len(pivots(result.primes)) == 3
    print("96-bit AND, empty short list, error 1 in 2^96, 4 cached primes")


def sparse():
    # OR of 128 singletons and one conjunction of 129 fresh bits, read once.
    prefix = (1 << 128) - 1
    suffix = ((1 << 129) - 1) << 128
    rows = [(1, j) for j in positions(128)] + [(1, suffix)]
    rows += [(0, prefix | j) for j in positions(257)[128:]]
    pairs = pivots(rows)
    assert len(pairs) == 129 ** 2
    plan = best_batch(pairs, 4, delta=Fraction(1, 64))
    assert plan.allowed == prefix
    assert plan.score == Fraction(125 * 129, 16)
    assert allowed_bits(pairs, weighted=True, delta=Fraction(1, 8)) == prefix | suffix
    print("257-bit list, 16641 pairs, 128 mean tests allowed, 257 weighted tests allowed")


def discrepancy():
    assert list(discrepancy_words(0, Fraction(1, 2))) == [0]
    assert list(discrepancy_words(21, Fraction(1, 2))) == [0, 1, 4, 5, 16, 17, 20, 21]
    # Start the actual large-field stream for the 96-bit example.
    large = discrepancy_words((1 << 96) - 1, Fraction(1, 512 * 97**2))
    assert list(islice(large, 4)) == [0, 1, 0, 1]
    tau = Fraction(3, 4)
    words = list(discrepancy_words(1023, tau))
    assert len(words) == 16 ** 2
    for mask in range(1, 1024):
        parity = sum((-1) ** (x & mask).bit_count() for x in words)
        assert abs(parity) <= 9 * 16

    def test_faces(histogram, pins):
        if len(histogram) == 1:
            assert abs(Fraction(histogram[0], len(words)) - Fraction(1, 1 << pins)) <= tau
            return 1
        lo, hi = histogram[::2], histogram[1::2]
        both = [a + b for a, b in zip(lo, hi)]
        return test_faces(lo, pins + 1) + test_faces(hi, pins + 1) + test_faces(both, pins)

    hist = [0] * 1024
    for word in words:
        hist[word] += 1
    assert test_faces(hist, 0) == 3 ** 10
    trace = []

    def lookup(x):
        trace.append(x)
        return x.bit_count() >= 4

    assert _sample_label(1, 2046, tau, lookup) == 1
    assert len(trace) == 21 * len(words)
    for i in range(10):
        bit = 2 << i
        block = trace[512 * i:512 * (i + 1)]
        assert all(x & 1 and not x & bit and y == x | bit
                   for x, y in zip(block[::2], block[1::2]))
    assert trace[-256:] == [1 | x << 1 for x in words]
    print("10-bit discrepancy sample, 256 words, 1023 parities, 59049 faces, 2560 edges")


if __name__ == "__main__":
    small()
    examples()
    sparse()
    discrepancy()
