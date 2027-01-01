"""Finite checks for the paper’s hierarchy, pivotal pairs and exact examples. Use Python 3.10 or later with assertions."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, prod


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            return
        part = (part - 1) & mask


def prime_pairs(table):
    """Derive both lists from all labels, independently of any tree."""
    full = len(table) - 1
    pos = [x for x, y in enumerate(table)
           if y and all(not table[x ^ i] for i in bits(x))]
    neg = [full ^ x for x, y in enumerate(table)
           if not y and all(table[x ^ i] for i in bits(full ^ x))]
    return [(p, n) for p in pos for n in neg if (p & n).bit_count() == 1]


def stops(tree, p, n, address=1, outside=0):
    """Walk a pair subcube. Address integers count literal copies."""
    j, lo, hi = tree
    if j == p & n:
        yield address, outside
        return
    outside += not (j & (p | n))
    if not j & p:
        yield from stops(lo, p, n, 2 * address, outside)
    if not j & n:
        yield from stops(hi, p, n, 2 * address + 1, outside)


def verify(tree, n, target, depth):
    """For an increasing target, both extremes certify every leaf."""
    full = (1 << n) - 1
    counts, signed = [0] * n, [0] * n
    path = []

    def visit(node, ones, zeros, d):
        if isinstance(node, int):
            assert target(ones) == node == target(full ^ zeros)
            if node:
                # Numerators of the differences of conditional means.
                weight = 1 << (depth - d + 1)
                for index, sign in path:
                    signed[index] += sign * weight
            return 1
        j, lo, hi = node
        assert d < depth and j.bit_count() == 1 and not j & (ones | zeros)
        index = j.bit_length() - 1
        counts[index] += 1
        path.append((index, -1))
        left = visit(lo, ones, zeros | j, d + 1)
        path[-1] = index, 1
        right = visit(hi, ones | j, zeros, d + 1)
        path.pop()
        return left + right

    leaves = visit(tree, 0, 0, 0)
    assert all(value > 0 for value in signed)
    return leaves, max(counts), signed


def tree_choices(table, ones=0, zeros=0, mode="all"):
    """Include irrelevant choices on nonconstant faces in exhaustive mode."""
    full = len(table) - 1
    if table[ones] == table[full ^ zeros]:
        yield int(table[ones])
        return
    free = list(bits(full ^ ones ^ zeros))
    if mode == "adaptive":
        free = [free[(3 * ones.bit_count() + zeros.bit_count()) % len(free)]]
    for j in free:
        for lo in tree_choices(table, ones, zeros | j, mode):
            for hi in tree_choices(table, ones | j, zeros, mode):
                yield j, lo, hi


def check_small():
    """Compare subcube walks to explicit input routing, including constants."""
    targets = pairs = 0
    for n in range(5):
        words = range(1 << n)
        full = len(words) - 1
        for values in product((0, 1), repeat=len(words)):
            if any(values[x] and not values[x | i] for x in words for i in bits(full ^ x)):
                continue
            targets += 1
            tree = next(tree_choices(values, mode="adaptive"))
            covered = set()
            for p, z in prime_pairs(values):
                pairs += 1
                j = p & z
                reached = set()
                for x in words:
                    if (x | j) & p != p or (x & ~j) & z:
                        continue
                    covered.add((x, j))
                    path, address, node = 0, 1, tree
                    while node[0] != j:
                        i, lo, hi = node
                        path |= i
                        address = 2 * address + bool(x & i)
                        node = hi if x & i else lo
                    reached.add((address, (path & ~(p | z)).bit_count()))
                assert reached == set(stops(tree, p, z))
            assert covered == {(x, j) for x in words for j in bits(full)
                               if values[x] != values[x ^ j]}
    assert targets == 199
    print(f"Small cubes  {targets} increasing targets, {pairs} pair walks matched literal routing")


def check_ranks():
    totals = Counter()
    for k, w in [(2, 2), (4, 2), (4, 3), (5, 3)]:
        blocks = [((1 << w) - 1) << (w * i) for i in range(k)]
        table = [any(x & g == g for g in blocks) for x in range(1 << (k * w))]
        pairs = prime_pairs(table)
        assert len(pairs) == k * w**k
        modes = ["all"] if k == w == 2 else ["sequential", "adaptive"]
        for mode in modes:
            trees = [sequential(blocks)] if mode == "sequential" else tree_choices(table, mode=mode)
            for tree in trees:
                totals[mode] += 1
                _, read, _ = verify(tree, k * w, table.__getitem__, k * w)
                if mode == "sequential":
                    assert read == w ** (k - 1)
                incidence = Counter()
                b = 0
                for p, n in pairs:
                    for address, out in stops(tree, p, n):
                        incidence[address] += 1
                        b = max(b, out)
                assert b == (k - 1) * (w - 1)
                assert incidence.total() * w >= (w * (w + 1) // 2)**k
                marked = set()
                for ranks in product(range(1, w + 1), repeat=k):
                    node, address = tree, 1
                    seen = [0] * k
                    while True:
                        bit, lo, hi = node
                        block = (bit.bit_length() - 1) // w
                        seen[block] += 1
                        if all(a >= r for a, r in zip(seen, ranks)):
                            break
                        answer = seen[block] < ranks[block]
                        node = hi if answer else lo
                        address = 2 * address + answer
                    assert address not in marked
                    marked.add(address)
                    assert incidence[address] == prod(
                        w - r + 1 for i, r in enumerate(ranks) if i != block)
                    totals["vectors"] += 1
                totals["pairs"] += len(pairs)
    larger = totals['sequential'] + totals['adaptive']
    print(f"Ranks  {totals['all']} exhaustive trees + {larger} larger trees,"
          f" {totals['pairs']} pair walks, {totals['vectors']} rank vectors")


def check_filters():
    # Four two-bit blocks and one independent bit in the other branch.
    groups = [3, 12, 48, 192]
    core = [any(x & g == g for g in groups) for x in range(256)]
    words = range(1 << 11)
    table = [int([False, core[x & 255], bool(x & 1024), True][(x >> 8) & 3])
             for x in words]
    full = len(words) - 1
    ones = {i: sum(1 << x for x in words if x & i) for i in bits(full)}
    masks = checks = 0
    for j in bits(full):
        pivotal = sum(1 << x for x in words if table[x] != table[x ^ j])
        for size in range(4):
            for pins in combinations(bits(full ^ j), size):
                untouched = [g for g in groups if not g & (sum(pins) | j)]
                if len(untouched) < 2:
                    continue
                for pattern in subsets(sum(pins)):
                    event = pivotal
                    for i in pins:
                        event &= ones[i] if i & pattern else ~ones[i]
                    if not event:
                        continue
                    masks += 1
                    for i in bits(sum(untouched)):
                        high = (event & ones[i]).bit_count()
                        low = event.bit_count() - high
                        assert 4 * min(low, high) >= event.bit_count()
                        checks += 1

    @cache
    def mistakes(words_left, budget):
        positives = sum(core[x] for x in words_left)
        best = min(positives, len(words_left) - positives)
        if budget:
            for g in groups:
                if len({x & g for x in words_left}) == 1:
                    continue
                best = min(best, sum(
                    mistakes(tuple(x for x in words_left if x & g == p), budget - 1)
                    for p in subsets(g)))
        return best

    assert mistakes(tuple(range(256)), 2) == 63
    print(f"Filters  {masks} nonempty events, {checks} side checks,"
          " optimal two-block error 63/256")


def sequential(blocks):
    if not blocks:
        return 0
    group = blocks[0]
    if not group:
        return 1
    j = group & -group
    return j, sequential(blocks[1:]), sequential([group ^ j] + blocks[1:])


def address_tree(selectors, children, prune=False):
    def build(free, pattern):
        delta = 2 * pattern.bit_count() - selectors.bit_count()
        if not free:
            return children[pattern] if delta == 0 else int(delta > 0)
        if prune and (delta > 0 or delta + 2 * free.bit_count() < 0):
            return int(delta > 0)
        j = free & -free
        return j, build(free ^ j, pattern), build(free ^ j, pattern | j)
    return build(selectors, 0)


def check_hierarchy(t):
    # The actual parameter t = 4 for w = 2, plus two smaller trees.
    n = 2
    anchors = []

    def build(level):
        nonlocal n
        if level == 0:
            anchors.append(1 << n)
            blocks = [3 << (n + i) for i in range(0, 8, 2)]
            n += 8
            return sequential(blocks), lambda x: any(x & g == g for g in blocks)
        selectors = 15 << n
        n += 4
        children = {p: build(level - 1) for p in subsets(selectors) if p.bit_count() == 2}

        def target(x):
            p = x & selectors
            if p.bit_count() == 2:
                return children[p][1](x)
            return p.bit_count() > 2

        return address_tree(selectors, {p: c[0] for p, c in children.items()}), target

    g, core = build(0)
    h, hierarchy = build(t)
    tree = (1, (2, 0, h), (2, g, 1))

    def target(x):
        if x & 1:
            return bool(x & 2) or core(x)
        return bool(x & 2) and hierarchy(x)

    depth = 2 + 4 * t + 8
    size, read, signed = verify(tree, n, target, depth)
    m, addresses = 6**t, (6**t - 1) // 5
    assert n == 2 + 8 * (m + 1) + 4 * addresses
    assert size == 2 + 31 * (m + 1) + 10 * addresses
    assert read == 8 and len(anchors) == m + 1
    for i in anchors[1:]:
        assert signed[i.bit_length() - 1] * 2 ** (4 * t + 3) * 4**3 == 3**3 * 2**depth
    print(f"Addresses  t={t}, {n} relevant bits, {size} leaves, read {read}")


def check_converse(d):
    selectors = (1 << d) - 1
    m = comb(d, d // 2)
    n = d + 2 * m - 1
    data = [((1 << m) - 1) << d] + [1 << (d + m + i) for i in range(m - 1)]
    patterns = [p for p in subsets(selectors) if p.bit_count() == d // 2]
    groups = dict(zip(patterns, data))
    tree = address_tree(selectors, {p: sequential([g]) for p, g in groups.items()}, True)

    def target(x):
        p = x & selectors
        if p in groups:
            return x & groups[p] == groups[p]
        return p.bit_count() > d // 2

    size, _, _ = verify(tree, n, target, d + m)
    assert size == 2 * comb(d, d // 2 + 1) + 3 * m - 1
    pairs = prime_pairs([target(x) for x in range(1 << n)])
    walks = [list(stops(tree, p, z)) for p, z in pairs]
    assert max(map(len, walks)) == 2
    assert max(out for walk in walks for _, out in walk) == 1
    print(f"Converse  d={d}, {size} leaves, {len(pairs)} pairs, q=2, b=1")


def check_resampling():
    m, u, z = 4, 1, 2
    xs = 60
    n = 6

    def gate(left, right):
        nonlocal n
        n += 2
        return 1 << (n - 2), 1 << (n - 1), left, right

    gates = gate(z, gate(gate(4, 8), gate(16, 32)))

    def evaluate(g, x):
        if isinstance(g, int):
            return bool(x & g)
        a, b, left, right = g
        if x & a:
            return bool(x & b) or evaluate(left, x)
        return bool(x & b) and evaluate(right, x)

    def fixed(g, x):
        if isinstance(g, int):
            return int(bool(x & g))
        a, b, left, right = g
        return a, (b, 0, fixed(right, x)), (b, fixed(left, x), 1)

    def data(free, x):
        if not free:
            return z, fixed(gates, x), fixed(gates, x | z)
        j = free & -free
        return j, data(free ^ j, x), data(free ^ j, x | j)

    tree = u, 0, data(xs, 0)
    words = range(1 << n)
    table = [bool(x & u) and evaluate(gates, x) for x in words]
    size, read, _ = verify(tree, n, table.__getitem__, n)
    assert size == 1 + (3 * m + 1) * (1 << (m + 1)) and read == 4 << m
    pairs = prime_pairs(table)
    assert max(((p | q) & (xs | z)).bit_count() for p, q in pairs) == 2
    assert [(p, q) for p, q in pairs if p & q == z] == [(u | gates[0] | z, gates[1] | z)]
    pivots = [x for x in words if table[x] != table[x ^ z]]
    assert len(pivots) * 8 == len(words)
    assert set(Counter(x & xs for x in pivots).values()) == {len(pivots) >> m}
    assert set(Counter(x & ~(xs | u) for x in pivots).values()) == {1 << m}
    earlier = u
    for j in bits(xs):
        counts = Counter(x & earlier for x in words if table[x] != table[x ^ j])
        for assignment in subsets(earlier ^ u):
            assert counts[assignment | u] * 4 * m**2 == 1 << (n - earlier.bit_count())
        earlier |= j
    print(f"Resampling  {len(words)} words, {len(pairs)} pairs,"
          f" {len(pivots)} pivotal words, {1 << m} successful resamplings per exterior")


def check_forgetting():
    x, y, a, z, u, v, w = bits(127)
    groups = [x | y | a, z | u, v | w]
    table = [any(t & g == g for g in groups) for t in range(128)]
    pairs = prime_pairs(table)

    def common(j, zeros):
        edges = [t for t in range(128) if not t & zeros and any(
            p & q == j and (t | j) & p == p and not (t & ~j) & q for p, q in pairs)]
        assert edges == [t for t in range(128) if not t & zeros and table[t] != table[t ^ j]]
        return tuple(sum(i for i in bits(127) if all(bool(t & i) == b for t in edges))
                     for b in [0, 1])

    assert common(x, 0) == (0, y | a)
    assert common(z, x) == (x, u)
    for forgotten_face_zeros in [x | z, x | z | a]:
        labels = [table[t] for t in range(128) if t & u and not t & forgotten_face_zeros]
        assert set(labels) == {False, True}
        assert all(table[t] == (t & (v | w) == v | w) for t in range(128)
                   if t & u and not t & forgotten_face_zeros)
    print("Forgetting  both common patterns and both nonconstant continuations")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_small()
    check_ranks()
    check_filters()
    for depth in [1, 2, 4]:
        check_hierarchy(depth)
    for width in [2, 4]:
        check_converse(width)
    check_resampling()
    check_forgetting()
