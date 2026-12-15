"""One terminal layer, all first-pair pins, and the sharp exceptional cases."""
from collections import Counter, defaultdict
from math import comb
from itertools import product
from projections import apply, errors, masks, matchings, read, require, sorts


def restrict(n, seq, i, bit):
    """Delete an extremal input at any position, tracking and ordering the live labels."""
    live = iter(range(n-1))
    fixed = n if bit else -1
    labels = [fixed if j == i else next(live) for j in range(n)]
    result = []
    for row in seq:
        gates = []
        for a, b in row:
            u, v = sorted((labels[a], labels[b]))
            if 0 <= u and v < n-1:
                gates.append((u, v))
            labels[a], labels[b] = u, v
        result.append(tuple(sorted(gates)))
    return tuple(result)


def one(n, seq):
    """Give the unique active final matching, or None."""
    y = apply(seq, masks(n))
    edges = tuple((a, a+1) for a in range(n-1) if y[a] & ~y[a+1])
    if len(set(sum(edges, ()))) != 2*len(edges) or errors(apply([edges], y)):
        return None
    return edges


def tests(n, seq):
    return {(edge, bit): one(n-1, restrict(n, seq, edge[0], bit)) is not None
            for edge in seq[0] for bit in (0, 1)}


def part(order):
    """Move a reference sorter to the increasing list of indicated wires."""
    return tuple(tuple((order[a], order[b]) for a, b in row) for row in read(len(order)))


def groups(p):
    return (tuple(range(p-1))+(p+1,), (p,)+tuple(range(p+3, 2*p+2)), (p-1, p+2))


def example(p):
    """Construct an unbounded-depth sharpness example on 2p + 2 wires."""
    n = 2*p+2
    c, d, pair = groups(p)
    # Only the minimum and maximum of each power-of-two group are needed.
    prefix = []
    for k in range((p-1).bit_length()):
        row = [(order[i], order[i+(1 << k)]) for order in (c, d)
               for i in range(p) if not i >> k & 1]
        prefix.append(tuple(sorted(row+([pair] if not k else []))))
    extreme = {0, p, p+1, n-1}
    inside = part([i for i in range(n) if i not in extreme])
    outside = part([i for i in range(n) if i not in (p, p+1)])
    return (tuple(prefix) + (((0, p+2), (p-1, n-1)),) + inside +
            (((p-1, p), (p+1, p+2)), ((p, p+1),), ((0, p), (p+1, n-1))) + outside)


def anomalous(p):
    n = 2*p+2
    c, d, pair = groups(p)
    a = sum(1 << j for j in c)
    b = sum(1 << j for j in d)
    return {p: {b | sum(1 << j for j in pair)}, p+1: {a | (1 << j) for j in pair},
            p+2: {b}}


def verify(p):
    n = 2*p+2
    seq = example(p)
    _, _, pair = groups(p)
    expected = anomalous(p)
    require(sorts(n, seq+(((p-1, p), (p+1, p+2)), ((p, p+1),))),
            "two-step repair")
    signals = apply(seq, masks(n))
    bad = errors(signals)
    require(bad == sum(1 << x for values in expected.values() for x in values),
            "unexpected failure set")
    for k, words in expected.items():
        for x in words:
            y = sum(((a >> x) & 1) << j for j, a in enumerate(signals))
            correct = (1 << n)-(1 << k)
            require(n-x.bit_count() == k and y == correct ^ (3 << (k-1)),
                    "wrong exceptional pair")
    for t in range(3):
        flags = tests(n, seq)
        require(len(flags) == n and sum(flags.values()) == n-2+t, "test count")
        require({e for (e, b), ok in flags.items() if not ok} ==
                ({pair} if t < 2 else set()), "failed mark")
        if t == 1:
            require(flags[pair, 0] and not flags[pair, 1], "missing high test")
        require((one(n, seq) is not None) == (t == 2), "last layer verdict")
        if t < 2:
            seq += (((p+1, p+2),),) if t == 0 else (((p-1, p),),)
    print(f"{n} wires, {n-2}, {n-1}, {n} successful tests, "
          f"first prefix depth {len(seq)-2}.", flush=True)


def rewire(seq, order):
    labels = [order.index(i) for i in range(len(order))]
    answer = []
    for row in seq:
        gates = []
        for a, b in row:
            labels[a], labels[b] = sorted((labels[a], labels[b]))
            gates.append((labels[a], labels[b]))
        answer.append(tuple(sorted(gates)))
    return tuple(answer), labels


def labels_test():
    c, d, pair = groups(8)
    seq = example(8)+(((9, 10),),)
    renamed, labels = rewire(seq, c+pair+d)
    swapped = list(range(18))
    swapped[7], swapped[8] = swapped[8], swapped[7]
    require(labels == swapped and sum(tests(18, renamed).values()) == 17,
            "ordered groups")
    a, b = c[:2]
    middle = tuple(i for i in range(18) if i not in (a, b))
    marked, labels = rewire(seq, (a,)+middle+(b,))
    require(labels == list(range(18)), "marked prefix changed output order")
    require(sum(tests(18, marked).values()) == 17, "marked tests")
    y = apply(renamed, masks(18))
    for k, missed in ((8, comb(18, 8)-1), (9, 2)):
        wrong = ((1 << 18)-(1 << k)) ^ (1 << 7) ^ (1 << k)
        satisfy = (1 << (1 << 18))-1
        for j, col in enumerate(y):
            satisfy &= col if wrong >> j & 1 else ~col
        require(satisfy.bit_count() == missed, "nonidentity failure count")
    require(errors(y).bit_count() == comb(18, 8)+1, "other failures")
    require(errors(apply(marked+(((8, 9),),), masks(18))).bit_count() == 1,
            "one-error marked completion")


def partial_test():
    # Seven pairs are opposite homogeneous. On two remaining pairs
    # test all local assignments with a prescribed missing polarity.
    for missing in product((0, 1), repeat=2):
        left = defaultdict(set)
        for count in range(0, 15, 2):
            for x, y in product(range(16), repeat=2):
                a = count+4-x.bit_count()
                b = 14-count+4-y.bit_count()
                if a % 2 or abs(a-b) != 1:
                    continue
                if all(((x >> (2*i)) & 3) == 3*v or ((y >> (2*i)) & 3) == 3*v
                       for i, v in enumerate(missing)):
                    left[a, count, y].add(x)
        require(all(len(T) == 1 for T in left.values()), "multiple even opponents")
        expect = {8, 10} if sum(missing) == 1 else {8} if sum(missing) else {10}
        require({a for a, _, _ in left} == expect, "possible missed levels")


def controls():
    rows = list(matchings(range(4)))
    first = ((0, 1), (2, 3))
    count = Counter()
    for x, y in product(rows, repeat=2):
        seq = first, x, y
        verdict = any(sorts(4, seq+(r,)) for r in rows)
        checks = tests(4, seq)
        require(verdict == all(checks.values()) == (one(4, seq) is not None),
                "direct extension at four")
        for ((i, j), bit), ok in checks.items():
            for a in (i, j):
                fixed = restrict(4, seq, a, bit)
                exhaustive = any(sorts(3, fixed+(row,)) for row in matchings(range(3)))
                require(exhaustive == ok, "pin or mark mismatch")
        count[sum(checks.values())] += 1
    require(count[4] == 38 and count[3] > 0 and sum(count.values()) == 100,
            "four-wire controls")
    short = (((0, 1),),)
    require(one(3, short) is None and all(one(2, restrict(3, short, i, bit))
            is not None for i in range(3) for bit in (0, 1)), "odd counterexample")
    for n in (6, 8, 10, 12, 14, 16, 18):
        seq = read(n)[:-1]
        require(len(seq[0]) == n//2 and all(tests(n, seq).values()) and
                one(n, seq) is not None, "reference last layer")
    print("All 100 four-wire prefixes and all seven wider reference endings passed.",
          flush=True)


def audit():
    controls()
    partial_test()
    for p in (2, 4, 8):
        verify(p)
    labels_test()
    print("Partial pins and both choices of labels checked.", flush=True)


if __name__ == "__main__":
    audit()
