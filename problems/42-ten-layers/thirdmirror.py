"""Actions of reflection on minimum three-layer images."""
from collections import Counter
from itertools import permutations
from pathlib import Path

from check import parse_rows
from projections import dual, matchings, require
from suffix import outputs
from third import block_image

HERE = Path(__file__).resolve().parent


def move(x, p):
    return sum(((x >> i) & 1) << j for i, j in enumerate(p))


def dual_word(x, n):
    return int(f"{x:0{n}b}"[::-1], 2) ^ ((1 << n)-1)


def actions(n):
    """All permutations, with and without complementation, on one factor."""
    X = sorted(block_image(n))
    mask = (1 << n)-1
    aut = []
    anti = []
    for p in permutations(range(n)):
        if all(move(x, p) in X for x in X):
            aut.append(p)
        if (all(j != i and p[j] == i for i, j in enumerate(p))
                and all((move(x, p) ^ mask) in X for x in X)):
            anti.append(p)
    unseen = set(anti)
    orbit_sizes = []
    while unseen:
        p = min(unseen)
        def conjugate(q):
            return tuple(q[p[q.index(i)]] for i in range(n))
        orbit = {conjugate(q) for q in aut}
        require(orbit <= unseen, "action not closed")
        unseen -= orbit
        fixed = sum((move(x, p) ^ mask) == x for x in X)
        orbit_sizes.append((len(orbit), fixed))
    return len(aut), sorted(orbit_sizes)


def census6(n):
    """One bit for each possible binary output. Try all three matchings."""
    top = (1 << n)-1
    universe = (1 << (1 << n))-1
    rows = list(matchings(range(n)))
    table = [(1 << x, 1 << dual_word(x, n)) for x in range(1 << n)]
    pattern = {(i, j): (sum(1 << x for x in range(1 << n)
                            if x >> i & 1 and not x >> j & 1),
                        (1 << j)-(1 << i)) for i in range(n) for j in range(i+1, n)}
    rules = [tuple(pattern[e] for e in row) for row in rows]

    def step(X, ruleset):
        for mask, delta in ruleset:
            active = X & mask
            X = (X ^ active) | (active << delta)
        return X

    mirror = [dual((m,), n) == (m,) for m in rows]
    want = len(block_image(n))
    counts = Counter()
    images = set()
    for i, a in enumerate(rules):
        left = step(universe, a)
        for j, b in enumerate(rules):
            middle = step(left, b)
            for k, c in enumerate(rules):
                final = step(middle, c)
                if n == 4:
                    direct = outputs(n, (rows[i], rows[j], rows[k]))
                    require(final == sum(1 << x for x in direct), "bad bit-set update")
                if final.bit_count() != want:
                    continue
                if any(bool(final & u) != bool(final & v) for u, v in table):
                    continue
                fixed = sum(u == v and bool(final & u) for u, v in table)
                images.add(final)
                counts[fixed, mirror[k]] += 1
    if n == 6:
        predicted = set()
        for pairs in (((1, 2), (3, 4)), ((1, 3), (2, 4)), ((1, 4), (2, 3))):
            words = {0, 63}
            for x in range(32, 63, 2):
                if all((x >> i & 1) <= (x >> j & 1) for i, j in pairs):
                    words.add(x)
            predicted.add(sum(1 << x for x in words))
        require(images == predicted, "six-wire labeled images")
    print("Three layers", n, len(rows)**3, "invariant minima", counts, len(images),
          flush=True)
    return len(rows)**3, counts, len(images)


def canonical(rows):
    return tuple(tuple(sorted(row)) for row in parse_rows(rows, 18, 3))


def examples():
    table = {}
    for line in (HERE/"networks/Invariant1100.txt").read_text().splitlines():
        label, *rows = line.split("|")
        k = int(label)
        require(k not in table, "duplicate image")
        table[k] = canonical(rows)
        reordered = [" ".join(reversed(row.split())) for row in rows]
        require(table[k] == canonical(reordered), "gate order changed the layer")
    return table


def check_examples():
    reps = examples()
    require(set(reps) == {2, 4, 6, 12}, "missing orbit")
    for expected, prefix in reps.items():
        X = outputs(18, prefix)
        require(len(X) == 1100, "wrong image size")
        Y = {x: dual_word(x, 18) for x in X}
        require(set(Y.values()) == X, "not invariant")
        require(sum(x == y for x, y in Y.items()) == expected, "fixed-word count")
        require((dual(prefix, 18) == prefix) == (expected in (2, 4)), "diagram symmetry")
        require((dual(prefix[-1:], 18) == prefix[-1:]) == (expected in (2, 4)),
                "third layer symmetry")
    print("All four 1100-word images checked.", flush=True)


def audit():
    for n, expect in ((4, (1, [(1, 1)])), (6, (2, [(1, 1), (1, 3)])),
                      (8, (6, [(1, 4), (3, 2)]))):
        require(actions(n) == expect, "order actions")
    require(census6(4) == (1000, {(1, True): 9}, 1), "control count")
    count, totals, size = census6(6)
    require(count == 438976 and size == 3 and
            totals == {(1, True): 40, (3, False): 50}, "six-wire census")
    check_examples()


if __name__ == "__main__":
    audit()
