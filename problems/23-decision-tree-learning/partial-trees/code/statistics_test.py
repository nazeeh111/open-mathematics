"""Independent rank optima and both methods of acquiring statistics."""
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json

from batch import learn, maps, observe, statistics
from by_rank import Limits, counted, from_table, predict, solve, training
from sampling import Words, biased_masks, check, project


def compare():
    """All three-bit partial truth tables, allowing both nonmonotone signs."""
    split = tuple(sum(1 << x for x in range(8) if x >> i & 1) for i in range(3))

    @cache
    def optimum(zero, one):
        if not zero or not one:
            return 0
        costs = []
        for h in split:
            if not (zero | one) & h or not (zero | one) & ~h:
                continue
            a = optimum(zero & h, one & h)
            b = optimum(zero & ~h, one & ~h)
            costs.append(max(a, b)+int(a == b))
        return min(costs)

    counts = Counter()
    lower = full = 0
    for labels in product((-1, 0, 1), repeat=8):
        a, b = (sum(1 << j for j, v in enumerate(labels) if v == s) for s in (0, 1))
        r = optimum(a, b)
        counts[r] += 1

        def stop(fixed, ones):
            values = {s for x, s in enumerate(labels) if s >= 0 and x & fixed == ones}
            return None if len(values) == 2 else bool(1 in values)

        t, log = solve(7, 3, r, stop)
        check(t is not None and log['rank'] == r, 'rank optimum')
        check(all(y == -1 or y == predict(t, x) for x, y in enumerate(labels)), 'labels')
        if r:
            bad, _ = solve(7, 3, r-1, stop)
            check(bad is None, 'false low rank')
            lower += 1
        if -1 not in labels:
            f = lambda x: labels[x]
            u, info = learn(3, max(1, r), Fraction(1, 4), f)
            check(info['queries'] == 8 and info['rank'] == r, 'truth-table version')
            check(all(y == predict(u, x) for x, y in enumerate(labels)), 'batch mismatch')
            full += 1
    return dict(ranks=dict(counts), fewer_rejected=lower, full=full)


def compression():
    """Small direct tests of the actual components used for very large n."""
    n, q = 23, 16
    rows = list(maps(n, q))
    hits = max(sum(h[i] == h[j] for h in rows) for i, j in combinations(range(n), 2))
    check(hits*q < 4*len(rows), 'hash collisions')
    base = tuple(biased_masks(6, 4))
    biases = [abs(sum((-1)**((x & mask).bit_count()) for x in base))
              for mask in range(1, 64)]
    check(max(biases)*16 <= 5*len(base), 'nonempty parity')
    # A non-product multiset with repetitions. Run both parts of projection.
    sample = Words(15, Fraction(1, 4))
    check(not sample.exact, 'must exercise field generator')
    f = lambda x: (x & 7).bit_count() >= 2 or (x & 0x1f8) == 0x1f8
    active, z, cost = project(0x1ff, f, sample, Fraction(1, 8), Fraction(1, 8))
    truth = tuple(sample)
    check(cost == Fraction(sum(f(x) != f(x & active | z) for x in truth), len(truth)),
          'empirical discrepancy')
    check(active == 7 and cost == Fraction(21, 2048), 'wrong field sample')
    # Deliberately coarse bias can miss an entire rare event.
    rare = lambda x: (x & 7).bit_count() < 2 and (x & 0x7f8) == 0x7f8
    check(not any(map(rare, truth)) and sum(map(rare, range(2048))) == 4,
          'coarse control')
    return dict(maps=len(rows), collisions=hits, biased_points=len(base),
                largest_parity_bias=str(Fraction(max(biases), len(base))),
                retained=active, tail=z, error=str(cost), coarse_missed="4/2048")


def lifted():
    """An exact miniature of the lifting and median rules with collisions.

    Each of 11 maps identifies one pair. Every set of at most three names
    has at most three bad maps. Test every face of depth one for a parity.
    """
    n = 6
    words = range(32)
    hs = []
    for j, k in list(combinations(range(n), 2))[:11]:
        row = list(range(n-1))
        row.insert(k, j)
        hs.append(tuple(row))
    f = lambda x: bool((x & 33).bit_count() & 1)

    def do(label):
        asked = []
        def record(x):
            asked.append(x)
            return label(x)
        tables, used = observe(((row, words, words) for row in hs), record)
        return statistics(tables), asked, used

    (influence, joint), points, count = do(f)
    check(do(lambda x: False)[1] == points, 'nonadaptive list changed with labels')
    check(count == len(set(points)) == len(points), 'duplicate count')
    checked = 0
    for mask in range(64):
        if (mask | 33).bit_count() > 3:
            continue
        for x in range(64):
            if x & mask != x:
                continue
            for b in (False, True):
                hits = sum(f(y) == b and y & mask == x for y in range(64))
                check(joint(mask, x, b) == Fraction(hits, 64), 'bad lifted face')
                checked += 1
    for i in range(6):
        check(influence(1 << i) == int(i in (0, 5)), 'bucket flip')
    t, info = from_table(Limits(6, 2, Fraction(1, 8)), influence, joint)
    check(info['tested'] == 2 and all(predict(t, x) == f(x) for x in range(64)),
          'parity lookup')
    return dict(stats=checked, requests=count, hashes=len(hs), **info)


def totals():
    """Computed counts can exceed a native sequence length.

    The synthetic weighted sample is exactly balanced. It is a count
    arithmetic test, not a transcript of independent random draws.
    """
    from cut import exact_mass
    source = [(x % 8, (x % 8).bit_count() >= 2) for x in range(4101)]
    a, b = training(3, iter(source).__next__, len(source))
    norm = Counter(source)
    c, d = counted(3, ((x, y, m) for (x, y), m in norm.items()))
    for bit in (1, 2, 4):
        check(a(bit) == c(bit), 'chunked influence mismatch')
    for mask in range(8):
        for ones in range(8):
            if ones & mask == ones:
                for label in (False, True):
                    check(b(mask, ones, label) == d(mask, ones, label), 'chunked mass mismatch')
    limits = Limits(3, 2, Fraction(1, 4))
    copies = (limits.examples+7)//8
    check(copies > 2**63, 'counter size')
    f = lambda x: x.bit_count() >= 2
    table = counted(3, ((x, f(x), copies) for x in range(8)))
    tree, stats = from_table(limits, *table)
    check(stats['rank'] == 2 and all(predict(tree, x) == f(x) for x in range(8)),
          'large training total')
    mapped = [(tuple(range(3)), Counter({x: copies for x in range(8)}),
               {x: f(x) for x in range(8)})]
    check(from_table(limits, *statistics(mapped))[0] == tree, 'weighted membership total')
    p, q = exact_mass(Fraction(1, 1 << 15012)).split('/')
    check(p == '1' and len(q) > 4300 and int(Decimal(q)) == 1 << 15012,
          'lost digits at the cutoff')
    return dict(block_sample=len(source), multiplicity=copies, denominator_digits=len(q))


if __name__ == '__main__':
    print(json.dumps(dict(rank=compare(), sample=compression(), lift=lifted(), totals=totals()), sort_keys=True))
