"""Finite checks of disjoint bins, robust masks and shared comparison bits.

The small systems deliberately reuse bins and comparison bits. In each
negative control a hypothesis of the corresponding lemma is removed.
"""
from itertools import combinations, product


def check(test, where):
    if not test:
        raise ValueError(where)


def subsets(values):
    return (s for k in range(len(values)+1) for s in combinations(values, k))


def retained(lines):
    # Find two slots of each four-slot line using different bins globally.
    if not lines:
        return []
    for picks in product(list(combinations(range(4), 2)), repeat=len(lines)):
        bins = {line[i] for line, pos in zip(lines, picks) for i in pos}
        if len(bins) == 2*len(lines):
            return picks
    return None


def hall():
    # Four bins, all pairs of line placements with replacement.
    good = capacity_only = cases = 0
    for x in product(range(4), repeat=8):
        rows = (x[:4], x[4:])
        ok = all(len({b for i in group for b in rows[i]}) >= 2*len(group)
                 for group in subsets(range(2)))
        witness = retained(rows)
        check(ok == (witness is not None), "Hall equivalence")
        cases += 1
        good += ok
        if all(x.count(b) <= 3 for b in range(4)) and not ok:
            capacity_only += 1
    check(capacity_only > 0, "a load bound alone must fail")
    # The first line offers three bins. Its first two choices block
    # the second. A joint choice is still possible.
    ordered = ((0, 1, 2, 2), (0, 3, 3, 3))
    choice = retained(ordered)
    check(choice and choice[0] != (0, 1), "committing one line before seeing the others")
    return dict(assignments=cases, successes=good, load_only_failures=capacity_only,
                joint=[list(p) for p in choice])


def lists():
    # Four slots with alphabet {0,1}. Bit 0 of a mask admits zero,
    # bit 1 admits one. Each passing word is a four-bit string.
    tested = count = differs = empty = 0
    for masks in product(range(4), repeat=4):
        for w in range(16):
            good = {j for j, mask in enumerate(masks) if mask >> (w >> j & 1) & 1}
            passing = len(good) >= 2
            possible = any(set(pair) <= good for pair in combinations(range(4), 2))
            check(possible == passing, "half-line mask interpretation")
            differs += passing and len(good) < 4
            count += passing
            tested += 1
        empty += sum(x > 0 for x in masks) < 2
    check(differs and empty, "full masks or missing lines")
    return dict(cases=tested, passing=count, rejected_by_full_test=differs, empty_lists=empty)


def votes():
    """A 16 x 16 array using 128 bits, with 59 reads per comparison."""
    # 64 distinct nonzero linear forms in dimension seven, each repeated
    # four times. Start with the 64 points where the form is one and
    # retain any 59 of them.
    masks = []
    for a in range(1, 65):
        points = [x for x in range(128) if (a & x).bit_count() % 2]
        check(len(points) == 64, "linear form weight")
        masks.append(sum(1 << x for x in points[:59]))
    check(len(set(masks)) == 64, "voter types")
    return masks


def shared():
    masks = votes()
    # Certify *all* pin sets without enumerating 2^128 inputs. If three
    # different ballots each had at least 30 pins among at most 32,
    # their triple intersection would have at least 90-64=26 points.
    triples = 0
    largest = 0
    for a, b, c in combinations(masks, 3):
        largest = max(largest, (a & b & c).bit_count())
        triples += 1
    check(triples == 41664 and largest <= 16, "three spoiled types")
    for t in range(33):
        if t < 30:
            continue
        check(3*30-2*t > largest and 2*(2*4) <= t, "sparse design")
    # The assignment spreads four copies across both endpoint sets.
    # Check the avoidance-to-force implication with actual bit values
    # on all first-30 majorities, in both directions. The pins oppose
    # every requested winner simultaneously.
    pairs = [(i, j, masks[(16*i+j) % 64]) for i in range(16) for j in range(16)]
    cases = affected = protected = 0
    for word in masks:
        positions = [i for i in range(128) if word >> i & 1]
        for start in range(59):
            chosen = (positions*2)[start:start+30]
            pins = sum(1 << i for i in chosen)
            bad = [(i, j) for i, j, m in pairs if (m & pins).bit_count() >= 30]
            price = {i for i, _ in bad} | {16+j for _, j in bad}
            check(4 <= len(bad) <= 8 and len(price) <= 30, "endpoint charge")
            for i, j, ballot in pairs:
                if i not in price:
                    # Force all free positions to zero. Pinned positions vote one.
                    check((pins & ballot).bit_count() <= 29, "unpaid left loss")
                    protected += 1
                if 16+j not in price:
                    # Force all free positions to one. Pinned positions vote zero.
                    check((ballot & ~pins).bit_count() >= 30, "unpaid right loss")
                    protected += 1
            affected += len(bad)
            cases += 1
    # Identical ballots remove all robustness while preserving the arity.
    pins = sum(1 << i for i in [i for i in range(128) if masks[0] >> i & 1][:30])
    clones = [(i, j) for i, j, _ in pairs if (masks[0] & pins).bit_count() >= 30]
    clone_cost = len({i for i, _ in clones} | {16+j for _, j in clones})
    check(len(clones) == 256 and clone_cost > 30, "clone control")
    return dict(symbols=16, pool_bits=128, separate_comparisons=len(pairs),
                arity=59, triples=triples, max_triple=largest,
                tested_pin_sets=cases, spoiled_instances=affected,
                forced_outcomes=protected)


def run():
    return dict(placement=hall(), robust=lists(), comparison=shared())


if __name__ == "__main__":
    print(run())
