"""Finite checks of the geometric score using full cubes and exact rational scores."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def increasing(n):
    if not n:
        return [(0,), (1,)]
    smaller = increasing(n - 1)
    return [a + b for a in smaller for b in smaller
            if all(p <= q for p, q in zip(a, b))]


def full_rows(labels):
    top = len(labels) - 1
    positive = [x for x, label in enumerate(labels)
                if label and all(not labels[x ^ i] for i in bits(x))]
    negative = [top ^ x for x, label in enumerate(labels)
                if not label and all(labels[x | i] for i in bits(top ^ x))]
    return positive, negative


def cached_rows(labels):
    top = len(labels) - 1
    pos, neg = set(), set()
    calls = 0
    for word in range(top + 1):
        if any(p & word == p for p in pos) or any(not n & word for n in neg):
            continue
        label = labels[word]
        calls += 1
        row = word if label else top ^ word
        for bit in bits(row):
            test = row ^ bit
            calls += 1
            if labels[test if label else top ^ test] == label:
                row = test
        (pos if label else neg).add(row)
    assert calls <= (top.bit_length() + 1) * (len(pos) + len(neg))
    return sorted(pos), sorted(neg)


def records(positive, negative):
    return tuple((p & n, p, n) for p in positive for n in negative
                 if (p & n).bit_count() == 1)


def retain(rows, high, low):
    return tuple((i, p, n) for i, p, n in rows if not (p & low or n & high))


def groups(positive, negative, u, v):
    return [s for side, k in ((positive, 2*u+1), (negative, 2*v+1))
            for row in side for s in combinations(bits(row), k)]


def ceil_root(value, k):
    lower, upper = 0, 1 << ((value.bit_length()+k-1)//k)
    while lower < upper:
        mid = (lower + upper) // 2
        if mid**k >= value:
            upper = mid
        else:
            lower = mid + 1
    return upper


def terms(sets, counts):
    for s in sets:
        val = prod(counts[i] for i in s)
        if val:
            g = ceil_root(val, len(s))
            assert (g - 1)**len(s) < val <= g**len(s)
            yield s, g


def aggregate(pairs, free, exact):
    masses = {r: 1 << ((r[1] | r[2]) & free).bit_count() if exact else 1
              for r in pairs}
    counts = Counter()
    for (i, p, n), mass in masses.items():
        counts[i] += mass
    return counts, masses


def prepare(sets, pairs, free, delta, exact=False):
    counts, masses = aggregate(pairs, free, exact)
    at_start = list(terms(sets, counts))
    weights = Counter()
    for s, g in at_start:
        for i in s:
            weights[i] += Fraction(g, len(s)*counts[i])
    weight = sum(g for s, g in at_start)
    weights = {r: masses[r]*weights[r[0]] for r in pairs}
    assert sum(weights.values()) == weight
    allowed = 0
    if weight:
        for j in bits(free):
            amount = sum(weights[r] for r in pairs if j & (r[1] | r[2]))
            if amount >= delta * weight:
                allowed |= j
    return weight, allowed, weights, counts, at_start


def optimize(sets, pairs, allowed, depth, free, exact=False):
    """Minimize the mean or the maximum and copy the actual choices."""
    choices = {}

    @lru_cache(None)
    def solve(high, low):
        current = retain(pairs, high, low)
        counts, _ = aggregate(current, free & ~(high | low), exact)
        value = Fraction(sum(g for s, g in terms(sets, counts)))
        best = 0
        unspent = allowed & ~(high | low)
        if (high | low).bit_count() < depth:
            for bit in bits(unspent):
                if not value:
                    break
                left, right = solve(high, low | bit), solve(high | bit, low)
                score = max(left, right) if exact else (left+right)/2
                if score < value:
                    value, best = score, bit
        choices[high, low] = best
        return value

    def copy(high, low):
        j = choices[high, low]
        if not j:
            return None
        return j, copy(high, low | j), copy(high | j, low)

    result = solve(0, 0)
    return result, copy(0, 0)


def batch_leaves(tree, high=0, low=0, prob=Fraction(1)):
    if tree is None:
        yield high, low, prob
        return
    bit, left, right = tree
    assert not bit & (high | low)
    yield from batch_leaves(left, high, low | bit, prob / 2)
    yield from batch_leaves(right, high | bit, low, prob / 2)


def project(positive, negative, pairs, high, low):
    visible = sum({i for i, p, n in retain(pairs, high, low)})
    pside = [p & visible for p in positive if not p & low]
    nside = [n & visible for n in negative if not n & high]
    return pside, nside


def finish(positive, negative):
    if not positive or not negative:
        return int(bool(positive))
    assert all(p & n for p in positive for n in negative)

    def ask(remaining, high, low):
        if not remaining:
            pside = [p & ~high for p in positive if not p & low]
            nside = [n & ~low for n in negative if not n & high]
            return finish(pside, nside)
        bit = remaining & -remaining
        return (bit, ask(remaining ^ bit, high, low | bit),
                ask(remaining ^ bit, high | bit, low))

    return ask(positive[0], 0, 0)


def run(tree, word):
    seen = 0
    while isinstance(tree, tuple):
        bit, left, right = tree
        assert not bit & seen
        seen |= bit
        tree = right if word & bit else left
    return tree, seen.bit_count()


def cube_test(labels, u, v, totals, rho=1, exact=False):
    n = (len(labels)-1).bit_length()
    pside, nside = cached_rows(labels)
    a, b = full_rows(labels)
    assert pside == sorted(a) and nside == sorted(b)
    pairs, sets = records(pside, nside), groups(pside, nside, u, v)
    a = 1 if exact else (2*rho-1).bit_length()
    d = 5*a + int(exact)
    delta = Fraction(1, 4*d*2**(4*a))

    def grow(high, low):
        cur = retain(pairs, high, low)
        free = (len(labels)-1) ^ (high | low)
        weight, allowed, *_ = prepare(sets, cur, free, delta, exact)
        if not weight:
            p, q = project(pside, nside, pairs, high, low)
            assert max((r.bit_count() for r in p), default=0) <= 2*u
            assert max((r.bit_count() for r in q), default=0) <= 2*v
            totals['terminals'] += 1
            return finish(p, q)
        val, tree = optimize(sets, cur, allowed, d, free, exact)
        assert 2**a * val <= weight
        totals['positive batches'] += 1

        def attach(branch, h, l):
            if branch is None:
                return grow(h, l)
            bit, left, right = branch
            return bit, attach(left, h, l | bit), attach(right, h | bit, l)

        return attach(tree, high, low)

    out = grow(0, 0)
    for word, label in enumerate(labels):
        got, dep = run(out, word)
        assert label == got and dep <= n
        totals['answers'] += 1


def walk_test(labels, exceptional, depth, delta, totals, exact=False):
    """Independently compare walks before and after simulated suppression."""
    p, q = full_rows(labels)
    u, v = [max(((r & exceptional).bit_count() for r in side), default=0)
            for side in (p, q)]
    sets, pairs = groups(p, q, u, v), records(p, q)
    top = len(labels)-1
    wt, allowed, w, counts, start = prepare(sets, pairs, top, delta, exact)
    if not wt:
        return
    totals['mixed subsets'] += sum(
        any(i & exceptional for i in s) for s, g in start)
    totals['rounded means'] += sum(
        prod(counts[i] for i in s) != g**len(s) for s, g in start)
    optimum, tree = optimize(sets, pairs, allowed, depth, top, exact)
    actual = Fraction()
    for h, l, prob in batch_leaves(tree):
        n, _ = aggregate(retain(pairs, h, l), top ^ (h | l), exact)
        score = sum(g for s, g in terms(sets, n))
        actual = max(actual, score) if exact else actual + prob*score
    assert actual == optimum
    assert all(j & allowed for h, l, prob in batch_leaves(tree)
               for j in bits(h | l))

    def comparison(hi, lo, left):
        if not left or labels[hi] == labels[top ^ lo]:
            return None
        unused = list(bits(top ^ (hi | lo)))
        # Alternate the query order as a function of answers.
        bit = unused[-1] if hi.bit_count() % 2 else unused[0]
        return (bit, comparison(hi, lo | bit, left-1),
                comparison(hi | bit, lo, left-1))

    suppressed, original = Fraction(), Fraction()
    for high, low, prob in batch_leaves(comparison(0, 0, depth)):
        old = retain(pairs, high, low)
        new = retain(pairs, high & allowed, low & allowed)
        added = sum(w[r] for r in new if (r[1] | r[2]) & (high | low) & ~allowed)
        assert added <= wt * delta * depth
        totals['walks'] += 1
        totals['added survivors'] += bool(set(new)-set(old))
        before, _ = aggregate(old, top ^ (high | low), exact)
        after, _ = aggregate(new, top ^ ((high | low) & allowed), exact)
        contribution = Fraction()
        for s, g in start:
            js = [i for i in s if not (i & exceptional)]
            assert len(js)*2 >= len(s)
            contribution += Fraction(g, len(js)) * sum(
                Fraction(before[i], counts[i]) for i in js)
        score = sum(g for s, g in terms(sets, after))
        if exact:
            assert score**2 <= 4*wt*(contribution + 2*depth*delta*wt)
            suppressed = max(suppressed, score)
            original = max(original, contribution)
        else:
            suppressed += prob * score
            original += prob * contribution
    assert optimum <= suppressed
    assert suppressed**2 <= 4*wt*(original + 2*depth*delta*wt)
    totals['batch comparisons'] += 1


def surrogate_test(labels, totals):
    """Use rational upper and lower enclosures of the geometric score."""
    pside, nside = full_rows(labels)
    top = len(labels)-1
    pairs = records(pside, nside)
    for u, v in ((0, 0), (1, 0), (0, 1), (1, 1)):
        sets = groups(pside, nside, u, v)
        # Use a small floor for a nontrivial upper bound and a large one
        # to exercise actual suppression even on four-bit cubes.
        floor = Fraction(3, 4) if u != v else Fraction(1, 16)
        delta = floor**2/2
        wt, allowed, _, counts, start = prepare(sets, pairs, top, delta)
        if not wt:
            continue
        best, _ = optimize(sets, pairs, allowed, 2, top)
        for j in bits(top):
            others = list(bits(top ^ j)) or [0]
            for a, b in product(others, repeat=2):
                left = (a, None, None) if a else None
                right = (b, None, None) if b else None
                tree = j, left, right
                totals['surrogate comparisons'] += 1
                fractions = Counter()
                for h, l, prob in batch_leaves(tree):
                    after = Counter(i for i, p, q in retain(pairs, h, l))
                    for i, c in counts.items():
                        fractions[i] += prob * after[i] / c
                lower = Fraction()
                for s, g in start:
                    val = prod(max(floor, fractions[i]) for i in s)
                    # A rational lower bound accurate to 1/65536.
                    scale = 65536
                    num = val.numerator * scale**len(s)
                    den = val.denominator
                    root = ceil_root(num//den, len(s))
                    if root**len(s)*den > num:
                        root -= 1
                    assert root**len(s)*den <= num < (root+1)**len(s)*den
                    lower += g * Fraction(root, scale)
                assert best <= 4*lower
                upper = lower + Fraction(wt, scale)
                totals['nontrivial surrogate bounds'] += (4*upper < wt)
                totals['filtered surrogate controls'] += (allowed != top)


def q_test(t, seed):
    """Enumerate last first-zero nodes and their compatible pairs directly."""
    order = list(range(t*t))
    Random(seed).shuffle(order)
    choices = list(product(range(t), repeat=t))
    by_pair = Counter()
    nodes = set()
    total = 0
    for ranks in choices:
        count, dead, path = [0]*t, set(), []
        for name in order:
            block = name // t
            answer = int(count[block] < ranks[block])
            count[block] += 1
            if not answer:
                dead.add(block)
            if len(dead) == t:
                break
            path.append((name, answer))
        assert tuple(path) not in nodes
        nodes.add(tuple(path))
        now = 0
        for neg in choices:
            if block*t + neg[block] != name:
                continue
            if all((bit//t != block or sign)
                   and (bit%t != neg[bit//t] or not sign)
                   for bit, sign in path):
                by_pair[block, neg] += 1
                now += 1
        assert now == prod(t-r for i, r in enumerate(ranks) if i != block)
        total += now
    assert total*t >= (t*(t+1)//2)**t
    assert max(by_pair.values()) * t**2 * 2**t >= (t+1)**t
    return total


def main():
    totals = Counter()
    for n in range(5):
        for labels in increasing(n):
            totals['increasing tables'] += 1
            for u, v in ((0, 0), (0, 1), (1, 0), (1, 1)):
                cube_test(labels, u, v, totals)
                cube_test(labels, u, v, totals, exact=True)
            surrogate_test(labels, totals)
            for exceptional in range(1 << n):
                for d, delta in ((1, Fraction(1, 2)), (2, Fraction(3, 4))):
                    walk_test(labels, exceptional, d, delta, totals)
                    walk_test(labels, exceptional, d, delta, totals, exact=True)
    assert totals['increasing tables'] == 199
    assert totals['added survivors'] > 0
    assert totals['rounded means'] and totals['mixed subsets']
    assert totals['nontrivial surrogate bounds'] and totals['filtered surrogate controls']

    # Majority(a,b,majority(c,d,e)) needs the longer pivot list.
    labels = tuple(int((x & 3).bit_count()+int((x >> 2).bit_count() >= 2) >= 2)
                   for x in range(32))
    p, q = full_rows(labels)
    short = [[r for r in rows if r.bit_count() <= 2] for rows in (p, q)]
    assert short == [[3], [3]]
    assert project(*short, records(*short), 0, 0) == ([0], [0])
    assert project(*short, records(p, q), 0, 0) == ([3], [3])
    cube_test(labels, 1, 1, totals)

    def chooser(word):
        pair, tag = 0, 0
        for _ in range(2):
            value = (word >> (2*pair)) & 3
            if value in (0, 3):
                return int(value == 3)
            tag = 2*tag + int(value == 2)
            pair = 1+tag
        return (word >> (6+tag)) & 1

    labels = tuple(chooser(x) for x in range(1024))
    assert all(labels[x] <= labels[x | i] for x in range(1024)
               for i in bits(1023 ^ x))
    cube_test(labels, 1, 1, totals, rho=2)
    cube_test(labels, 1, 1, totals, exact=True)
    totals['last-node incidences'] = sum(q_test(t, seed)
                                         for t in range(2, 5)
                                         for seed in range(10))
    for key, value in sorted(totals.items()):
        print(key, value)


if __name__ == '__main__':
    main()
