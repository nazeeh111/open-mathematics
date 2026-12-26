"""Exact finite checks for a transfer using padded transversals.

These small set systems test the row and selector arguments directly.
They do not use the asymptotic SAT block parameters.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from json import dumps

from trees import bits, demand, leaves, predict, summary, unfold
from verify import minimum


def padded(groups, rows, marks):
    """Expand every tuple of labels in the images of the row functions.

    A tuple with an absent label at a block adds a superset of a listed
    edge, so it is unnecessary to test it when checking all transversals.
    """
    edges = []
    for row, h in zip(rows, marks):
        images = [sorted({h[v] for v in bits(group)}) for group in groups]
        edges.append([row | sum(v for group, a in zip(groups, labels)
                                for v in bits(group) if h[v] != a)
                      for labels in product(*images)])
    return edges


def simulate(groups, rows, marks, word):
    """Answer without enumerating any padding tuples."""
    for row, h in zip(rows, marks):
        if word & row:
            continue
        if not any(len({h[i] for i in bits(word & group)}) > 1 for group in groups):
            return 0
    return 1


def tree(groups, rows, marks):
    """Query one mark per block, then the first extra mark and surviving ORs."""
    scope = sum(groups)

    def step(state):
        zero, one, reps, pending = state
        free = scope ^ (one | zero)
        if pending is None:
            if len(reps) < len(groups):
                live = groups[len(reps)] & free
                if not live:
                    # No mark in this block.
                    return step((zero, one, reps+(0,), None))
                i = live & -live
                return (i, (zero | i, one, reps, None),
                        (zero, one | i, reps+(i,), None))
            if not free:
                return simulate(groups, rows, marks, one)
            extra = free & -free
            j = next(j for j, group in enumerate(groups) if group & extra)
            tests = []
            for row, h in zip(rows, marks):
                if h[extra] != h[reps[j]]:
                    continue
                test = row
                for group, mark in zip(groups, reps):
                    pick = mark or group & -group
                    test |= sum(i for i in bits(group) if h[i] != h[pick])
                tests.append(test)
            return (extra, (zero | extra, one, reps, None),
                    (zero, one | extra, reps, tuple(tests)))
        for test in pending:
            if test & one:
                continue
            live = test & free
            if not live:
                return 0
            i = live & -live
            return i, (zero | i, one, reps, pending), (zero, one | i, reps, pending)
        return 1
    return unfold((0, 0, (), None), step)


def check_missing(groups, rows, marks, edges, h):
    """Directly count the misses for every row and nonempty block subset."""
    subsets = [s for count in range(1, len(groups)+1)
               for s in combinations(range(len(groups)), count)]
    witness_count = Counter()
    losses = Counter()
    full = sum(groups)
    endings = tuple(leaves(h))
    checked = 0
    for sequence in product(*(tuple(bits(group)) for group in groups)):
        selector = sum(sequence)
        cells = [(mask, pins, b) for mask, pins, b in endings if selector & mask == pins]
        demand(len(cells) == 1, 'selector partition')
        mask, pins, b = cells[0]
        if b:
            demand(pins == selector, 'positive unseen')
            continue
        mx = pins | (full ^ mask)
        j = next(j for j, family in enumerate(edges) if any(not mx & e for e in family))
        demand(not selector & rows[j], 'bad row')
        omitted = [i for i, v in enumerate(sequence) if not v & pins]
        losses[len(omitted)] += 1
        for idx in omitted:
            labels = {marks[j][v] for v in bits(groups[idx] & ~mask)}
            demand(len(labels) <= 1, 'two labels at one leaf')
        for s in subsets:
            if all(i in omitted for i in s):
                witness_count[j, s] += 1
    for j, hsh in enumerate(marks):
        for s in subsets:
            bound = 1
            for i, g in enumerate(groups):
                counts = Counter(hsh[v] for v in bits(g))
                bound *= max(counts.values()) if i in s else g.bit_count()
            demand(witness_count[j, s] <= bound, 'adaptive subset bound')
            checked += 1
    return dict(negative=sum(losses.values()), missed=sorted(losses.items()), checks=checked)


def early(groups, vals):
    """Test all but the last position of each block before the last ones.

    The actual next block depends on the number of ones already observed.
    At a determined subcube stop immediately, allowing multiple missed marks.
    """
    left = sum(1 << (g.bit_length()-1) for g in groups)
    full = sum(groups)

    def step(state):
        low, high = state
        if vals[low] == vals[high]:
            return vals[low]
        free = low ^ high
        pool = free & ~left or free
        i = (1 << (pool.bit_length()-1)) if low.bit_count() % 2 else pool & -pool
        return i, (low, high ^ i), (low | i, high)
    return unfold((0, full), step)


def instance(m, k, conflicts, collide):
    groups = [((1 << m)-1) << (j*m) for j in range(k)]
    full = sum(groups)
    first = tuple(bits(groups[0]))
    rows = groups+[sum(first[:1])]
    if conflicts:
        rows.append(sum(first[1:]))
    # Each pair collides at most once. Collisions can depend on the block.
    marks = []
    for j in range(len(rows)):
        h = {}
        for i, g in enumerate(groups):
            labels = list(range(m))
            if collide and j == k+i % (len(rows)-k):
                labels[-1] = 0
            h.update(zip(bits(g), labels))
        marks.append(h)
    t = max(sum(h[x] == h[y] for h in marks)
            for g in groups for x, y in combinations(bits(g), 2))+1
    demand(t == 1+collide, 'collision budget')
    edges = padded(groups, rows, marks)
    vals = tuple(int(all(word & e for family in edges for e in family)) for word in range(full+1))
    h = tree(groups, rows, marks)
    total, depth = summary(h)
    upper = (1+m)**k*(1+k*m)**t
    demand(total <= upper and depth <= k*m, 'size')
    for x, b in enumerate(vals):
        demand(simulate(groups, rows, marks, x) == b == predict(h, x), 'three-way comparison')
    data = check_missing(groups, rows, marks, edges, h)
    demand((data['negative'] == m**k) == conflicts, 'selector near solution')
    report = dict(case='padding', m=m, k=k, t=t, words=len(vals),
                  negative_words=vals.count(0), conflicts=conflicts,
                  leaves=total, bound=upper, selectors=m**k, **data)
    second = early(groups, vals)
    demand(all(predict(second, x) == y for x, y in enumerate(vals)), 'pruned strategy')
    check = check_missing(groups, rows, marks, edges, second)
    demand(check['negative'] == data['negative'], 'selector disagreement')
    if conflicts:
        demand(any(j == k and a for j, a in check['missed']), 'no multi-block test')
    report.update(early=check['missed'], early_leaves=summary(second)[0])
    if k*m <= 9:
        report.update(minimum=minimum(vals)[0])
    return report


if __name__ == '__main__':
    for m, k in ((2, 3), (3, 3), (3, 4)):
        for c in (False, True):
            for h in (False, True):
                print(dumps(instance(m, k, c, h), sort_keys=True), flush=True)
