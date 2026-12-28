"""Checks for cyclic starts, ranks, unique winners and edit counts."""
from itertools import combinations


def check(test, reason):
    if not test:
        raise ValueError(reason)


def rank_orders(t):
    """Construct the same sequence at each source, with rivals in index order."""
    half = [sum(1 << i for i in comb) for comb in combinations(range(t), t//2)]
    weights = [1]*len(half)
    rank_sum = [0]*len(half)
    orders = []
    for _ in range(t-1):
        todo = list(range(len(half)))
        remaining = list(range(t))
        order = []
        total = sum(weights)
        # Divide all weights by 2^t after the round to recover the
        # normalization in the proof. No rounding is needed for comparisons.
        while remaining:
            scores = [0]*t
            for j in todo:
                mask = half[j]
                while mask:
                    last = mask & -mask
                    scores[last.bit_length()-1] += weights[j]
                    mask ^= last
            best = max(remaining, key=scores.__getitem__)
            check(2*scores[best] >= sum(weights[j] for j in todo), "greedy rank step")
            rest = []
            factor = 3**len(order) << (t-len(order))
            for j in todo:
                if half[j] >> best & 1:
                    rank_sum[j] += len(order)+1
                    weights[j] *= factor
                else:
                    rest.append(j)
            todo = rest
            order.append(best)
            remaining.remove(best)
        check(not todo, "a half-set was skipped")
        check(sum(weights) <= total << (t+1), "weight increase")
        orders.append(order)
    check(max(rank_sum) <= 5*t, "rank sum")
    return orders, max(rank_sum)


def compare(t):
    orders, bound = rank_orders(t)
    hypothetical = [s for s in range(1 << t) if s.bit_count() >= t//2]
    mins = [[next(j for j, x in enumerate(order, 1) if s >> x & 1)
             for s in hypothetical] for order in orders]
    check(max(map(sum, zip(*mins))) == bound, "extension to supersets")
    real = set()
    for word in range(1 << t):
        zeros = {i for i in range(t) if not (word >> i) & 1}
        starts = direct_starts(t, zeros)
        s = sum(1 << i for i, (_, ok) in enumerate(starts) if ok)
        if s in hypothetical:
            real.add(s)
    actual = actual_ties = ties = pairs = 0
    for i, j in combinations(range(t), 2):
        # The rival j has index j-1 in i's list; i has index i at j.
        for x, left in zip(hypothetical, mins[j-1]):
            for y, right in zip(hypothetical, mins[i]):
                see_y = any(y >> pos & 1 for pos in orders[i][:left])
                see_x = any(x >> pos & 1 for pos in orders[j-1][:right])
                check(see_y or see_x, "two winners")
                check((see_y and see_x) == (left == right), "tie")
                if left == right:
                    check(not any(y >> pos & 1 for pos in orders[i][:left-1])
                          and not any(x >> pos & 1 for pos in orders[j-1][:right-1]),
                          "strict cutoff counterexample")
                    ties += 1
                if x in real and y in real:
                    actual += 1
                    actual_ties += left == right
                pairs += 1
    check(0 < ties < pairs, "inclusive convention")
    if t == 8:
        check(real == {255} and actual == actual_ties == 28, "eight-signal eligibility")
    return dict(bound=bound, orders=orders, hypothetical_pairs=pairs, strict_failures=ties,
                realizable_pairs=actual, realizable_strict_failures=actual_ties)


def prefix_lengths(t, zeros):
    """Full read count for each start, using the positions of actual zeros."""
    doubled = sorted(zeros) + [i+t for i in sorted(zeros)]
    for start in range(t):
        count = 0
        for i in doubled:
            if i < start:
                continue
            if i >= start+t:
                break
            count += 1
            if 64*count > i-start+1:
                yield i-start+1, False
                break
        else:
            yield t, True
            continue
        if i >= start+t:
            yield t, True


def direct_starts(t, zeros):
    ans = []
    for j in range(t):
        seen = 0
        for length in range(1, t+1):
            seen += (j+length-1) % t in zeros
            if 64*seen > length:
                ans.append((length, False))
                break
        else:
            ans.append((t, True))
    return ans


def cyclic():
    cases = 0
    for t in (8, 16, 64, 128):
        for zero in (set(), {0}, {t-1}, {0, t-1}, {t//2, t-1}, set(range(t))):
            check(list(prefix_lengths(t, zero)) == direct_starts(t, zero), "cyclic prefix")
            cases += 1
    # At length 2048 every start with fewer than 64 bits up to and
    # including the single zero fails. Exactly 63 starts fail.
    t = 2048
    single = list(prefix_lengths(t, {t-2}))
    check(single == direct_starts(t, {t-2}), "wraparound")
    high = sum(v for _, v in single)
    check(high == t-63 and high > t//2, "single adversarial pin")
    # Worst conditional name edit at this scale also fits the decoding radius.
    names = [0, (1 << t)-1, sum(1 << i for i in range(0, t, 2))]
    for y in names:
        for j in range(t):
            forced = y ^ (1 << j)
            check([v for v in names if (v ^ forced).bit_count() <= t//16] == [y],
                  "ambiguous routing")
    return dict(prefix_cases=cases+1, bit_count=t, high=high, name_edits=t*len(names))


def run():
    return dict(eight=compare(8), rank_twelve=rank_orders(12)[1],
                rank_sixteen=rank_orders(16)[1], cyclic=cyclic())


if __name__ == "__main__":
    print(run())
