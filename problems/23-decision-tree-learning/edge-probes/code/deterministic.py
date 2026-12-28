"""Finite checks of the deterministic replacement for the extra slots.

These examples exercise three independent ingredients. They use small
alphabets, tolerances and fields, not the theorem's large constants.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def require(ok, label):
    if not ok:
        raise ValueError(label)


def partitions(size):
    """Equality patterns in order of first occurrence."""
    if size == 0:
        yield ()
        return
    for earlier in partitions(size-1):
        for i in range(2+max(earlier, default=-1)):
            yield earlier+(i,)


def matchings(items):
    if not items:
        yield ()
        return
    a, *tail = items
    yield from matchings(tail)
    for k, b in enumerate(tail):
        for rest in matchings(tail[:k] + tail[k+1:]):
            yield ((a, b),)+rest


def weights():
    """A record set, a projection, then any pairing at the opposite end."""
    tests = pairs = collisions = false_savings = 0
    witness = None
    for b in range(2, 7):
        match = list(matchings(list(range(b))))
        for words in partitions(b):
            w = Counter(words)
            for letters in partitions(len(w)):
                tests += 1
                groups = list(set(letters))
                kept = {max((i for i in w if letters[i] == y), key=w.get) for y in groups}
                paid = sum(w[x] for x in w if x not in kept)
                layers = 0
                for t in range(1, b+1):
                    layer = {x for x in w if w[x] >= t}
                    layers += len(layer)-len({letters[x] for x in layer})
                require(layers == paid, "multiplicity levels")
                unweighted = len(w)-len(groups)
                for M in match:
                    pairs += 1
                    # If the two edge symbols differ, any right-side
                    # equality needs a failed record at a distinct index.
                    diff = [(words[i], words[j]) for i, j in M if words[i] != words[j]]
                    fails = sum(letters[x] != letters[y] for x, y in diff)
                    require(len(diff) <= paid+fails, "disjoint charges")
                    collisions += len(diff)-fails
                    if len(diff) > unweighted+fails:
                        false_savings += 1
                        if witness is None:
                            witness = [list(words), list(letters), [list(e) for e in M]]
    require(witness is not None, "need for weights")
    return dict(patterns=tests, pairs=pairs, charged=collisions,
                unweighted_failures=false_savings, first=witness)


def multiply(x, y, field, polynomial):
    result = 0
    while y:
        if y & 1:
            result ^= x
        x <<= 1
        if x & field:
            x ^= polynomial
        y >>= 1
    return result


def movement():
    """All nonconstant characters of small binary groups, also after projection."""
    checked = equality = 0
    data = []
    for bits, modulus in [(1, 3), (2, 7), (3, 11), (4, 19)]:
        tau = 1 << bits
        for x in range(1, tau):
            require({multiply(x, y, tau, modulus) for y in range(tau)}
                    == set(range(tau)), "field permutations")
        for d in range(1, min(11, bits*tau)+1):
            j = (d+bits-1)//bits
            shifts = []
            for a, c in product(range(tau), repeat=2):
                vec = 0
                for index in range(j):
                    vec |= c << (index*bits)
                    c = multiply(c, a, tau, modulus)
                shifts.append(vec & ((1 << d)-1))
            require(len(shifts) == tau*tau, "parallel edges")
            # Character sum, scaled by tau^2. No numerical eigenvalues.
            counts = Counter(shifts)
            peak = 0
            for mask in range(1, 1 << d):
                ev = sum((1-2*((mask & v).bit_count() % 2))*k for v, k in counts.items())
                require(0 <= ev <= (j-1)*tau, "mixing inequality")
                peak = max(peak, ev)
                checked += 1
                equality += ev == (j-1)*tau
            data.append([tau, d, j, peak, len(counts)])
    require(any(r[3] > 0 and r[3] == (r[2]-1)*r[0] for r in data), "sharp mode")
    return dict(characters=checked, equality=equality, cases=data)


def code():
    """Choose a local map by conditional expectations with integer counts."""
    A, n, b, length = 8, 6, 3, 8
    all_words = tuple(range(n))
    sets = [s for u in range(2, b+1) for s in combinations(all_words, u)]
    table = [[None]*length for _ in range(n)]
    # At most a quarter of the v*length symbols may be repeats.
    @lru_cache(None)
    def hist(distinct, free):
        counts = Counter({distinct: 1})
        for _ in range(free):
            nxt = Counter()
            for k, mass in counts.items():
                nxt[k] += mass*k
                nxt[k+1] += mass*(A-k)
            counts = nxt
        return counts

    def expected():
        bad = 0
        for S in sets:
            scale = 0
            outcomes = Counter({0: 1})
            for j in range(length):
                col = [table[i][j] for i in S]
                free = col.count(None)
                scale += free
                column = hist(len(set(col)-{None}), free)
                nxt = Counter()
                for loss, old in outcomes.items():
                    for k, ways in column.items():
                        nxt[loss+len(S)-k] += old*ways
                outcomes = nxt
            require(sum(outcomes.values()) == A**scale, "conditional count")
            bad += A**(b*length-scale)*sum(count for loss, count in outcomes.items()
                                            if 4*loss > len(S)*length)
        return bad

    den = A**(b*length)
    initial = prev = expected()
    require(0 < prev < den, "first expectation")
    choices = 0
    for j, i in product(range(length), range(n)):
        scores = []
        for symbol in range(A):
            table[i][j] = symbol
            scores.append(expected())
        require(sum(scores) == A*prev, "parent expectation")
        prev = min(scores)
        table[i][j] = scores.index(prev)
        choices += 1
    require(prev == 0, "positive count")
    def losses():
        for S in sets:
            cost = sum(len(S)-len({table[i][j] for i in S}) for j in range(length))
            yield cost, len(S)*length
    check_cost = list(losses())
    require(all(4*x <= y for x, y in check_cost), "final code")
    saved = table[-1]
    table[-1] = table[0]
    require(any(4*x > y for x, y in losses()), "duplicate word")
    table[-1] = saved
    k = gcd(initial, den)
    return dict(expectation=[initial//k, den//k], steps=choices, table=table,
                sets=len(sets), tight=sum(4*x == y for x, y in check_cost))


def run():
    return dict(weights=weights(), mixing=movement(), local=code())


if __name__ == "__main__":
    print(run())
