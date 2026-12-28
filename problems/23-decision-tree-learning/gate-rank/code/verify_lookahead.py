"""Exact lookahead under the uniform law, including every tie.

A table is an integer with bit x equal to the value on word x.
The scores below use the number of inputs as a scale factor.
For negative entropy we store 2 to the power of that scaled score.
All comparisons, including gain and optimal-root comparisons, are exact.
"""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from json import dumps
from math import prod


def require(test, message):
    if not test:
        raise AssertionError(message)


@cache
def tables(n):
    if not n:
        return (0, 1)
    size = 1 << (n-1)
    prev = tables(n-1)
    return tuple(a | b << size for a in prev for b in prev if not a & ~b)


@cache
def split(n, word, i):
    half = 1 << i
    mask = (1 << half)-1
    return tuple(sum(((word >> ((2*j+b)*half)) & mask) << (j*half)
                     for j in range(1 << (n-1-i))) for b in (0, 1))



def criterion(entropy):
    @cache
    def initial(n, word):
        count, yes = 1 << n, word.bit_count()
        no = count-yes
        return (Fraction(yes**yes * no**no, count**count) if entropy else
                Fraction(yes**2, count))

    def join(children):
        return prod(children) if entropy else sum(children)

    def difference(a, b):
        return a/b if entropy else a-b

    @cache
    def values(n, word, steps, forbidden=-1):
        base = initial(n, word)
        if not steps or not n or word in (0, (1 << (1 << n))-1):
            return base, ()
        scores = tuple((join(values(n-1, part, steps-1,
                                    forbidden-(forbidden > i))[0]
                             for part in split(n, word, i)), i)
                       for i in range(n) if i != forbidden)
        best = max([base]+[s for s, _ in scores])
        return best, tuple(i for s, i in scores if s == best)

    @cache
    def greedy(n, word, horizon):
        _, roots = values(n, word, horizon)
        if not roots:
            return 1
        return min(sum(greedy(n-1, part, horizon) for part in split(n, word, i))
                   for i in roots)

    def check(n, word, h):
        base = initial(n, word)
        optimum = values(n, word, h)[0]
        longer = values(n, word, h+1)[0]
        tests = 0
        for i in range(n):
            branches = split(n, word, i)
            leaf = join(initial(n-1, w) for w in branches)
            later = join(values(n-1, w, h)[0] for w in branches)
            require(later >= optimum, 'helpful extra answer')
            if values(n, word, h, i)[0] == optimum:
                tests += 1
                require(difference(later, leaf) >= difference(optimum, base),
                        'loss of future value despite avoidance')
                require(difference(longer, optimum) >= difference(leaf, base),
                        'insufficient improvement')
        return n, tests
    return values, greedy, check


@cache
def exact(n, word):
    if not n or word in (0, (1 << (1 << n))-1):
        return 1, ()
    costs = [sum(exact(n-1, part)[0] for part in split(n, word, i))
             for i in range(n)]
    best = min(costs)
    return best, tuple(i for i, val in enumerate(costs) if val == best)


def minimal(n, word):
    return [x for x in range(1 << n) if (word >> x & 1)
            and all(not word >> (x ^ (1 << i)) & 1
                    for i in range(n) if x >> i & 1)]


def show(**fields):
    print(dumps(fields, sort_keys=True), flush=True)


def census():
    squared, entropy = criterion(False), criterion(True)
    for n in range(6):
        tests = avoided = 0
        worst = {}
        per = {h: [0, 0, 0, 0] for h in range(1, 4)}
        for word in tables(n):
            budget, opt = exact(n, word)
            for h in range(1, 4):
                scores = []
                for index, (values, greedy, check) in enumerate((squared, entropy)):
                    hit, skip = check(n, word, h-1)
                    tests += hit
                    avoided += skip
                    roots = values(n, word, h)[1]
                    leaves = greedy(n, word, h)
                    require(leaves >= budget, 'optimal size')
                    per[h][index] += (leaves > budget)
                    scores.append((leaves, roots))
                gap = min(x[0] for x in scores)-budget
                if gap > 0:
                    per[h][2] += 1
                    disjoint = all(not set(opt).intersection(x[1]) for x in scores)
                    per[h][3] += int(disjoint)
                    key = (disjoint, Fraction(gap, budget), gap, -word)
                    if h not in worst or key > worst[h][0]:
                        worst[h] = (key, dict(word=word, primes=minimal(n, word),
                                             optimal=[budget, opt],
                                             quadratic=scores[0], entropy=scores[1]))
        require(len(tables(n)) == (2, 3, 6, 20, 168, 7581)[n], 'census size')
        show(n=n, tables=len(tables(n)), tests=tests, avoidable=avoided,
             gaps=per, examples={h: val for h, (_, val) in worst.items()})


def schedules():
    checked = 0
    for size in range(8):
        for seq in product(range(4), repeat=size):
            slots, assigned = [], []
            for i, h in enumerate(seq):
                loc = 1+max((assigned[j] for j in range(i) if seq[j] > h),
                            default=0)
                assigned.append(loc)
                if loc > len(slots):
                    slots.append(h)
                else:
                    require(slots[loc-1] <= h, 'schedule decreased')
                    slots[loc-1] = h
            # Brute-force descending subsequences.
            actual = max(i for i in range(size+1)
                         if any(all(x > y for x, y in zip(s, s[1:]))
                                for s in combinations(seq, i)))
            require(actual == len(slots), 'wrong schedule width')
            checked += 1
    show(schedules=checked)


def streams():
    # Subproblem state consists of the two counts already observed.
    # Stop at the time maximizing conditional expected squared change.
    from math import comb
    for n in (3, 7, 15, 31, 63):
        @cache
        def mean(t, seen):
            return Fraction(sum(comb(n-t, j) for j in range(n-t+1)
                                if 2*(seen+j) > n), 1 << (n-t))

        for h in sorted({1, max(1, n//4)}):
            @cache
            def stop(t, seen):
                k = min(h, n-t)
                variance = sum(comb(k, j)*(mean(t+k, seen+j)-mean(t, seen))**2
                               for j in range(k+1))/(1 << k)
                if t == n:
                    return variance
                return max(variance, (stop(t+1, seen)+stop(t+1, seen+1))/2)
            best = stop(0, 0)
            tail = sum(comb(n-h, j)*mean(n-h, j)*(1-mean(n-h, j))
                       for j in range(n-h+1))/(1 << (n-h))
            require(best == tail, 'adaptive stopping differs from the last positions')
            require(n*best**3 <= h and n*tail**2 <= h, 'stream comparison')
            show(n=n, horizon=h, best_variance=str(best), tail_variance=str(tail))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('case', choices=['census', 'schedules', 'streams'])
    globals()[parser.parse_args().case]()
