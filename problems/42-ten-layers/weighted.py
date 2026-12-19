"""Optimize the number of bad inputs for fixed prefixes with equal images."""
from collections import Counter
from itertools import product
from pathlib import Path

from check import read_network
from controls import run
from levels import Levels
from projections import apply, errors, masks, matchings, read, require, sorts
from selection import Selection
from suffix import window


ROOT = Path(__file__).resolve().parent
CASES = {"Weight45": ("fortyfive18", 5, 44),
         "Weight49": ("fortynine18", 5, 48),
         "Weight51": ("fiftyone18", 5, 50), "Weight53": ("fiftythree18", 5, 52)}


def network(name):
    return tuple(map(tuple, read_network(ROOT/"networks"/(name+".txt"), 18, 11)))


def advance(state, row):
    result = Counter()
    for x, count in state.items():
        result[run(row, x)] += count
    return result


def histogram(n, prefix):
    state = {0: 1}
    used = set()
    for i, j in prefix[0]:
        a, b = 1 << i, 1 << j
        state = {x | z: v*w for x, v in state.items()
                 for z, w in ((0, 1), (b, 2), (a | b, 1))}
        used.update((i, j))
    for j in sorted(set(range(n))-used):
        state.update({x | (1 << j): v for x, v in state.items()})
    for row in prefix[1:]:
        state = advance(state, row)
    require(sum(state.values()) == 1 << n, "lost an input")
    return state


def failure_set(n, words, suffix):
    failed = set()
    for x in words:
        y = x
        for t in suffix:
            y = run(t, y)
        if y != (1 << n)-(1 << (n-x.bit_count())):
            failed.add(x)
    return failed


def by_window(n, state):
    return sorted(state, key=lambda x: (window(x, n)[1]-window(x, n)[0], x))


class Weighted(Selection):
    """All spans in every layer. Charge once per word for all of its preimages."""
    def __init__(self, n, d, state, budget):
        super().__init__(n, d, paired=False)
        self.skip = [None]*(n+1)
        self.relax = {}
        for x in by_window(n, state):
            if window(x, n) == (0, 0):
                continue
            mass = state[x]
            flag = self.var() if mass <= budget else -1
            if flag != -1:
                self.relax[x] = (flag, mass)
            # Each word gets a fresh flag, even at the same level.
            self.skip[n-x.bit_count()] = flag
            Levels.constrain(self, x)
        previous = {0: 1}
        self.stages = []
        overflow = budget+1
        for x, (flag, mass) in sorted(self.relax.items(), key=lambda z: (-z[1][1], z[0])):
            after = {0: 1, overflow: -1}
            keys = sorted(set(previous) | {min(overflow, c+mass) for c in previous})
            for c in keys:
                if c not in after:
                    after[c] = self.var()
            for c, z in sorted(previous.items()):
                self.add(-z, after[c])
                self.add(-z, -flag, after[min(overflow, c+mass)])
            for i, c in enumerate(keys[1:], 1):
                self.add(-after[c], after[keys[i-1]])
            self.stages.append((x, mass, after))
            previous = after


def instance(name):
    file, cut, budget = CASES[name]
    prefix = network(file)[:cut]
    state = histogram(18, prefix)
    return Weighted(18, 10-cut, state, budget), tuple(range(18)), len(state)


def assignment(n, state, tail, budget):
    """Evaluate the actual gate, signal, exception and sum variables."""
    model = Weighted(n, len(tail), state, budget)
    values = [False, True]
    for (t, i, j), var in model.gates.items():
        require(var == len(values), "unexpected gate index")
        values.append((i, j) in tail[t])
    failed = failure_set(n, state, tail)
    for x in by_window(n, state):
        lo, hi = window(x, n)
        if lo == hi:
            continue
        if x in model.relax:
            require(len(values) == model.relax[x][0], "unexpected exception index")
            values.append(x in failed)
        y = x
        for t in tail:
            y = run(t, y)
            values.extend(bool(y >> i & 1) for i in range(lo, hi))
    total = 0
    for x, mass, sums in model.stages:
        if x in failed:
            total += mass
        for c, var in sorted(sums.items()):
            if abs(var) != 1:
                require(var == len(values), "unexpected sum index")
                values.append(total >= c)
    require(len(values) == model.variables+1, "missing variable")
    cost = sum(state[v] for v in failed)
    valid = all(any(values[abs(v)] == (v > 0) for v in clause) for clause in model.clauses)
    require(valid == (cost <= budget), "incorrect weighted formula evaluation")
    return cost


def controls():
    count = 0
    for n, depth, opt in ((4, 1, 2), (5, 2, 6), (6, 2, 16)):
        prefix = read(n)[:1]
        state = histogram(n, prefix)
        best = 1 << n
        for tail in product(matchings(range(n)), repeat=depth):
            cost = errors(apply(prefix+tail, masks(n))).bit_count()
            best = min(best, cost)
            if n != 4:
                continue
            for b in sorted({0, cost, max(0, cost-1), cost+1}):
                require(assignment(n, state, tail, b) == cost, "small suffix cost")
                count += 1
        require(best == opt, "wrong direct optimum")
        known = read(n)
        require(assignment(n, histogram(n, known[:-depth]), known[-depth:], 0) == 0,
                "known solution rejected")
    print("Weighted suffix controls on four to six inputs,", count, "budget evaluations")


def audit():
    controls()
    v = network("fortyfive18")
    state = histogram(18, v[:5])
    require(sorts(18, v) and sum(map(len, v[:10])) == 88 and len(state) == 307,
            "bad 45-error network")
    require(len(failure_set(18, state, v[5:10])) == 12 and
            len(Weighted(18, 5, state, 44).relax) == 95, "wrong cut data")
    for budget in (44, 45):
        require(assignment(18, state, v[5:10], budget) == 45, "wrong 45-error assignment")
    final = histogram(18, v[:10])
    targets = {((1 << 18) - (1 << k)) ^ (3 << (k-1)): m
               for k, m in zip((6, 8, 10, 12), (5, 12, 22, 6))}
    require({y: final[y] for y in failure_set(18, final, ())} == targets,
            "wrong inversion profile")
    require(errors(apply(v[:10], masks(18))).bit_count() == 45, "wrong error count")
    r = network("fortynine18")
    start = histogram(18, r[:5])
    require(sorts(18, r) and len(start) == 322 and
            len(failure_set(18, start, r[5:10])) == 15, "incorrect 49-error witness")
    require(len(Weighted(18, 5, start, 48).relax) == 111, "wrong exception count")
    for budget in (48, 49):
        require(assignment(18, start, r[5:10], budget) == 49, "wrong fixed-prefix cost")
    a, b = network("fiftyone18"), network("fiftythree18")
    require(a[2:] == b[2:] and a[:2] != b[:2], "common layers")
    for q, cost, distribution in ((a, 51, (5, 18, 24, 4)), (b, 53, (5, 20, 24, 4))):
        require(sorts(18, q) and sum(map(len, q[:10])) == 84, "bad upper witness")
        require(errors(apply(q[:10], masks(18))).bit_count() == cost, "wrong number of errors")
        state = histogram(18, q[:5])
        tail = q[5:10]
        require(assignment(18, state, tail, cost) == cost, "positive assignment failed")
        require(assignment(18, state, tail, cost-1) == cost, "boundary assignment failed")
        for row in tail:
            state = advance(state, row)
        wanted = {((1 << 18) - (1 << k)) ^ (3 << (k-1)): m
                  for k, m in zip((6, 8, 10, 12), distribution)}
        require({x: state[x] for x in failure_set(18, state, ())} == wanted,
                "wrong output errors")
    left, right = histogram(18, a[:2]), histogram(18, b[:2])
    expected = ((1281, 630), (703, 384), (364, 210), (185, 122),
                (95, 62), (56, 37), (34, 16), (23, 2))
    for i, (size, diff) in enumerate(expected, 2):
        left, right = advance(left, a[i]), advance(right, b[i])
        require(left.keys() == right.keys() and len(left) == size, "different images")
        require(sum(left[x] != right[x] for x in left) == diff, "different count of changes")
        if i == 4:
            failed = failure_set(18, left, a[5:10])
            changes = [(x, left[x], right[x]) for x in failed if left[x] != right[x]]
            require(len(failed) == 13 and changes == [(260740, 6, 8)], "changed failed words")
    print("Matching cut images, 51 and 53 failures, both upper witnesses passed", flush=True)


if __name__ == "__main__":
    audit()
