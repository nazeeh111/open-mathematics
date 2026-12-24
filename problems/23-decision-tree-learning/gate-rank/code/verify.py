"""Truth-table tests independent of the reconstruction algorithm (Python 3.10+)."""
import argparse
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
import json
from math import ceil, log2
from pathlib import Path
import random

import pairs
import samples
import trees


def functions(n):
    # Low bit of the integer truth table is the answer at zero.
    if n == 0:
        yield 0
        yield 1
    else:
        prev = list(functions(n - 1))
        for lo in prev:
            for hi in prev:
                if lo | hi == hi:
                    yield lo | (hi << (1 << (n - 1)))


def graph(table, n):
    """Direct signs of the two-bit restrictions."""
    G = [0] * n
    for i, j in combinations(range(n), 2):
        signs = set()
        a, b = 1 << i, 1 << j
        for z in range(1 << n):
            if z & (a | b):
                continue
            values = tuple(table[z | t] for t in (0, a, b, a | b))
            if values == (0, 0, 0, 1) or values == (0, 1, 1, 1):
                signs.add(values[1])
        if len(signs) == 2:
            G[i] |= b
            G[j] |= a
    return G


def packing(G):
    @lru_cache(None)
    def match(S):
        if not S:
            return 0
        i = S & -S
        covered = S ^ i
        best = match(covered)
        for j in trees.bits(G[i.bit_length() - 1] & covered):
            best = max(best, 1 + match(covered ^ j))
        return best
    return match((1 << len(G)) - 1)


@lru_cache(40000)
def minimum(table):
    """Minimum ordinary leaves and Strahler rank, optimized separately."""
    if len(set(table)) == 1:
        return 1, 0
    sizes, ranks = [], []
    for j in range(len(table).bit_length() - 1):
        m = 1 << j
        a, p = minimum(tuple(y for x, y in enumerate(table) if not (x & m)))
        b, q = minimum(tuple(y for x, y in enumerate(table) if x & m))
        sizes.append(a + b)
        ranks.append(max(p, q) + (p == q))
    return min(sizes), min(ranks)


def terminals(g):
    if isinstance(g, int):
        return 0
    return max(1, sum(map(terminals, g.children)))


def check_table(n, t, report):
    def require(ok, name):
        if not ok:
            raise ArithmeticError((name, n, t))
    vals = tuple((t >> x) & 1 for x in range(1 << n))
    G = graph(vals, n)
    k = packing(G)
    size, rank = minimum(vals)
    allowed = (1 << n) - 1
    calls = 0

    def ask(x):
        nonlocal calls
        require(0 <= x <= allowed, "query range")
        calls += 1
        return vals[x]

    def trace(fixed, ones, answer):
        require(fixed.bit_count() <= 2*k, "matching bound")
        free = allowed ^ fixed
        if isinstance(answer, pairs.Conflict):
            report["conflicts"] += 1
            i, j = answer.i, answer.j
            require(G[i.bit_length()-1] & j, "edge verification")
            require(not (i | j) & fixed and i != j, "freedom")
            for M, y in [(answer.positive, 1), (answer.negative, 0)]:
                require(M & i and M & j and not M & fixed, "witness")
                x = ones | (M if y else free ^ M)
                require(vals[x] == y and all(vals[x ^ a] != y for a in trees.bits(M)), "prime")
        else:
            report["resolved"] += 1
            sub = tuple(y for x, y in enumerate(vals) if x & fixed == ones)
            if isinstance(answer, bool):
                require(set(sub) == {answer}, "constant")
            else:
                plan = trees.schedule(answer)
                require(all(trees.evaluate(plan, x) == y for x,y in enumerate(vals) if x & fixed == ones), "cotree")
                s, r = minimum(sub)
                b = terminals(answer)
                require(r >= 1 + b // 2 and s >= 2 ** (1 + b // 2), "terminal lower bound")

    def check_tree(h):
        length, d = trees.summary(h)
        require(d <= n and length <= (1 << n), "depth")
        require(all(trees.predict(h, x) == y for x, y in enumerate(vals)), "truth table")
        return length
    h = pairs.learn(n, size, Fraction(1, 1 << (n + 1)), ask, trace)
    length = check_tree(h)
    report["max_mq"] = max(report["max_mq"], calls)
    ratio = Fraction(length, size)
    if ratio > Fraction(*report["max_ratio"]):
        report["max_ratio"] = [ratio.numerator, ratio.denominator]
        report["argmax"] = t
    if k == 0:
        report["no_conflicts"] += 1
        check_tree(samples.learn(n, size, Fraction(1, 1 << (n+1)), enumerate(vals)))
    report["inputs"] += len(vals)
    report["functions"] += 1


def sweep(n, start=0, stop=None):
    result = dict(n=n, functions=0, max_ratio=[1, 1], argmax=0, inputs=0, no_conflicts=0,
                  conflicts=0, resolved=0, max_mq=0)
    for index, t in enumerate(functions(n)):
        if index < start:
            continue
        if stop is not None and index >= stop:
            break
        check_table(n, t, result)
    return result


def sample_trials():
    out = []
    for n in (5, 6, 7, 8, 11, 25):
        rng = random.Random(45836)
        def f(x):
            return int(bool((x & 1 and x & 6) or ((x & 24) == 24)))
        h = samples.learn(n, 8, Fraction(1, 8), ((x, f(x)) for x in (rng.randrange(1 << n) for _ in range(20000))))
        size, depth = trees.summary(h)
        # Integrate exactly, even if the learner used irrelevant coordinates.
        error = Fraction()
        for mask, ones, y in trees.leaves(h):
            for z in range(32):
                if z & mask == ones & 31 and f(z) != y:
                    error += Fraction(1, 1 << (mask | 31).bit_count())
        trees.demand(error <= Fraction(1, 8), "sample test")
        out.append(dict(n=n, leaves=size, depth=depth, exact_error=str(error)))
    return out


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--dimension', type=int, choices=range(6))
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    parser.add_argument('--samples', action='store_true')
    args = parser.parse_args()
    if args.samples:
        print(json.dumps(sample_trials(), sort_keys=True))
    else:
        for d in (range(6) if args.dimension is None else [args.dimension]):
            print(json.dumps(sweep(d, args.start, args.stop), sort_keys=True), flush=True)
