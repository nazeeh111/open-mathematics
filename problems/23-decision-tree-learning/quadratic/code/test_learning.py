"""Independent truth-table and actual membership tests of the upper bound."""
from collections import Counter
from functools import cache
from random import Random
import json
from pathlib import Path
import sys

from learner import learn, run, size_depth, sample_count


def require(p, why):
    if not p:
        raise ArithmeticError(why)


def truth(n, mask):
    t = [(mask >> i) & 1 for i in range(1 << n)]
    a = t[:]
    for i in range(n):
        for j in range(1 << n):
            if j >> i & 1:
                a[j] ^= a[j ^ (1 << i)]
    degree = max((j.bit_count() for j, b in enumerate(a) if b), default=0)
    side = [0, 0]
    for x in range(1 << n):
        @cache
        def pack(free):
            value = 0
            u = free
            while u:
                if t[x ^ u] != t[x]:
                    value = max(value, 1 + pack(free ^ u))
                u = (u-1) & free
            return value
        side[t[x]] = max(side[t[x]], pack((1 << n)-1))
    return t, degree, side


def all_small():
    rng = Random(87031)
    hist = Counter()
    distinct = set()
    runs = points = asym = deepest = calls = 0
    for n in range(5):
        if n <= 3:
            masks = range(1 << (1 << n))
        else:
            masks = [rng.randrange(65536) for _ in range(512)]
        for mask in masks:
            distinct.add((n, mask))
            t, d, side = truth(n, mask)
            c = min(side)
            asym += int(side[0] != side[1])
            seen = []

            def oracle(x):
                if not 0 <= x < len(t):
                    raise ValueError("query off the cube")
                seen.append(x)
                return t[x]

            tree = learn(n, d, c, oracle, rng.getrandbits)
            leaves, depth = size_depth(tree)
            require(all(run(tree, x) == v for x, v in enumerate(t)), "wrong leaf")
            require(depth <= d*c and leaves <= 1 << depth, "depth or size")
            require(len(seen) == len(set(seen)), "memoization")
            hist[d, c] += 1
            deepest = max(deepest, depth)
            runs += 1
            points += len(t)
            calls += len(seen)
    return dict(cases=runs, distinct=len(distinct), inputs=points, unequal_sides=asym, queries=calls,
                max_depth=deepest, parameters=[[d, c, k] for (d, c), k in sorted(hist.items())])


def hidden():
    rng = Random(7442)
    n = 73
    slots = rng.sample(range(n), 7)
    support = sum(1 << i for i in slots)
    asked = []

    def target(x):
        index = ((x >> slots[0]) & 1) + 2*((x >> slots[1]) & 1)
        return ((x >> slots[2+index]) ^ (x >> slots[6])) & 1

    def oracle(x):
        require(0 <= x < 1 << n, "out of range")
        asked.append(x)
        return target(x)

    tree = learn(n, 3, 4, oracle, rng.getrandbits)
    leaves, depth = size_depth(tree)

    def labels(t):
        return 0 if isinstance(t, int) else (1 << t[0]) | labels(t[1]) | labels(t[2])
    require(labels(tree) == support, "unexpected queried variables")
    for i in range(128):
        x = sum(((i >> j) & 1) << h for j, h in enumerate(slots))
        require(run(tree, x) == target(x), "incorrect selector")
    require(depth <= 12, "hidden depth")
    return dict(n=n, d=3, c=4, used=slots, samples=sample_count(n, 3),
                queries=len(asked), leaves=leaves, depth=depth, tested=128)


def control():
    # Every derivative of degree one of the AND at zero vanishes.
    # The guarantee is over random tapes, not all tapes.
    target = lambda x: int(x == 7)
    blind = learn(3, 3, 1, target, lambda n: 0)
    rng = Random(21094)
    tree = learn(3, 3, 1, target, rng.getrandbits)
    require(run(blind, 7) == 0 and run(tree, 7) == 1, "tape control")
    require(all(run(tree, x) == target(x) for x in range(8)), "AND replay")
    # A smaller maximal term can precede the term of maximum degree.
    from learner import variation
    f = lambda x: (x & 1) ^ int((x & 14) == 14)
    short = variation(4, 3, f, range(16))
    require(short == [0], "inclusion versus maximum")
    calls = []
    for d, b in ((1, 1), (0, 1), (1, 0)):
        log = []
        got = learn(1, d, b, lambda x: log.append(x) or 0, lambda n: 0)
        require(got == 0, "constant")
        calls.append(log)
    require(calls == [[0, 1], [0], [0]], "promise versus constant")
    return dict(constant_queries=calls, blind_error="1/8", detected_and=True, first_support=short)


if __name__ == "__main__":
    result = dict(small=all_small(), hidden=hidden(), control=control())
    path = Path(__file__).with_name("learning.json")
    text = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if sys.argv[1:] == ["--write"]:
        path.write_text(text)
    require(text == path.read_text(), "learner result differs")
    print(result)
