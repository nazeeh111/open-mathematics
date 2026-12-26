"""Alternation layers, exact rank recurrences and uniform prediction tests."""
from collections import Counter
from fractions import Fraction
import json

from alternate import learn_combination, preceding, thresholds
from core import bits, predict, require, shape, subs


def run_case(n, b, f, eps, stats):
    known = set()

    def ask(x):
        require(0 <= x < 1 << n and x not in known)
        known.add(x)
        return f(x)
    out, r = learn_combination(n, eps, ask, b)
    count = sum(predict(out, x) != f(x) for x in range(1 << n))
    require(Fraction(count, 1 << n) <= Fraction(*r["unresolved"]) <= eps)
    require(len(known) == r["queries"])
    stats["cases"] += 1
    stats["words"] += 1 << n
    stats["inexact"] += int(count != 0)
    stats["membership"] += len(known)
    return dict(n=n, b=b, errors=count, run=r, tree=shape(out))


def brute(t):
    f = lambda x: bool(t & (1 << x))
    for ones in subs(7):
        for free in subs(7 ^ ones):
            values = {}
            for x in reversed(tuple(subs(free))):
                below = [values[y] + int(f(ones | x) != f(ones | y)) for y in subs(x) if y != x]
                values[x] = max(below, default=0)
            levels = thresholds(f, ones, free, 3)
            require(all(v == sum(any(p & ~x == 0 for p in layer) for layer in levels)
                        for x, v in values.items()))
            if levels:
                last = values[free]-1
                maximal = {free ^ x for x in values if values[x] == last and
                           all(values[x | i] > last for i in bits(free ^ x))}
                require(maximal == set(preceding(free, levels)))


def audit():
    tiny = Counter()
    for n in range(4):
        for t in range(1 << (1 << n)):
            if n == 3:
                brute(t)
            run_case(n, max(1, n), lambda x: bool(t >> x & 1), Fraction(1, 16), tiny)
    paired = Counter()
    # The outer truth table is unrestricted. A cross-pair is used twice.
    def gates(x):
        a = bool(x & 1 and x & 4 or x & 8 and x & 16)
        b = bool(x & 1 and x & 2 or x & 8 and x & 16 or x & 32)
        c = bool(x & 2 and x & 32 or x & 4 and x & 16)
        return int(a)+2*int(b)+4*int(c)

    for h in range(256):
        run_case(6, 6, lambda x: bool(h >> gates(x) & 1), Fraction(1, 8), paired)

    def many(x):
        a = bool(x & 7 and x & 56 or x & 448 and x & 3584)
        b = bool(x & 9 and x & 576 or x & 36 and x & 2304)
        return a != b

    stress = run_case(12, 4, many, Fraction(1, 8), Counter())
    return dict(all_tables=tiny, overlapping=paired, xor=stress)


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2, sort_keys=True))
