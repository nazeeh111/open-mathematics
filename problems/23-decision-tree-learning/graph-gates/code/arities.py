"""Test an insufficient width trial and a successful later trial with a shared oracle."""
from fractions import Fraction
import json
from discovery import learn
from core import require, predict, shape
from optimum import optimum, truth


def cycle(n):
    def f(x):
        edges = (x << n) | x
        return bool(edges & (edges >> 1) & (edges >> 2))

    seen = set()

    def answer(x):
        require(0 <= x < 1 << n and x not in seen)
        seen.add(x)
        return f(x)

    table = truth(n, f)
    best = optimum(n, table)
    t, report = learn(n, best.leaves, Fraction(1, 16), answer)
    require(report["membership"] == len(seen))
    require(truth(n, lambda x: predict(t, x)) == table)
    return dict(n=n, s=best.leaves, shape=shape(t), **report)


if __name__ == "__main__":
    print(json.dumps([cycle(n) for n in (5, 6, 7, 8)], sort_keys=True, indent=2))
