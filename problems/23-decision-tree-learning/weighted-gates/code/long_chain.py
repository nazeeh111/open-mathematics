"""Regression for exact mass reports on very long chains.

Run without arguments for the normal suite, or with --full to exercise
a denominator exceeding CPython's default integer-to-decimal digit cap.
"""
from decimal import Decimal
from fractions import Fraction
import json
import sys

import marked
import preferred
import prices
import scheduler
from core import Expression, bits, predict, require, shape


def trial(n, exponent, methods):
    mask = (1 << n)-1
    expr = Expression(((True, mask),)+tuple((False, i) for i in bits(mask)))
    eps = Fraction(1, 1 << exponent)
    results = {}
    for method in methods:
        args = () if method == scheduler else (n, 2)
        tree, stats = method.compile_tree(expr, n+1, eps, *args)
        label = "unresolved" if method == scheduler else "missing"
        a, b = stats[label].split("/")
        # Decimal accepts exact integer text without a small int(str) cap.
        require(int(Decimal(a)) == 1 and int(Decimal(b)) == 1 << (n-1))
        require(stats["cutoff"] == n-1 and Fraction(1, 1 << (n-1)) <= eps/2)
        record = shape(tree)
        require(record["leaves"] == n and record["depth"] == n-1)
        # Every leaf should be zero. Only the all-ones word is misclassified.
        node = tree
        for _ in range(n-1):
            i, low, node = node
            require(low is False)
        require(node is False and not predict(tree, mask))
        results[method.__name__] = dict(digits=len(b), **record)
    return results


def main():
    for e in (0, 1, 7, 2117, 14286, 32769):
        n = (1 << e) + 1
        value = Fraction(n, 1 << e)
        mass = scheduler.exact_mass(value)
        digits = mass.split("/")
        require(int(Decimal(digits[0])) == value.numerator)
        require(int(Decimal(digits[1] if len(digits) > 1 else "1")) == value.denominator)
    require(scheduler.exact_mass(Fraction(0)) == "0")
    require(scheduler.exact_mass(Fraction(3, 16)) == "3/16")
    if sys.argv[1:] == ["--full"]:
        return trial(14287, 4760, (marked,))
    require(not sys.argv[1:])
    # Restrict this process only. The learner itself never changes the limit.
    cap = getattr(sys, "get_int_max_str_digits", lambda: None)()
    if cap is not None:
        sys.set_int_max_str_digits(640)
    try:
        return trial(2128, 707, (marked, preferred, prices, scheduler))
    finally:
        if cap is not None:
            sys.set_int_max_str_digits(cap)


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))
