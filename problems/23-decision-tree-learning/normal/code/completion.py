"""Minimize the probability of forcing both edits and avoiding a rival.

Every unfilled bit may be chosen next. For each choice the adversary
can use any conditional probability in [1/3,2/3]. The Bellman minimum
is attained at an endpoint. All numerators and denominators are integers.
"""
from functools import cache
from fractions import Fraction
from pathlib import Path
import json
import sys


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def families():
    # Enumerate monotone truth tables on four bits.
    for event in range(1 << 16):
        if all((event >> x & 1) <= (event >> (x | 1 << i) & 1)
               for x in range(16) for i in range(4)):
            yield event


def game(event):
    # Bits 4 and 5 are the forced edits, to one and zero respectively.
    # The rival event uses only the untouched first four coordinates.
    @cache
    def minimum(free, value):
        if not free:
            return int(value & 48 == 16 and not event >> (value & 15) & 1)
        best = 3**free.bit_count()
        for i in range(6):
            bit = 1 << i
            if free & bit:
                left = minimum(free ^ bit, value)
                right = minimum(free ^ bit, value | bit)
                best = min(best, left+right+min(left, right))
        return best

    return minimum


def complete():
    count = tests = checked = outside = failures = exact = states = 0
    lowest = Fraction(1)
    for event in families():
        count += 1
        value = game(event)
        for x in range(16):
            # Numerator for Pr[x OR Z belongs to the rival event],
            # for independent bits of Z with probability 2/3 of one.
            danger = sum(2**z.bit_count() for z in range(16) if event >> (x | z) & 1)
            safe = Fraction(81-danger, 81)
            for pins in range(16):
                tests += 1
                free = 63 ^ pins
                prob = Fraction(value(free, pins & x), 3**free.bit_count())
                check(prob >= safe/9, "failure of adaptive domination")
                if 2*danger <= 81:
                    check(prob >= Fraction(1, 18), "good anchor failure")
                    checked += 1
                    exact += int(prob == safe/9)
                    lowest = min(lowest, prob)
                else:
                    outside += 1
                    failures += int(prob < Fraction(1, 18))
        states += value.cache_info().currsize
    check(count == 168 and tests == checked+outside and failures,
          "empty control or incomplete enumeration")
    return dict(monotone_events=count, states=states, games=tests,
                typical=checked, sharp_domination=exact,
                least_typical=str(lowest), failures_without_anchor_condition=failures)


def constants():
    # Compare powers exactly, clearing the fractional exponents.
    check(16**4 * 17**256 <= 2**(5*256-3*64), "fair tail")
    check(8**3 * 41**192 <= 48**192 >> 32, "biased tail")
    # 1+2^b/(2^(b-t)-1) is bounded by 6 and 64.
    check(171**4 > 8*100**4 and 14**2 < 2*10**2
          and 1+Fraction(171, 40) < 6, "first geometric sum")
    check(113**6 > 2*100**6 and 1029**24 < 2*1000**24
          and 1+Fraction(1130, 29) < 64, "second geometric sum")
    check(3**9 < 2**16, "exponent cost")
    # Square the single-measurement bound for the rank proof.
    for d in range(1, 65):
        check((1 << d)*25 <= (4 << d)**2, "square bound")
    return dict(fair_coverage=6, biased_coverage=64,
                exponent_interval=["9/8 * log2(3)", "2"])


if __name__ == "__main__":
    result = dict(completion=complete(), constants=constants())
    name = Path(__file__).with_suffix(".json")
    report = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if sys.argv[1:] == ["--write"]:
        name.write_text(report)
    check(name.read_text() == report, "stale completion certificate")
    print(result)
