"""Regression checks for restart budgets, horizon zero and a rare substitution tail."""
from fractions import Fraction
from json import dumps

import combined
from modules import Op
from orbits import OrbitGate
from separated import identify, substitute, trial
from trees import bits, ceil_log, demand, leaves, predict, summary


def ramp(x):
    return int(x & 30 == 30 or (x & 1 and x & 30 != 0))


def test():
    for fn in (trial, combined.trial):
        demand(fn(0, 1, Fraction(1, 2), lambda _: 1, 2) == 1, 'zero dimensions')
        t = fn(5, 10, Fraction(1, 2), ramp, 6)
        demand(summary(t) == (10, 5) and all(predict(t, x) == ramp(x) for x in range(32)),
               'redundant class budget')
    root, terminal, failure = identify(5, 10, ramp, 1)
    demand(failure is None and terminal and root.children == (1, 2, 4, 8, 16), 'outer gate')
    demand(substitute(root, terminal, 5, 0) == 0, 'zero horizon')
    print(dumps(dict(case='parameters', dimensions=[0, 5], budgets=[2, 6], horizon_zero=0),
                sort_keys=True), flush=True)

    # Replace the control with a conjunction of 800 bits. The four data
    # bits retain positions 1 through 4. A tree testing the conjunction
    # and then the OR or AND of the four data bits uses at most 4005 leaves.
    n = 804
    s = 5*801
    eps = Fraction(3, 4)
    cap = min(n, 3*(17*ceil_log(s) + ceil_log(1/eps)))
    ctrl = ((1 << n)-1) ^ 30
    mask = (1 << 800)-1
    conjunction = Op(tuple(bits(ctrl)), OrbitGate((mask,), tuple(bits(mask)), (mask,)))
    actual = Op((conjunction, *root.children[1:]), root.table)
    t = substitute(actual, terminal, n, cap)
    count, depth = summary(t)
    demand((count, depth) == (3066, 615), 'unrolled size')
    total = wrong = affected = 0
    for seen, ones, b in leaves(t):
        # Split completions by the value of the control, then count data
        # completions satisfying AND (control zero) or OR (control one).
        y = 1 << (ctrl & ~seen).bit_count()
        all_y = int((ctrl & seen) == (ctrl & ones))
        x = 1 << (30 & ~seen).bit_count()
        all_x = int((30 & seen) == (30 & ones))
        some_x = x-int(not (30 & ones))
        wins = (y-all_y)*all_x + all_y*some_x
        miss = x*y-wins if b else wins
        demand(not miss or seen.bit_count() == cap, 'error above the horizon')
        affected += int(miss != 0)
        wrong += miss
        total += x*y
    demand(total == 1 << n and affected == 5, 'volume accounting')
    demand(wrong == (1 << (n-615)) + 7*(1 << (n-803)), 'rare error')
    print(dumps(dict(case='substitution', n=n, comparison=s, leaves=count, depth=depth,
                     affected=affected, wrong=str(wrong)), sort_keys=True), flush=True)


if __name__ == '__main__':
    test()
