#!/usr/bin/env python3
"""Direct determinant search at energy <= 10 with no span assumption.

States are pending coefficient residues at every future position. Every
nonempty solution decomposes at full returns to zero. A sequence of n zero
inputs clears all pending coefficients, so the recursion is finite.
"""
from collections import Counter
from math import isqrt
from binary import unpack, inputs, concat, check_binary, hits


def first_returns(f, d):
    x, y = f
    n, limit = len(x), 2*d
    zero = (0,) * (n-1)
    options = [[] for _ in range(d)]
    for a in range(-isqrt(limit), isqrt(limit)+1):
        for b in range(-isqrt(limit-a*a), isqrt(limit-a*a)+1):
            cost = a*a+b*b
            pending = tuple((u*b-v*a) % d for u, v in zip(x, y))
            options[-pending[0] % d].append((a, b, cost, pending[1:]))
    visits = 0
    answers = []

    def go(state, remaining, history):
        nonlocal visits
        visits += 1
        for a, b, cost, delta in options[state[0]]:
            if cost > remaining or not history and not cost:
                continue
            residual = tuple((p+q) % d for p, q in zip(state[1:]+(0,), delta))
            if residual == zero:
                answers.append((limit-remaining+cost, history+[(a, b)]))
            elif cost < remaining:
                go(residual, remaining-cost, history+[(a, b)])
    go(zero, limit, [])
    return visits, answers


def test():
    g = unpack("+++++-+--+"), unpack("++--+++-+-")
    f = concat(g)
    check_binary(f)
    assert f in inputs(20)
    visits, answers = first_returns(f, 5)
    print("Concatenated length-20 example. States visited", visits, "first returns", answers, flush=True)
    assert not answers
    for n in (10, 20):
        counts, visited = Counter(), 0
        for x, y in inputs(n):
            if x[0] != 1 or y[0] != 1:
                continue
            visits, answers = first_returns((x, y), 5)
            visited += visits
            counts[len(answers)] += 1
            assert all(cost == 10 for cost, _ in answers)
            assert len(answers) == len(hits((x, y), 5))
            for _, solution in answers:
                assert all(abs(a) == abs(b) <= 1 for a, b in solution)
        print(n, "normalized inputs by first returns", dict(counts), "states visited", visited, flush=True)


if __name__ == "__main__":
    test()
