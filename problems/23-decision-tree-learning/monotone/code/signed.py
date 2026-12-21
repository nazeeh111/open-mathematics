"""Randomized unate extension by observing pivotal edges.

Draws from rng.getrandbits are taken to be independent and uniform in
the theorem. Tests provide seeded randomness for reproducibility.
"""
from math import ceil
from learner import proper, require


def relabel(tree, negative):
    tasks = [(tree, False)]
    output = []
    while tasks:
        node, combine = tasks.pop()
        if combine:
            right, left = output.pop(), output.pop()
            if negative >> node & 1:
                left, right = right, left
            output.append((node, left, right))
        elif type(node) is bool:
            output.append(node)
        else:
            i, l, r = node
            tasks.extend(((i, True), (r, False), (l, False)))
    require(len(output) == 1)
    return output[0]


def signs(n, trials, oracle, rng):
    known = negative = calls = 0
    for _ in range(trials):
        if known == (1 << n)-1:
            break
        x = rng.getrandbits(n)
        base = bool(oracle(x))
        calls += 1
        for j in range(n):
            b = 1 << j
            if known & b:
                continue
            other = bool(oracle(x ^ b))
            calls += 1
            if other != base:
                known |= b
                if bool(x & b) != base:
                    negative |= b
    return known, negative, calls


def unate(n, s, eps, oracle, rng):
    """Learn an ordinary tree for a read-once formula with signed inputs."""
    require(n >= 0 and s >= 1 and 0 < eps <= 1)
    trials = ceil(3*n / eps)
    known, negative, used = signs(n, trials, oracle, rng)
    pinned = rng.getrandbits(n) & ~known

    def monotone(x):
        return oracle(((x ^ negative) & known) | pinned)

    tree, stats, calls = proper(n, s, eps/2, monotone)
    return relabel(tree, negative), stats, used+calls
