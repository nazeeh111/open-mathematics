"""Exact membership-query learner via mixed binary differences.

The only information on the target is the oracle callback and the
promised bounds d on binary degree and c on block sensitivity on one
side. A leaf is 0 or 1. An internal node is (index, left, right).
Inputs are integers with coordinate 0 in the least significant bit.
"""
from secrets import randbits as secure_bits


def sample_count(n, d):
    return (2*n+n*d+2) << d


def variation(n, d, oracle, sample):
    """Grow an inclusion-maximal support, testing extensions on one pool."""
    selected = []
    flips = [0]
    for _ in range(d):
        for i in range(n):
            bit = 1 << i
            if i in selected:
                continue  # a repeated binary difference is zero
            for x in sample:
                derivative = 0
                for y in flips:
                    derivative ^= oracle(x ^ y) ^ oracle(x ^ y ^ bit)
                if derivative:
                    break
            else:
                continue
            selected.append(i)
            flips += [y | bit for y in flips]
            break
        else:
            break
    return selected


def learn(n, d, c, oracle, randbits=secure_bits):
    """One run with success at least 3/4 on promise, no formula provided."""
    if min(n, d, c) < 0:
        raise ValueError("negative parameter")
    d, c = min(n, d), min(n, c)
    sample = [randbits(n) for _ in range(sample_count(n, d))] if d and c else []
    memo = {}

    def ask(x):
        if x not in memo:
            v = oracle(x)
            if v not in (0, 1):
                raise ValueError("membership query returned a non-bit")
            memo[x] = int(v)
        return memo[x]

    def solve(mask, value, left):
        if not left or not d:
            return ask(value)

        def restricted(x):
            return ask((x & ~mask) | value)
        block = variation(n, d, restricted, sample)
        if not block:
            return ask(value)
        if any(mask >> i & 1 for i in block):
            raise ArithmeticError("derivative on a pinned bit")

        def fill(k, fixed, word):
            if k == len(block):
                return solve(fixed, word, left-1)
            i = block[k]
            bit = 1 << i
            return (i, fill(k+1, fixed | bit, word), fill(k+1, fixed | bit, word | bit))
        return fill(0, mask, value)
    return solve(0, 0, c)


def run(tree, x):
    while isinstance(tree, tuple):
        tree = tree[1+((x >> tree[0]) & 1)]
    return tree


def size_depth(tree):
    if type(tree) is int and tree in (0, 1):
        return 1, 0
    a, d = size_depth(tree[1])
    b, e = size_depth(tree[2])
    return a+b, 1+max(d, e)
