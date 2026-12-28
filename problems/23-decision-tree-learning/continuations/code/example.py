"""Two increasing functions where charging more than one support helps.

Run this file from its directory to learn the 26-bit target. An optional
argument 'tree' sends the expanded tree to standard output.
"""
from fractions import Fraction
import json
import sys

from learn import learn
from trees import demand, leaves, Node


def majority(x, y, z):
    return int(x+y+z >= 2)


def gate(i, g, y, a, b):
    if i.bit_count() != 2:
        return int(i.bit_count() >= 3)
    return {3: majority(g, y, a), 5: g & (y | b), 6: majority(g, y, b),
            9: a | b, 10: g & y & a, 12: majority(g, y, b)}[i]


def small(i, g, y, a, b):
    return (g & y & a, a & (g | b), g | b, g | y | b)[i]


def any_full(x, start, end):
    return int(any((x >> j) & 3 == 3 for j in range(start, end, 2)))


def each_met(x, start, end):
    return int(all((x >> j) & 3 for j in range(start, end, 2)))


def target(x):
    return gate(x >> 22, any_full(x, 0, 8), each_met(x, 8, 12),
                any_full(x, 12, 18), each_met(x, 18, 22))


def verify(tree, n, label):
    volume = count = 0
    for seen, high, answer in leaves(tree):
        demand(not seen >> n, 'out-of-bounds probe')
        extreme = high if answer else high | (((1 << n)-1) ^ seen)
        demand(label(extreme) == answer, 'wrong answer at leaf extreme')
        count += 1
        volume += 1 << (n-seen.bit_count())
    demand(volume == 1 << n, 'volume mismatch')
    return count, volume


def example():
    seen = set()

    def query(x):
        demand(0 <= x < 1 << 26 and x not in seen, 'invalid query')
        seen.add(x)
        return target(x)

    # A pair gives one terminating and two continuing branches.
    # Consecutive pairs in a block cost 2^(p+1)-1 leaves.
    # Every address needs at most three of these four blocks.
    tree, log = learn(26, 16*31*15*7, Fraction(1, 8), query)
    count, volume = verify(tree, 26, target)
    demand(count == log['leaves'] and len(seen) == log['queries'], 'counts')
    return tree, dict(log, words=volume)


def encode(tree):
    if not isinstance(tree, Node):
        return tree
    return [tree.bit.bit_length()-1, encode(tree.low), encode(tree.high)]


if __name__ == '__main__':
    t, info = example()
    if sys.argv[1:] == ['tree']:
        print(json.dumps(encode(t), separators=(',', ':')))
    else:
        print(json.dumps(info, sort_keys=True, indent=2))
