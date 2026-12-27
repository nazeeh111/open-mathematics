"""Constructive elimination of witness bits in an ordinary tree.

A promise on each accepting control word supplies the arity. No witness
and no list of relevant variables for an individual word is given.
"""
from collections import Counter
from functools import cache
from itertools import combinations

from sections import subsets
from trees import Node, bits, demand, summary, unfold


@cache
def universal(mask, arity):
    """Greedy conditional expectations, with probabilities scaled to integers."""
    positions = tuple(bits(mask))
    width = min(arity, len(positions))
    if width == len(positions):
        return tuple(subsets(mask))
    pending = []
    for subset in combinations(positions, width):
        part = sum(subset)
        pending.extend((part, a) for a in subsets(part))
    words = []
    while pending:
        fixed = word = 0
        for i in positions:
            score = [0, 0]
            for part, a in pending:
                if part & i and not (a ^ word) & fixed & part:
                    score[int(bool(a & i))] += 1 << (part & fixed).bit_count()
            if score[1] > score[0]:
                word |= i
            fixed |= i
        remaining = [(p, a) for p, a in pending if word & p != a]
        demand((len(pending)-len(remaining))*(1 << width) >= len(pending),
               'insufficient progress')
        words.append(word)
        pending = remaining
    return tuple(words)


def predictions(tree):
    """Predict the larger rank. On ties predict zero."""
    stack = [(tree, False)]
    rank, guess = {}, {}

    def size(t):
        return rank[id(t)] if isinstance(t, Node) else 0

    while stack:
        t, ready = stack.pop()
        if isinstance(t, Node):
            if not ready:
                stack.extend(((t, True), (t.high, False), (t.low, False)))
            else:
                a, b = size(t.low), size(t.high)
                rank[id(t)] = max(a, b) + (a == b)
                guess[id(t)] = int(b > a)
    return size(tree), guess


def project(tree, hidden, arity, stats=None):
    """Output an ordinary tree computing the existential projection.

    A short positive certificate is required only when the section is
    nonzero. Replaying a decision from its start keeps output state small.
    """
    demand(hidden >= 0 and arity >= 1, 'bad projection parameters')
    count, depth = summary(tree)  # also checks freshness and sharing
    rank, guesses = predictions(tree)
    info = Counter(input_leaves=count, input_depth=depth, input_rank=rank)

    def step(state):
        fixed, ones = state
        seen = runs = actual = 0
        for _ in range(arity+1):
            old = seen
            for y in universal(old, arity):
                runs += 1
                t = tree
                wrong = 0
                while isinstance(t, Node):
                    bit = t.bit
                    if not bit & (hidden | fixed):
                        return bit, (fixed | bit, ones), (fixed | bit, ones | bit)
                    guess = guesses[id(t)]
                    if bit & hidden:
                        seen |= bit
                        reply = int(bool(y & bit)) if old & bit else 1-guess
                    else:
                        reply = int(bool(ones & bit))
                    wrong += reply != guess
                    t = t.high if reply else t.low
                demand(wrong <= rank, 'comparison rank')
                actual += wrong
                if t:
                    break
            info['max_runs'] = max(info['max_runs'], runs)
            info['max_seen'] = max(info['max_seen'], seen.bit_count())
            info['max_wrong_with_replays'] = max(actual, info['max_wrong_with_replays'])
            demand(seen.bit_count() <= runs*rank, 'too many new bits')
            if t:
                return 1
        return 0

    out = unfold((0, 0), step)
    size, height = summary(out)
    result, _ = predictions(out)
    demand(result <= rank*info['max_runs'] and height <= depth*info['max_runs'], 'cost')
    info.update(leaves=size, depth=height, rank=result)
    if stats is not None:
        stats.update(info)
    return out
