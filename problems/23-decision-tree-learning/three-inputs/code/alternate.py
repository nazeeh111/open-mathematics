"""Ordinary tree output for a Boolean combination of monotone k-DNFs.

Give the learner only n, eps, a membership oracle and an upper bound b
on the width of all alternation thresholds of all restrictions. For q
increasing k-DNFs and any Boolean rule, b=q*k works. No term lists or
subcube expansion are needed. This is a separate model from learner.py.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations

from intervals import bits, require, run
from recover import covers
from core import Oracle


def thresholds(f, ones, free, b):
    """Longest-chain counts on small sets, with their upward generators."""
    heights, values, terms = {}, {}, []
    seq = list(bits(free))
    for k in range(min(b, len(seq))+1):
        for coords in combinations(seq, k):
            z = sum(coords)
            values[z] = f(ones | z)
            best = max((heights[z ^ i]+int(values[z ^ i] != values[z]) for i in coords),
                       default=0)
            heights[z] = best
            if best > len(terms):
                require(best == len(terms)+1)
                terms.append([])
            if best and all(heights[z ^ i] < best for i in coords):
                terms[best-1].append(z)
    return tuple(tuple(a) for a in terms)


def preceding(free, layers):
    """Maximal points of the penultimate level, returned as zero masks."""
    top = layers[-1]
    rows = set()
    for p in layers[-2] if len(layers) > 1 else (0,):
        reduced = {e & ~p for e in top}
        if 0 in reduced:
            continue
        # The cap exceeds any possible list. The enumerator stops upon
        # exhaustion, and its work is polynomial for fixed width.
        rows.update(run(covers(free ^ p, reduced, 1 << free.bit_count())))
    require(rows)
    return tuple(sorted(rows))


def scan(f, n, b, depth, stats):
    def visit(ones, free, steps, old, top, rows):
        if top:
            rows = tuple(z for z in rows if not z & ones)
            if not rows or not any(e & ~(ones | free) == 0 for e in top):
                top = None
        if not top:
            layers = thresholds(f, ones, free, b)
            require(old is None or len(layers) < old)
            if not layers:
                return f(ones), 0
            stats["stages"] += 1
            stats["changes"] = max(stats["changes"], len(layers))
            top = layers[-1]
            rows = preceding(free, layers)
            old = len(layers)
            stats["largest_cover"] = max(stats["largest_cover"], len(rows))
        if not steps:
            return False, 1
        freq = Counter(i for z in rows for i in bits(z & free))
        i = max(freq, key=lambda j: (freq[j], -j))
        require(b*freq[i] >= len(rows))
        lo, u = yield visit(ones, free ^ i, steps-1, old, top, rows)
        hi, v = yield visit(ones | i, free ^ i, steps-1, old, top, rows)
        return (i, lo, hi), u+v

    tree, unresolved = run(visit(0, (1 << n)-1, depth, None, None, ()))
    return tree, Fraction(unresolved, 1 << depth)


def learn_combination(n, eps, oracle, b):
    """Double the trial depth until the exact unresolved mass is small."""
    require(0 < eps < 1 and b >= 1 and n >= 0)
    f = Oracle(oracle)
    depth = min(n, 1)
    tries = 0
    while True:
        stats = Counter()
        tree, mass = scan(f, n, b, depth, stats)
        tries += 1
        if mass <= eps:
            return tree, dict(queries=len(f.cache), depth=depth, trials=tries,
                              unresolved=(mass.numerator, mass.denominator), **stats)
        require(depth < n)
        depth = min(2*depth, n)
