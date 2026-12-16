"""Theorem 5.5. Shared comparison trees and exact sparse descriptions.

The inputs to every representation constructor consist solely of the
public target. Only compile_buckets uses the hidden cover for a YES check.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations

from reduction import Target, bits


# Hatami, Kulkarni and Pankratov, Example 6.3.2, with zero-based indices.
TRIPLES = tuple(tuple(int(i)-1 for i in t) for t in
                "134 125 145 234 235 126 136 246 356 456".split())
SUMMANDS = (tuple((1, (i,)) for i in range(6))
            + tuple((-1, pair) for pair in combinations(range(6), 2))
            + tuple((1, triple) for triple in TRIPLES))


def kushilevitz(word):
    """Value from the weight and the list of triples."""
    w = word.bit_count()
    if word < 0 or word >= 64:
        raise ValueError("six bits required")
    if w == 3:
        return int(tuple(bits(word)) in TRIPLES)
    return int(w in (1, 2, 6))


def aggregate(count, successes):
    """Apply a complete tree of six-input gates to a success mask."""
    if count < 1 or successes < 0 or successes.bit_length() > count:
        raise ValueError("invalid event count or mask")
    while count > 1:
        count = (count + 5)//6
        successes = sum(kushilevitz((successes >> (6*j)) & 63) << j
                        for j in range(count))
    return successes


def indicators(target, x):
    return sum(int(target.success(i, x)) << i for i in range(len(target.terms)))


def compile_buckets(target: Target, cover, combine, node_cap=1_000_000):
    """Keep just the winning buckets, checking comparisons only once.

    The input combine(mask) reads the set of distinct successes. All
    continuations count per occurrence, also when shared in memory.
    """
    def after_slots(events, branch):
        by_bucket = defaultdict(list)
        for j in events:
            by_bucket[j // target.bucket_size].append(j)

        def verify(groups, state):
            if not groups:
                return int(combine(state))
            i, *tail = groups
            common = target.bucket_bits[i]
            failure = verify(tail, state)

            def check_candidates(rest, mask):
                if not rest:
                    return verify(tail, mask) if mask != state else failure
                j, *more = rest
                coords = tuple(bits(target.terms[j].support & ~common))
                no = check_candidates(more, mask)
                yes = check_candidates(more, mask | (1 << j))

                def trie(words, depth):
                    if not words:
                        return no
                    if depth == len(coords):
                        return yes
                    k = coords[depth]
                    left = tuple(x for x in words if not x & (1 << k))
                    right = tuple(x for x in words if x & (1 << k))
                    return branch(k, trie(left, depth+1), trie(right, depth+1))
                return trie(tuple(target.words(j)), 0)

            result = check_candidates(by_bucket[i], state)
            for bit in bits(common):
                if target.bucket_wins[i] & (1 << bit):
                    result = branch(bit, failure, result)
                else:
                    result = branch(bit, result, failure)
            return result

        def eliminate(groups):
            for i, j in zip(groups, groups[1:]):
                if i // target.bucket_group == j // target.bucket_group:
                    return branch(target.bucket_pair[i, j],
                                  eliminate([b for b in groups if b != j]),
                                  eliminate([b for b in groups if b != i]))
            return verify(groups, 0)
        return eliminate(sorted(by_bucket))

    return target.compile_cover(cover, node_cap, after_slots=after_slots)


def multiply(left, right):
    """Product in the multilinear quotient, x_i^2=x_i."""
    result = defaultdict(int)
    for u, a in left.items():
        for v, b in right.items():
            result[u | v] += a*b
    return {mask: c for mask, c in result.items() if c}


def _gate(polys):
    result = defaultdict(int)
    for sign, subset in SUMMANDS:
        term = {0: sign}
        for j in subset:
            term = multiply(term, polys[j])
        for mask, coeff in term.items():
            result[mask] += coeff
    return {m: c for m, c in result.items() if c}


def event_polynomial(target, j):
    """Add literal products for pairwise disjoint local words."""
    result = defaultdict(int)
    for word in target.words(j):
        neg = target.terms[j].support ^ word
        sub = neg
        while True:
            result[word | sub] += (-1)**sub.bit_count()
            if not sub:
                break
            sub = (sub-1) & neg
    return {m: c for m, c in result.items() if c}


def real_polynomial(target):
    """Real multilinear polynomial of the balanced, aggregated bit."""
    polys = [event_polynomial(target, j) for j in range(len(target.terms))]
    while len(polys) > 1:
        polys.extend({} for _ in range(-len(polys) % 6))
        polys = [_gate(polys[j:j+6]) for j in range(0, len(polys), 6)]
    z = 1 << target.n
    result = defaultdict(int, polys[0])
    result[z] += 1
    for mask, c in polys[0].items():
        result[mask | z] -= 2*c
    return {m: c for m, c in result.items() if c}


def walsh(poly):
    """Normalized Walsh coefficients of the 0/1-valued target."""
    spectrum = defaultdict(Fraction)
    for mask, coeff in poly.items():
        weight = Fraction(coeff, 1 << mask.bit_count())
        sub = mask
        while True:
            spectrum[sub] += (-1)**sub.bit_count() * weight
            if not sub:
                break
            sub = (sub-1) & mask
    return {m: c for m, c in spectrum.items() if c}
