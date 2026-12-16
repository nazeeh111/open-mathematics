"""The explicit DNF and binary-polynomial variants in Section 5.

A conjunction is (mask, value), a monomial is the mask of its factors.
Listings of coordinates, words, and numbers start with the low bit.
"""
from itertools import combinations
from fractions import Fraction

from reduction import Target, Branch, ceil_div


def cubes(target: Target):
    return tuple((term.support, x) for j, term in enumerate(target.terms)
                 for x in target.words(j))


def union_value(formula, x):
    return int(any(x & mask == value for mask, value in formula))


def overlap_cap(target: Target):
    """All events must have an owner for the elimination count."""
    if any(not t.rows for t in target.terms):
        raise ValueError("uncovered event, check for an empty input relation")
    p = ceil_div(len(target.lists), target.cluster)
    clusters = ceil_div(len(target.bucket_bits), target.bucket_group)
    return min(p * max(map(len, target.lists)), clusters * target.bucket_size)


def intersection_width(target: Target):
    """Bound the joint support of simultaneously satisfied local words."""
    before = max((event.support & ~target.bucket_bits[j // target.bucket_size]).bit_count()
                 for j, event in enumerate(target.terms))
    clusters = ceil_div(len(target.bucket_bits), target.bucket_group)
    bucket_bound = clusters * (target.bucket_group + target.bucket_size*before)
    return min(overlap_cap(target)*target.W, bucket_bound)


def union_mass(target: Target):
    """Exact count by bounded-order inclusion-exclusion over the local words."""
    cap = overlap_cap(target)
    patterns = cubes(target)
    r = intersection_width(target)
    count = 0
    for k in range(1, min(cap, len(patterns)) + 1):
        sign = 1 if k & 1 else -1
        for selected in combinations(patterns, k):
            fixed = values = 0
            for mask, val in selected:
                if (val ^ values) & mask & fixed:
                    break
                fixed |= mask
                values |= val
            else:
                count += sign << (r - fixed.bit_count())
    return Fraction(count, 1 << r)


def _lengths(r, numerator, index_bits=None):
    """Index zero-probability events with masses 2^-i from the binary expansion."""
    if not 1 <= r or not 0 <= numerator < (1 << r):
        raise ValueError("need a dyadic probability below one")
    c = min(r.bit_length(), r-numerator.bit_length()) if index_bits is None else index_bits
    if (not 0 <= c <= r or numerator >= (1 << (r-c))
            or numerator.bit_count() > (1 << c)):
        raise ValueError("numerator is too large or too dense for this index")
    valid = tuple(r-i-c for i in reversed(range(numerator.bit_length()))
                  if numerator >> i & 1)
    return c, valid


def _interval(lo, hi, c):
    """Disjoint binary prefixes partitioning the half-open interval [lo, hi)."""
    while lo < hi:
        size = min(lo & -lo or 1 << c, 1 << ((hi-lo).bit_length()-1))
        yield ((1 << c)-size, lo)
        lo += size


def mixture_dnf(r, numerator, index_bits=None):
    """A width-(c+1) DNF with mass 1 - numerator/2^r.

    The high c bits index a prefix length, the low r-c bits contain data.
    A zero requires a valid index and a prefix of the specified length
    consisting entirely of ones. Invalid indices produce one.
    """
    c, lengths = _lengths(r, numerator, index_bits)
    offset = r-c
    terms = [(mask << offset, value << offset)
             for mask, value in _interval(len(lengths), 1 << c, c)]
    first = 0
    for bit in range(offset):
        while first < len(lengths) and lengths[first] <= bit:
            first += 1
        for mask, value in _interval(first, len(lengths), c):
            terms.append(((mask << offset) | (1 << bit), value << offset))
    return tuple(terms)


def mixture_tree(r, numerator, index_bits=None):
    """A depth-r ordinary tree for the dyadic mixture."""
    c, lengths = _lengths(r, numerator, index_bits)

    def lookup(index, depth):
        if depth == c:
            if index >= len(lengths):
                return 1
            node = 0
            for bit in reversed(range(lengths[index])):
                node = Branch(bit, 1, node)
            return node
        return Branch(r-depth-1, lookup(2*index, depth+1), lookup(2*index+1, depth+1))
    return lookup(0, 0)


def balance_dnf(target: Target, *, index_bits=None):
    """Place the selector after the raw coordinates and the mixture last."""
    r = intersection_width(target)
    mass = union_mass(target)
    numerator = mass * (1 << r)
    if numerator.denominator != 1:
        raise ArithmeticError("denominator exceeds intersection width")
    control = mixture_dnf(r, int(numerator), index_bits)
    z = 1 << target.n
    offset = target.n + 1
    terms = [(mask | z, val) for mask, val in cubes(target)]
    terms.extend(((mask << offset) | z, (val << offset) | z) for mask, val in control)
    return offset + r, tuple(terms)


def binary_polynomial(target: Target):
    """Algebraic normal form of the parity variant including a balancing bit."""
    terms = {1 << target.n}
    for mask, val in cubes(target):
        negated = mask ^ val
        sub = negated
        while True:
            terms.symmetric_difference_update((val | sub,))
            if not sub:
                break
            sub = (sub - 1) & negated
    return tuple(sorted(terms))


def polynomial_value(monomials, x):
    return sum(x & m == m for m in monomials) & 1
