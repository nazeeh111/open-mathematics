"""Deterministic exact recovery from precomputed membership queries.

A Walsh term is (mask, rational coefficient) for the sign (-1)^f.
All colors, fields and query points are specified before the first label.
The recovered spectrum is converted to a binary multilinear polynomial
before compilation. No tree or DNF is an input to the learner.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def colors(n, K):
    """A map sequence good on every set of at most K+1 coordinates."""
    if K <= 0 or n <= 0:
        raise ValueError("positive parameters required")
    R = 16*K*K
    if n <= R:
        return n, (tuple(range(n)),)
    weights = [[1]*i for i in range(n)]
    columns = []
    for _ in range(R*n.bit_length()):
        assignment = []
        for row in weights:
            score = [0]*R
            for c, cost in zip(assignment, row):
                score[c] += cost
            c = min(range(R), key=score.__getitem__)
            for i, old in enumerate(assignment):
                if c == old:
                    row[i] *= 2
            assignment.append(c)
        columns.append(tuple(assignment))
    if max(max(row, default=0) for row in weights) > 1 << (4*n.bit_length()):
        raise ArithmeticError("large collision weight")
    return R, tuple(columns)


def modulo(n, p):
    while n.bit_length() >= p.bit_length():
        n ^= p << (n.bit_length()-p.bit_length())
    return n


@cache
def modulus(d):
    """First irreducible monic polynomial of degree d over GF(2)."""
    if d < 1:
        raise ValueError("empty field dimension")
    for poly in range((1 << d)+1, 2 << d, 2):
        if all(modulo(poly, v) for v in range(2, 1 << (d//2+1))):
            return poly
    raise ArithmeticError("no modulus")


def multiply(x, y, p):
    return modulo(sum_xor(x << i for i in bits(y)), p)


def sum_xor(terms):
    out = 0
    for v in terms:
        out ^= v
    return out


def field_dimension(m, k):
    # Strictly more than twice the root bound for every pair combined.
    return max(1, (2*(m-1)*comb(k, 2)).bit_length())


def projections(m, k):
    """Yield H_z^T y over all evaluation points and field-coordinate y."""
    d = field_dimension(m, k)
    p = modulus(d)
    for z in range(1 << d):
        axes = [0]*d
        a = 1
        for i in range(m):
            for j in bits(a):
                axes[j] |= 1 << i
            a = multiply(a, z, p)
        out = [0]
        for b in axes:
            out += [v ^ b for v in out]
        yield out


def transform(a):
    v = list(a)
    gap = 1
    while gap < len(v):
        for i in range(0, len(v), 2*gap):
            for j in range(i, i+gap):
                x, y = v[j], v[j+gap]
                v[j] = x+y
                v[j+gap] = x-y
        gap *= 2
    return v


def lift(word, pattern):
    return sum(1 << i for i, c in enumerate(pattern) if word >> c & 1)


def samples(m, k):
    for cube in projections(m, k):
        for shift in [0]+[1 << i for i in range(m)]:
            for y in cube:
                yield shift ^ y


def recover(m, k, value):
    """Majority of decoded lists. Erasures consume votes."""
    votes = Counter()
    total = 0
    for cube in projections(m, k):
        total += 1
        raw = transform(value(x) for x in cube)
        masks = {j: 0 for j, x in enumerate(raw) if x}
        if len(masks) > k:
            continue
        ok = True
        for i in range(m):
            other = transform(value(x ^ (1 << i)) for x in cube)
            if any(abs(a) != abs(b) for a, b in zip(raw, other)):
                ok = False
                break
            for j in masks:
                if raw[j] != other[j]:
                    masks[j] |= 1 << i
        if not ok or len(set(masks.values())) != len(masks):
            continue
        terms = tuple(sorted((s, Fraction(raw[j], len(cube))) for j, s in masks.items()))
        votes[terms] += 1
    if not votes or 2*max(votes.values()) <= total:
        raise ValueError("no strict majority, check the sparsity promise")
    return votes.most_common(1)[0][0]


def query_plan(n, degree, sparse=None, relevant=None):
    if min(n, degree) < 0:
        raise ValueError("negative promise")
    if not n or not degree:
        return 1, 1, ((0,)*n,), (0,)
    k = (1 << (2*degree-2)) if sparse is None else sparse
    K = degree*k if relevant is None else relevant
    m, patterns = colors(n, K)
    # At small projected dimensions the full cube can be cheaper.
    count = (m+1) << (2*field_dimension(m, k))
    projected = range(1 << m) if (1 << m) <= count else tuple(sorted(set(samples(m, k))))
    return m, k, patterns, tuple(sorted({lift(x, h) for h in patterns for x in projected}))


def support(terms):
    out = 0
    for u, _ in terms:
        out |= u
    return out


def spectrum(n, degree, oracle, sparse=None, relevant=None):
    m, k, patterns, points = query_plan(n, degree, sparse, relevant)
    table = {x: 1-2*oracle(x) for x in points}
    if not n or not degree:
        return ((0, Fraction(table[0])),)
    lists = []
    tallies = [0]*n
    for h in patterns:
        def value(y):
            return table[lift(y, h)]
        count = (m+1) << (2*field_dimension(m, k))
        if (1 << m) <= count:
            full = transform(value(i) for i in range(1 << m))
            item = tuple((s, Fraction(v, 1 << m)) for s, v in enumerate(full) if v)
        else:
            item = recover(m, k, value)
        lists.append(item)
        active = support(item)
        for i, c in enumerate(h):
            tallies[i] += (active >> c) & 1
    used = [i for i, v in enumerate(tallies) if 2*v > len(lists)]
    for h, terms in zip(patterns, lists):
        inverse = {h[i]: i for i in used}
        if len(inverse) == len(used):
            return tuple(sorted((sum(1 << inverse[j] for j in bits(mask)), c)
                                for mask, c in terms))
    raise ValueError("no injective map on the recovered variables")


def binary(terms):
    """Recover the ANF of the bit from the Walsh expansion of its sign."""
    counter = Counter({0: Fraction(1, 2)})
    for mask, weight in terms:
        sub = mask
        while True:
            counter[sub] -= weight * (-2)**sub.bit_count() / 2
            if not sub:
                break
            sub = (sub-1) & mask
    if any(x.denominator != 1 for x in counter.values()):
        raise ArithmeticError("noninteger coefficient")
    return frozenset(m for m, value in counter.items() if value % 2)


def restrict(poly, bit, value):
    q = {s for s in poly if not s & bit}
    if value:
        q ^= {s ^ bit for s in poly if s & bit}
    return frozenset(q)


def compile_tree(poly):
    """Branch on a maximal monomial and recursively compile both sides."""
    if not any(poly):
        return int(0 in poly)
    chosen = max(poly, key=lambda x: (x.bit_count(), -x))

    def block(p, mask):
        if not mask:
            return compile_tree(p)
        bit = mask & -mask
        return (bit.bit_length()-1, block(restrict(p, bit, 0), mask ^ bit),
                block(restrict(p, bit, 1), mask ^ bit))
    return block(poly, chosen)


def learn(n, w, oracle):
    return compile_tree(binary(spectrum(n, w, oracle)))
