"""Exact split-moment constraints for the order-32 binary stabilizer."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod

from five_check_code import bracket, pauli
from split_purity import N, SWAP, inventories, known, representative, tensor, transform_row


def stabilizer():
    return tuple(pauli(a, u, v) for a, u, v in product(range(8), range(2), range(2)))


def binary_purity(s):
    return sum(Q(comb(N-(x|z).bit_count(), s-(x|z).bit_count()), comb(N, s)*2**s)
               for x,z in stabilizer() if (x|z).bit_count() <= s)


def prescribed(rep):
    original = known(rep)
    values = set() if original is None else {original}
    for a, b, c, d in (rep, rep[::-1]):
        if b+d == 0:
            values.add(binary_purity(c))
        if c+d == 0 and b >= 7:
            values.add(Q(1, 8*3**(8-b)))
    assert len(values) <= 1
    return next(iter(values), None)


def rows():
    types = list(inventories(N))
    free = sorted({representative(t) for t in types if prescribed(t) is None})
    inequalities = []
    for name, transform in (
        ('swap', tensor(SWAP, SWAP)),
        ('ppt', tensor(((2, -1), (0, 3)), ((3, -1), (0, 8)))),
    ):
        for t in types:
            coefficients = transform_row(t, transform)
            constant = sum((prescribed(rep)*coef for rep, coef in coefficients.items()
                            if prescribed(rep) is not None), Q(0))
            vector = tuple(coefficients[rep] for rep in free)
            inequalities.append(((name, t), constant, vector))
    def equality(lhs, rhs, factor):
        coefficients = {k: 0 for k in free}
        constant = Q(0)
        for inventory, multiplier in [(lhs, Q(1)), (rhs, -factor)]:
            rep = representative(inventory)
            value = prescribed(rep)
            if value is not None:
                constant += multiplier*value
            else:
                coefficients[rep] += multiplier
        vector = tuple(coefficients[k] for k in free)
        inequalities.append((("code", lhs), constant, vector))
        inequalities.append((("code negative", lhs), -constant, tuple(-x for x in vector)))

    for a, b, c, d in types:
        s, t = c+d, b+d
        if 0 < s <= 2:
            equality((a,b,c,d), (N-t,t,0,0), Q(1,2**s))
        if N-2 <= s < N:
            equality((a,b,c,d), (0,0,N-t,t), binary_purity(s)*8)
    return free, inequalities


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def logical_supports():
    code = stabilizer()
    weights = defaultdict(Counter)
    for x, z in product(range(256), repeat=2):
        if all(not bracket((x,z), w) for w in code):
            label = min((x^u,z^v) for u,v in code)
            weights[label][x|z] += 1
    assert len(weights) == 64
    return weights


def support_columns():
    # A logical label and exact trit support contributes one nonnegative sum
    # of squared expectations, replicated at all its binary representatives.
    types = tuple(inventories(N))
    profiles = logical_supports()
    full = range(256)
    full_counts = tuple(mask.bit_count() for mask in full)
    choices = {
        (r,s,t,d): tuple(choose(s-u,d-u)*choose(N-s-r+u,t-d-r+u) for u in range(s+1))
        for r in range(9) for s in range(9) for t in range(9)
        for d in range(min(s,t)+1)
    }
    physical_multiplicity = {}
    for label, supports in profiles.items():
        physical_multiplicity[label] = tuple(
            sum(value for source, value in supports.items() if not (source&~s))
            for s in full
        )

    for mask in full:
        represented = {label for label, n in physical_multiplicity.items() if n[mask]}
        if full_counts[mask] <= 2:
            assert represented == {(0,0)}
        if full_counts[mask] >= 6:
            assert len(represented) == 64

    def inventory_weights(label, support):
        r = full_counts[support]
        counts = [[0]*(s+1) for s in range(9)]
        for mask, n in enumerate(physical_multiplicity[label]):
            if n:
                counts[full_counts[mask]][full_counts[mask&support]] += n
        return tuple(sum(x*y for x,y in zip(counts[c+d], choices[r,c+d,b+d,d]))
                     for a,b,c,d in types)

    zero = (0,0)
    forbidden_counts = Counter()
    columns = set()
    base = inventory_weights(zero, 0)
    for label, supports in profiles.items():
        for support in range(1, 256):
            if any(full_counts[s|support] <= 4 for s in supports):
                forbidden_counts[support] += 1
            else:
                columns.add(inventory_weights(label,support))
    expected = (0, 64, 61, 32, 8, 0, 0, 0, 0)
    assert all(forbidden_counts[support] == expected[full_counts[support]]
               for support in range(1, 256))
    scales = tuple(2**(c+d)*3**(b+d)*factorial(N) // prod(factorial(k) for k in (a,b,c,d))
                   for a,b,c,d in types)
    return types, scales, base, sorted(columns)


def moment_equalities(free, types, scales, base, columns):
    equations = []
    for i, t in enumerate(types):
        rep = representative(t)
        scale = scales[i]
        constant = Q(base[i],scale)
        fixed = prescribed(rep)
        if fixed is not None:
            constant -= fixed
        left = tuple(-int(k==rep) for k in free)
        right = tuple(Q(col[i],scale) for col in columns)
        equations.append((constant,left+right))
    return equations


def verify_certificate():
    free, inequalities = rows()
    types, scales, base, columns = support_columns()
    witness = (
        (0, 968345, 88), (1, 5365241, 594), (2, 33555, 88),
        (3, 375977, 33), (4, 30303, 11), (5, 618905, 99),
        (6, 231, 1), (7, 1333675, 792), (9, 2636333, 792),
        (11, 19754, 11), (12, 393295, 396), (13, 290465, 396),
        (14, 1435, 11), (16, 19243, 36), (17, 19243, 36),
        (18, 3199, 198), (19, 2128, 11), (23, 74893, 198),
        (24, 27055, 44), (25, 8519, 108), (26, 840, 11),
        (28, 103915, 792), (30, 60557, 792), (32, 20069, 396),
        (36, 12691, 198), (39, 161, 12), (45, 56, 33), (46, 2548, 297),
    )
    assert len(columns) == 47 and len(free) == 45
    coefficients = [Q(0)]*len(columns)
    for i, numerator, denominator in witness:
        coefficients[i] = Q(numerator,denominator)
    assert min(coefficients) >= 0
    moments = {
        t: (base[i] + sum(w*column[i] for w, column in zip(coefficients,columns))) / Q(scales[i])
        for i, t in enumerate(types)
    }
    vector = [moments[t] for t in free]
    assignment = vector + coefficients
    for constant, row in moment_equalities(free,types,scales,base,columns):
        assert constant + sum(a*b for a,b in zip(row,assignment)) == 0
    for label, constant, row in inequalities:
        assert constant + sum(a*b for a,b in zip(row,vector)) >= 0, label
    print("binary subsystem purities:", *(str(binary_purity(s)) for s in range(9)))
    print(f"exact feasible witness: {len(free)} moments, {len(columns)} support columns, {len(inequalities)} inequalities")


if __name__ == "__main__":
    verify_certificate()
