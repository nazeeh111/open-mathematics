"""Audit direct Bell-code conditioning of the two-copy AME twirl."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

from bell_constraints import basis
from enumerator import D, N, two_copy


def coset_support_counts(shifted=False):
    """Projective Bell-stabilizer coset weights in physical Weyl support."""
    annihilators = []
    for p in (2, 3):
        columns = [tuple(x for pair in word for x in pair) for word in basis(p)]
        group = (
            form for form in product(range(p), repeat=8)
            if all(sum(x*y for x, y in zip(col, form)) % p == 0 for col in columns)
        )
        if shifted and p == 2:
            group = ((1-form[0], *form[1:]) for form in group)
        annihilators.append(tuple(group))
    counts = Counter()
    for a, b in product(*annihilators):
        weight = 2*sum(any(a[i:i+2] + b[i:i+2]) for i in range(0, 8, 2))
        counts[weight] += 1
    expected = {2: 1, 4: 3, 6: 135, 8: 1157} if shifted else {0: 1, 6: 140, 8: 1155}
    assert counts == expected
    return counts


def physical_weyl_weights():
    swap_probabilities, _ = two_copy()
    sectors = [q / (21**(N-k) * 15**k) for k, q in enumerate(swap_probabilities)]
    swap_coefficients = [
        sum((-1)**j * comb(k, j) * comb(N-k, i) * sectors[i+j]
            for i in range(N-k+1) for j in range(k+1)) / 2**N
        for k in range(N+1)
    ]
    return [
        sum(comb(N-w, size-w) * swap_coefficients[size] / D**size for size in range(w, N+1))
        for w in range(N+1)
    ]


def conditioned_moment():
    weights = physical_weyl_weights()
    denominator = sum(count * weights[w] for w, count in coset_support_counts().items())
    numerator = sum(count * weights[w] for w, count in coset_support_counts(True).items())
    assert denominator > 0
    result = numerator / denominator
    assert result == Fraction(4944551, 6438885565)
    return result


if __name__ == "__main__":
    print("Bell stabilizer physical support:", sorted(coset_support_counts().items()))
    print("Single-pair phase coset physical support:", sorted(coset_support_counts(True).items()))
    print("Conditioned expectation of a forbidden logical phase power:", conditioned_moment())
