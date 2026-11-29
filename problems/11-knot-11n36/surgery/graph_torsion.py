"""Exact graph-manifold torsion identity in the cyclic group ring."""
from collections import Counter

from torsion import CANDIDATE

ORDER = 67


def multiply(first, second):
    result = Counter()
    for i, a in first.items():
        for j, b in second.items():
            result[(i+j) % ORDER] += a*b
    return result


def product_of_differences(exponents):
    result = {0: 1}
    for exp in exponents:
        result = multiply(result, {exp % ORDER: 1, 0: -1})
    return result


def main():
    # A graph character sends the central regular fiber to 10. The
    # regular fibers in the left and right trefoil exteriors go to 12,60.
    # Each exceptional core has class regular_fiber / multiplicity.
    numerator = (10, 12, 60)
    denominator = (5, 6, 4, 30, 20)
    u = 12
    delta = {0: CANDIDATE[0]}
    for i, a in enumerate(CANDIDATE[1:], 1):
        delta[i*u % ORDER] = delta[-i*u % ORDER] = a
    left = product_of_differences((*numerator, u, -u))
    right = multiply({42: -1}, multiply(delta, product_of_differences(denominator)))
    assert all(left[i] == right[i] for i in range(ORDER))
    print("Exact torsion identity verified in Z[t]/(t^67-1).")

    t0 = sum(i*a for i, a in enumerate(CANDIDATE))
    a2 = sum(i*i*a for i, a in enumerate(CANDIDATE))
    nonzero = [a for a in CANDIDATE if a]
    assert all(a*b == -1 for a, b in zip(nonzero, nonzero[1:]))
    assert CANDIDATE[-2:] == [-1, 1]
    assert (len(CANDIDATE)-1, t0, a2) == (24, 8, 172)
    print("Degree, V0 and a2:", len(CANDIDATE)-1, t0, a2)


if __name__ == "__main__":
    main()
