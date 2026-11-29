"""Restriction-norm bound for an ordinary rational-valued character table."""
from fractions import Fraction
from math import isqrt


def commutator_bound(rows, classes, order):
    """Columns are real integer valued, column 0 is the identity.
    classes is the index set of a normal subgroup. Return a normal subgroup
    containing its derived subgroup in every realization of the table.
    """
    size = {j: Fraction(order, sum(row[j]**2 for row in rows)) for j in classes}
    assert all(s.denominator == 1 for s in size.values())
    n = int(sum(size.values()))
    bound = set(classes)
    for row in rows:
        degree = row[0]
        norm = sum(size[j] * row[j]**2 for j in classes) / n
        weight = Fraction(degree**2, norm)
        assert weight.denominator == 1
        w = int(weight)
        candidates = [d for d in range(1, isqrt(w) + 1)
                      if w % (d*d) == 0 and n % d == 0 and degree*d % w == 0]
        assert candidates
        if candidates == [1]:
            bound.intersection_update(j for j in classes if row[j] == degree)
    return bound


if __name__ == "__main__":
    # S4 columns: identity, (12), (12)(34), (123), (1234).
    rows = [(1,1,1,1,1), (1,-1,1,1,-1), (2,0,2,-1,0),
            (3,1,-1,0,-1), (3,-1,-1,0,1)]
    subgroup = set(range(5))
    for expected in ({0,2,3}, {0,2}, {0}):
        subgroup = commutator_bound(rows, subgroup, 24)
        assert subgroup == expected
        print(sorted(subgroup))
