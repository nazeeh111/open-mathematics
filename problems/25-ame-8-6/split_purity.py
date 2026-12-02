"""Two-copy purity relaxation for a common qubit/trit splitting of eight sites."""

from collections import Counter
from fractions import Fraction
from math import factorial, prod

N = 8
SWAP = ((1, 1), (1, -1))


def inventories(total, slots=4):
    if slots == 1:
        yield (total,)
    else:
        for count in range(total + 1):
            yield from ((count,) + tail for tail in inventories(total-count, slots-1))


def tensor(left, right):
    return tuple(tuple(x*y for x in row_l for y in row_r) for row_l in left for row_r in right)


def representative(word):
    return min(word, word[::-1])


def known(rep):
    for a, b, c, d in (rep, rep[::-1]):
        if b+c+d <= 4:
            return Fraction(1, 2**(c+d)*3**(b+d))
    return None


def transform_row(types, transform):
    polynomial = {0: 1}
    for row, multiplicity in zip(transform, types):
        for _ in range(multiplicity):
            product = Counter()
            for word, coefficient in polynomial.items():
                for i, factor in enumerate(row):
                    product[word + (1 << (4*i))] += coefficient * factor
            polynomial = {k: v for k, v in product.items() if v}
    coefficients = Counter()
    for word, coefficient in polynomial.items():
        rep = representative(tuple((word >> (4*i)) & 15 for i in range(4)))
        coefficients[rep] += coefficient
    return coefficients


def rows_and_target():
    types = list(inventories(N))
    free = sorted({representative(t) for t in types if known(t) is None})
    target = tuple(int(rep == representative((0, 0, N, 0))) for rep in free)
    rows = []
    for name, transform in (
        ('swap', tensor(SWAP, SWAP)),
        ('ppt', tensor(((2, -1), (0, 3)), ((3, -1), (0, 8)))),
    ):
        for t in types:
            coefficients = transform_row(t, transform)
            constant = sum((known(rep)*coef for rep, coef in coefficients.items()
                            if known(rep) is not None), Fraction(0))
            vector = [coefficients[rep] for rep in free]
            if not any(vector):
                assert constant >= 0
                continue
            rows.append(((name, t), constant, vector))
    return rows, target


def weight(name, t):
    a, b, c, d = t
    multiplicity = factorial(N) // prod(factorial(k) for k in t)
    if name == "swap" and a+b <= 1 and (b+c) % 2 == 0:
        return Fraction(multiplicity, 512 * 2**(a+b))
    if name == "ppt" and a+b in (1, 2) and d <= 3:
        rank = 24**a * 3**b * 8**c
        return Fraction(32 * 3**(2-a-b) * multiplicity * rank, 144**N)
    return Fraction(0)


def verify_dual(rows, target):
    weighted = [(weight(*label), c, v) for label, c, v in rows if weight(*label)]
    assert len(weighted) == 33
    assert all(w > 0 for w, _, _ in weighted)
    for i, component in enumerate(target):
        assert sum(w*v[i] for w, _, v in weighted) == -component
    bound = sum(w*c for w, c, _ in weighted)
    assert bound == Fraction(3, 16)
    return bound


def verify_primal(rows, target):
    # Coordinates follow the lexicographic list of unknown, complement-reduced
    # inventories in rows_and_target.
    numerators_and_denominators = (
        (655, 72576), (1, 48), (1, 16), (3, 16), (1, 162),
        (655, 145152), (1, 96), (1, 32), (1, 108), (1, 324),
        (655, 290304), (1, 192), (1, 72), (1831, 362880), (22741, 8709120),
        (355, 145152), (1, 48), (1, 144), (571, 181440), (12661, 4354560),
        (17, 448), (17, 1344), (17, 4032), (3, 64), (1, 64),
        (3, 32), (655, 145152), (1, 96), (1, 32), (1, 324),
        (655, 290304), (1, 192), (1, 216), (1831, 1088640), (661, 362880),
        (1, 144), (1831, 725760), (125417, 69672960), (17, 1344), (17, 4032),
        (1, 64), (655, 290304), (1, 192), (18175, 10450944), (2029, 1244160),
        (5191, 2177280), (194071, 156764160), (17, 4032), (967, 580608), (94187, 69672960),
    )
    values = [Fraction(*pair) for pair in numerators_and_denominators]
    assert len(values) == len(target) == 50
    for _, constant, vector in rows:
        assert constant + sum(x*v for x, v in zip(values, vector)) >= 0
    objective = sum(x*v for x, v in zip(values, target))
    assert objective == Fraction(3, 16)
    return objective


def fourier_normalization_control():
    for dim in (2, 3, 8):
        for occupied in (0, 1):
            for moment in (0, 1):
                normalized = sum(
                    Fraction((1 + sign*dim*occupied) * sign**moment, dim*(dim+sign))
                    for sign in (1, -1)
                ) / 2
                scaled = ((dim, -1), (0, dim**2-1))[occupied][moment]
                assert normalized == Fraction(scaled, dim*(dim**2-1))


def product_ame_control():
    # Two independent AME(8,8) finite-field states, with known sector purities.
    # The split local dimension is 8*8. This checks both spectral transforms
    # without using the qubit/trit constraints or dual weights.
    dim = 8
    ppt = ((dim, -1), (0, dim**2-1))
    for transform, scale, ranks in (
        (tensor(SWAP, SWAP), 4**N, (1, 1, 1, 1)),
        (tensor(ppt, ppt), (dim*(dim**2-1))**(2*N), ((dim**2-1)**2, dim**2-1, dim**2-1, 1)),
    ):
        trace = Fraction(0)
        for t in inventories(N):
            row = transform_row(t, transform)
            eigenvalue = sum(
                coefficient * Fraction(1, dim**(min(b+d, N-b-d) + min(c+d, N-c-d)))
                for (_, b, c, d), coefficient in row.items()
            ) / scale
            assert eigenvalue >= 0
            multiplicity = factorial(N) // prod(factorial(k) for k in t)
            trace += eigenvalue * multiplicity * prod(rank**k for rank, k in zip(ranks, t))
        assert trace == 1


if __name__ == "__main__":
    fourier_normalization_control()
    product_ame_control()
    rows, target = rows_and_target()
    assert verify_dual(rows, target) == verify_primal(rows, target)
    print("exact split purity relaxation optimum:", verify_dual(rows, target))
