"""Exact tilted-trine PPT certificate for the construction in tagged-ppt.md."""

from fractions import Fraction as Q


def matrix(a, b, x=0, y=0):
    """Encode [[a, sqrt(2)x+i sqrt(6)y], [conj(z), b]]."""
    return tuple(map(Q, (a, b, x, y)))


IDENTITY = matrix(1, 1)
BOTTOM = matrix(0, 1)


def combine(*matrices):
    return tuple(map(sum, zip(*matrices)))


def scale(m, factor):
    return tuple(factor * entry for entry in m)


def minus(a, b):
    return combine(a, scale(b, -1))


def determinant(m):
    a, b, x, y = m
    return a * b - 2 * x * x - 6 * y * y


def trace_product(m, n):
    a, b, x, y = m
    c, d, z, w = n
    return a * c + b * d + 4 * x * z + 12 * y * w


def is_positive(m):
    return m[0] >= 0 and m[1] >= 0 and determinant(m) >= 0


def main():
    if not __debug__:
        raise RuntimeError("certificate verification requires assertions")

    a, b = Q(2, 3), Q(1, 3)
    tags = (
        matrix(a, b, Q(1, 3)),
        matrix(a, b, Q(-1, 6), Q(-1, 6)),
        matrix(a, b, Q(-1, 6), Q(1, 6)),
    )
    assert combine(*tags) == matrix(2, 1)
    assert all(is_positive(tag) and determinant(tag) == 0 for tag in tags)
    assert all(sum(tag[:2]) == 1 for tag in tags)

    complements = tuple(minus(IDENTITY, tag) for tag in tags)
    effects = []
    for i, tag in enumerate(tags):
        row = [tag if i == j else scale(complement, b / a)
               for j, complement in enumerate(complements)]
        wrong = combine(*(effect for j, effect in enumerate(row) if i != j))
        row.append(combine(tag, scale(wrong, -1), scale(BOTTOM, 2 * b)))
        effects.append(row)
        row_total = combine(*row)
        assert all(is_positive(effect) for effect in row)
        assert all(is_positive(minus(row_total, scale(effect, 2))) for effect in row)
        assert all(trace_product(effect, other_tag) == int(i == j)
                   for j, (effect, other_tag) in enumerate(zip(row, tags)))

    assert all(combine(*column) == IDENTITY for column in zip(*effects))
    print("Verified the perfect PPT tilted-trine measurement by exact rational arithmetic.")


if __name__ == "__main__":
    main()
