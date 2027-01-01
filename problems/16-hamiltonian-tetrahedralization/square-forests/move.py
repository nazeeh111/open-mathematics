"""Check the small product needed when the center moves to a blue neighbor."""

from functools import cache
from itertools import product

from small_check import Small, basis, trace


def routes(labels, word):
    return [
        (labels[int(word[j])], labels[int(word[j + 1])]) for j in range(0, len(word), 2)
    ]


def product_table(outer, pieces):
    values = set()
    for choices in product(*(ws for _, ws in pieces)):
        paths = []
        for (labels, _), w in zip(pieces, choices, strict=True):
            paths.extend(routes(labels, w))
        hit = trace(paths, list(outer))
        if hit:
            values.add(hit)
    return values


@cache
def table(m):
    return [w for j, w in enumerate(basis(6)) if m & (1 << j)]


def main():
    if not __debug__:
        raise RuntimeError("Run this check with assertions enabled")
    T, Q = basis(3)[1:], basis(4)[1:]
    quint = set(basis(5)[1:])
    # Two positive stations, each of width one, with no flag between.
    y = product_table("ABCDE", [("ApDE", Q), ("pBC", T)])
    two = product_table("ABCDEF", [("ABqrF", y), ("rqCDE", y)])
    assert sum(1 << basis(6).index(w) for w in two) == 2163667082606846
    opened = Small(3, False).families()
    closed = Small(3, True).families()
    assert len(opened) == 11 and len(closed) == 16

    # One joining column is present. The other is a direct identification.
    @cache
    def outcomes(a, b, side):
        if side == 0:
            return product_table(
                "ABCDE", [("pqrkBA", [a]), ("krqlDC", [b]), ("lpE", T)]
            )
        return product_table("ABCDE", [("pqrkBA", [a]), ("trqpED", [b]), ("ktC", T)])

    count = partial = 0
    for x, y, side in product(opened, [two, *map(table, closed)], range(2)):
        result = set().union(*(outcomes(i, j, side) for i in table(x) for j in y))
        loss = quint - result
        assert len(loss) <= 1 and all(len(w) == 2 for w in loss)
        if y == two:
            assert not loss
        partial += bool(loss)
        count += 1
    assert (count, partial) == (374, 8)
    print(
        "Moving the center, products, complete, one single missing",
        count,
        count - partial,
        partial,
    )


if __name__ == "__main__":
    main()
