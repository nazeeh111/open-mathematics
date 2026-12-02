"""Binary specialization of local compression determinants on the RS tensor."""
from functools import cache
from itertools import product

WORDS = [
    tuple((a + x * (b + x * (c + x * d))) % 7 for x in range(7)) + (d,)
    for a, b, c, d in product(range(7), repeat=4)
]


def binary_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length()
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def compressed_rank(masks, cut):
    other = tuple(i for i in range(8) if i not in cut)

    @cache
    def indices(sites, labels):
        # Support of the tensor product of four compressed symbol vectors.
        support = [0]
        for site, symbol in zip(sites, labels):
            if symbol < 6:
                choices = (symbol,)
            else:
                choices = tuple(k for k in range(6) if (masks[site] >> k) & 1)
            support = [6 * index + k for index in support for k in choices]
        return support

    rows = [0] * 1296
    for word in WORDS:
        row_indices = indices(cut, tuple(word[i] for i in cut))
        col_indices = indices(other, tuple(word[i] for i in other))
        column_mask = sum(1 << i for i in col_indices)
        for i in row_indices:
            rows[i] ^= column_mask
    return binary_rank(rows)


if __name__ == "__main__":
    # Each frame is [I | v]. Bit k gives the parity of entry v[k].
    masks = [56, 20, 41, 31, 3, 55, 61, 49]
    ranks = [compressed_rank(masks, cut) for cut in [(0, 1, 2, 3), (0, 1, 2, 4)]]
    assert ranks == [1295, 1296]
    print("Binary flattening ranks for the integral kernel witness:", ranks)
