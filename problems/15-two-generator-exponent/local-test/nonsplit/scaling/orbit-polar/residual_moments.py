"""Measure binary edge information lost by the five-plane projection."""
from collections import Counter
from verify_full import I, certificate_records, square_planes


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            index = row.bit_length()
            if index not in pivots:
                pivots[index] = row
                break
            row ^= pivots[index]
    return len(pivots)


def moment_row(mask):
    return sum(1 << a for a in range(256) if a & mask == mask)


def graded_dimensions(planes):
    cosets = {sum(1 << (a ^ b) for b in plane) for a in range(256) for plane in planes}
    constraints = list(cosets)
    dimensions = [256 - rank(constraints)]
    for degree in range(9):
        constraints.extend(moment_row(mask) for mask in range(256) if mask.bit_count() == degree)
        dimensions.append(256 - rank(constraints))
    return [before - after for before, after in zip(dimensions, dimensions[1:])]


def main():
    _, sl, tables, mul, terms = certificate_records()
    for family, expected in [
        ('image', [0, 0, 6, 36, 65, 56, 28, 8, 1]),
        ('both',  [0, 0, 2, 24, 61, 56, 28, 8, 1]),
    ]:
        dims = graded_dimensions(square_planes(sl, tables, family))
        assert dims == expected
        print(f'{family} degree 0 through 8: {dims}')

    supports = Counter()
    for coefficient, translate, chain in terms:
        if coefficient % 2:
            for (vertex, edge_type), count in chain.items():
                if count % 2:
                    a, h = mul(translate, vertex)
                    supports[h, edge_type] ^= 1 << a

    low_tests = [moment_row(mask) for mask in range(256) if mask.bit_count() <= 1]
    assert all((v & test).bit_count() % 2 == 0 for v in supports.values() for test in low_tests)

    # A left linear translate preserves h^{-1}a exactly.
    inverses = {h: next(g for g in sl if tables[h][g] == I) for h in sl}
    def coefficient(a, h):
        body = tables[inverses[h]][a]
        return body & 1 and (body >> 6) & 1
    value = sum(coefficient(a, h) for h in sl for a in range(256)
                if (supports[h, 0] >> a) & 1) % 2
    assert value == 1
    print('The product of bits 0 and 6 of h^-1 A on x-edges evaluates to one.')

    # At each h, the 28 pair moments, for each of the three edge types.
    pairs = [mask for mask in range(256) if mask.bit_count() == 2]
    functionals = [moment_row(mask) for mask in pairs]
    rows = []
    for g in sl:
        # New h = g h. Put the coordinates in increasing order of the new h.
        row = 0
        for h in sl:
            for edge_type in range(3):
                v = supports[tables[inverses[g]][h], edge_type]
                image = sum(1 << tables[g][a] for a in range(256) if (v >> a) & 1)
                for test in functionals:
                    row = (row << 1) | ((image & test).bit_count() % 2)
        rows.append(row)
    assert rank(rows) == len(rows) == 60
    print('The 60 complement translates have independent quadratic moment vectors.')


if __name__ == '__main__':
    main()
