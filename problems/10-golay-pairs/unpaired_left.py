"""Check the sign implications in the unpaired-left F5 prefix proof."""
from functools import lru_cache
from itertools import product
from midpoint_prefix import SYMBOLS, cells, coarser_sample
from fractions import Fraction

SIGNS = (-1, 1)


def check():
    for h, sigma, ell, previous_r, previous_t in product(
            SIGNS, SIGNS, (-2, -1, 1, 2), SIGNS, SIGNS):
        for a, b in product(SIGNS, repeat=2):
            v = (a - b) // 2
            residual = v - h * previous_r - ell * previous_t
            if residual % 5 == 0:
                assert residual == 0
                if abs(ell) == 2:
                    assert b == h * previous_r == -(ell // 2) * previous_t
                    assert a == -b
                else:
                    assert v == 0 and h * previous_r == -ell * previous_t
            for reflected_a in SIGNS:
                if (residual - 2 * sigma * ell * reflected_a) % 5:
                    continue
                if abs(ell) == 2:
                    assert previous_r == -(ell // 2) * sigma * h * reflected_a
                else:
                    assert previous_r == h * ell * previous_t


def relation(root, h, ell):
    # At d = 2*t+r the six delays are 0,r,t,r+t,2*t,r+2*t.
    direct = (1, 2*h, 2*ell, 0, 0, root)
    weights = [[(a*v-root*b*u) % 5 for a, b in SYMBOLS]
               for u, v in zip(direct, direct[::-1])]
    compatible = [[0]*5 for _ in direct]
    count = 0
    for letters in product(range(5), repeat=6):
        if sum(weights[i][v] for i, v in enumerate(letters)) % 5 == 0:
            for i, v in enumerate(letters):
                compatible[i][v] |= 1 << count
            count += 1
    lookup = [[sum(bits for i, bits in enumerate(col) if domain & (1 << i))
               for domain in range(32)] for col in compatible]

    @lru_cache(None)
    def restrict(domains):
        tuples = (1 << count)-1
        for col, domain in enumerate(domains):
            tuples &= lookup[col][domain]
        if not tuples:
            return None
        return [sum(1 << i for i, mask in enumerate(col) if mask & tuples)
                for col in compatible]

    return restrict


def feasible(slope, radius, restrict):
    r, t = slope.numerator, slope.denominator
    ks = {i*r+j*t for i, j in product(range(-radius,radius+1), repeat=2)}
    rows = [(k, k-r, k-t, k-r-t, k-2*t, k-r-2*t) for k in sorted(ks) if k >= 0]
    labels = sorted({v for row in rows for v in row})
    index = {v: i for i, v in enumerate(labels)}
    rows = [tuple(index[v] for v in row) for row in rows]
    adjacent = [set() for _ in labels]
    for k, row in enumerate(rows):
        for v in row:
            adjacent[v].add(k)

    def search(ds, pending):
        while pending:
            row = rows[pending.pop()]
            new = restrict(tuple(ds[v] for v in row))
            if new is None:
                return False
            for v, mask in zip(row, new):
                if ds[v] != mask:
                    ds[v] = mask
                    pending.update(adjacent[v])
        choices = [(d.bit_count(), v) for v, d in enumerate(ds) if d.bit_count() > 1]
        if not choices:
            return True
        v = min(choices)[1]
        for i in range(1, 5):
            if ds[v] & (1 << i):
                child = ds.copy()
                child[v] = 1 << i
                if search(child, adjacent[v].copy()):
                    return True
        return False

    return search([1 if k < 0 else 2 if k == 0 else 30 for k in labels],
                  set(range(len(rows))))


def exclude_boundary():
    coarse, fine = 5, 7
    cuts = sorted({Fraction(i, j) for j in range(1, 2*coarse+3) for i in range(j+1)})
    coarse_cells, fine_cells = cells(coarse), cells(fine)
    refined = 0
    for root, h, ell in product((2, 3), SIGNS, (-2, -1, 1, 2)):
        restrict = relation(root, h, ell)
        kept = {q for q in coarse_cells if feasible(q, coarse, restrict)}
        detail = [q for q in fine_cells if coarser_sample(q, cuts) in kept]
        assert not any(feasible(q, fine, restrict) for q in detail)
        print(root, h, ell, 'coarse survivors', len(kept), 'fine rejections', len(detail))
        refined += len(detail)
    print('coarse evaluations', 16*len(coarse_cells), 'fine evaluations', refined)


if __name__ == '__main__':
    check()
    print('All unpaired-left early and intermediate sign implications verified.')
    exclude_boundary()
