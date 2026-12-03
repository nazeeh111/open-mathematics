"""Mirror and evaluation tests for pairs with independent affine multiplier centers."""
from collections import Counter
from math import gcd, isqrt
from functools import reduce
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from periodic_row_obstructions import DATA, correlations, obstruction


def linear_basis(equations):
    """Return rows in triangular form. Bit zero holds the affine constant."""
    rows = {}
    for row in equations:
        while row > 1:
            pivot = row.bit_length()-1
            if pivot not in rows:
                rows[pivot] = row
                break
            row ^= rows[pivot]
        else:
            if row:
                return None
    return rows


def particular(rows, unknowns, free, affine):
    out = int(affine) | free
    for i in range(1, unknowns+1):
        if i in rows and (out & rows[i]).bit_count() % 2:
            out |= 1 << i
    return out >> 1


def actual_word(coeffs, orbits):
    return reduce(int.__or__, (orbit for j, orbit in enumerate(orbits) if coeffs >> j & 1), 0)


def projected_words(rows, orbits):
    m = len(orbits)
    fixed = actual_word(particular(rows, m, 0, True), orbits)
    deltas = [actual_word(particular(rows, m, 1 << j, False), orbits)
              for j in range(1, m+1) if j not in rows]
    yield fixed
    for k in range(1, 1 << len(deltas)):
        fixed ^= deltas[(k & -k).bit_length()-1]
        yield fixed


def run(n, group):
    period = n // reduce(gcd, (h-1 for h in group), n)
    orbit_ids = sorted({tuple(sorted({h*i % n for h in group})) for i in range(n)})
    m = len(orbit_ids)
    orbits, mirrors, ranks = [], [], []
    for center in range(period):
        blocks = [tuple((i+center) % n for i in orbit) for orbit in orbit_ids]
        ids = {i:j for j, block in enumerate(blocks) for i in block}
        orbits.append([sum(1 << i for i in block) for block in blocks])
        mirrors.append([(1 << ids[i]) ^ (1 << ids[n-1-i]) for i in range(n//2)])
        ranks.append(len(linear_basis(v << 1 for v in mirrors[-1])))
    central = (period-1)//2
    endpoint_sums = {v for v in range(-n,n+1,2) if 2*n-v*v >= 0
                     and isqrt(2*n-v*v)**2 == 2*n-v*v}
    alternating = sum(1 << i for i in range(1,n,2))
    histogram = Counter()
    projected = set()
    for i in range(period):
        for j in range(i+1, period):
            if i+j == period-1:
                continue
            # Project on the smaller of the two row spaces. The fiber dimension
            # is the other row's orbit count minus its mirror-map rank.
            a,b = (i,j) if ranks[j] <= ranks[i] else (j,i)
            rows = linear_basis(((u ^ (v << m)) << 1) | 1
                                for u,v in zip(mirrors[a],mirrors[b]))
            if rows is None:
                histogram['inconsistent'] += 1
                continue
            small = {key:row for key,row in rows.items() if key <= m}
            histogram[str(m-len(small))] += 1
            for w in projected_words(small, orbits[a]):
                if n-2*w.bit_count() in endpoint_sums and n-2*(w^alternating).bit_count() in endpoint_sums:
                    projected.add(w)
    # Coincident centers and centers interchanged by reflection reduce to
    # one center by reversing a row. Count the anti-mirror selectors there.
    same = Counter()
    for i in range(period):
        rows = linear_basis((v << 1) | 1 for v in mirrors[i])
        if i == central:
            continue
        for w in projected_words(rows, orbits[i]):
            bits = [(w >> j)&1 for j in range(n)]
            k = next(j for j in range(1,n) if bits[j] != bits[0])
            if n % (2*k) or any(bit != (bits[0]^((j//k)&1)) for j,bit in enumerate(bits)):
                raise AssertionError('irregular selector at noncentral common center')
            same[k] += 1
    residual = [hex(w) for w in sorted(projected) if obstruction(n,correlations(w,n),73) is None]
    return dict(length=n,centers=period,central=central,orbit_count=m,
                different_center_projection_dimensions=dict(sorted(histogram.items())),
                after_both_row_sum_tests=len(projected),unexcluded_rows=residual,
                noncentral_common_center_selector_block_counts=dict(sorted(same.items())))


if __name__ == '__main__':
    for length,(group,_) in DATA.items():
        print(json.dumps(run(length,group)),flush=True)
