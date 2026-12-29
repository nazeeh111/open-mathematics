"""Independent exhaustive verification for input and output exclusions over F5.

For each dimension n = 1, 2, 3, 4 the program takes exactly one forbidden
value at each input and output coordinate and minimizes the number of vectors
meeting all 2n conditions, over all invertible matrices and all offsets.
For n = 2 and 4 also check the classification after deleting any affine
hyperplane. No external packages. Counts repeated under different normalizations need
not be orbit sizes, and no orbit-size inference is made.
"""
from itertools import combinations, permutations, product
from collections import Counter
from math import comb, factorial, prod

F = range(5)
UNITS = range(1, 5)
INV = [0, 1, 3, 2, 4]


def unit(v):
    t = INV[next(a for a in v if a)]
    return tuple(a*t % 5 for a in v)


def weight(v):
    return sum(a != 0 for a in v)


def full(rows):
    """Independent rows, tested by ordinary field elimination."""
    a = list(rows)
    for k in range(len(a)):
        j = next((i for i in range(k, len(a)) if a[i][k]), None)
        if j is None:
            return False
        a[j], a[k] = a[k], a[j]
        u = a[k]
        t = INV[u[k]]
        for i in range(k + 1, len(a)):
            v = a[i]
            if v[k]:
                h = t*v[k] % 5
                a[i] = tuple((x-h*y) % 5 for x, y in zip(v, u))
    return True


def matrices(n, lines):
    # Normalize a maximum-support row by a monomial change of variables.
    # Remaining row scalings and permutations allow sorted projective rows.
    for w in range(1, n+1):
        first = (1,)*w + (0,)*(n-w)
        rest = tuple(v for v in lines if v != first and weight(v) <= w)
        # Discard only when a column permutation fixing 'first' gives
        # a lexicographically smaller candidate. A minimum always remains.
        moves = []
        for p in permutations(range(n)):
            if tuple(first[i] for i in p) == first:
                moves.append({v:unit(tuple(v[i] for i in p)) for v in rest})
        for tail in combinations(rest, n-1):
            if any(tuple(sorted(m[v] for v in tail)) < tail for m in moves):
                continue
            if full((first,)+tail):
                rows = (first,)+tail
                orbit = len({tuple(sorted(m[v] for v in tail)) for m in moves})
                # Mark any row of maximum support. Undo the row permutation,
                # the first row's coordinates and the other row scalings.
                marked = comb(n, w)*4**w * factorial(n)*4**(n-1) * orbit
                ties = sum(weight(v) == w for v in rows)
                assert marked % ties == 0
                yield rows, marked // ties


def predicted_cuts(M):
    """Read the exceptional pair and both missing directions from the matrix."""
    n = len(M)
    support = [tuple(i for i, x in enumerate(row) if x) for row in M]
    result = set()
    for pair in combinations(range(n), 2):
        inside = [i for i, t in enumerate(support) if t == pair]
        if len(inside) != 2:
            continue
        outside = [i for i in range(n) if i not in inside]
        # At most one two-by-two block remains. Both diagonal blocks
        # are invertible since the whole matrix is invertible.
        if any(not M[i][j] for i in outside for j in range(n) if j not in pair):
            continue
        rows = [tuple(row[j] for j in pair) for row in M]
        missing = {(1, c) for c in UNITS} - {unit(rows[i]) for i in inside}
        assert len(missing) == 2
        for v in missing:
            w, = missing - {v}
            if all(not any(rows[i]) or unit(rows[i]) == w for i in outside):
                normal = tuple(v[pair.index(j)] if j in pair else 0 for j in range(n))
                result.add((normal, 0))
    return result


def check(n):
    inputs = tuple(product(UNITS, repeat=n))
    lines = tuple(v for v in product(F, repeat=n) if any(v) and v == unit(v))
    assert len(lines) == (5**n-1)//4
    # Translating x by the forbidden input vector leaves a free output
    # offset. A common scalar on x lets us projectivize nonzero offsets.
    offsets = ((0,)*n,) + lines
    masks = {}
    for row in lines:
        hit = [0]*5
        for i, x in enumerate(inputs):
            z = sum(a*b for a,b in zip(row,x)) % 5
            hit[z] |= 1<<i
        masks[row] = [((1<<len(inputs))-1)^bits for bits in hit]
    if n in (2, 4):
        target = 8**(n//2)//2
        second = 6 if n == 2 else 36
        second_mass = 0
        # Sort by the number removed from the ENTIRE input grid. A
        # smaller cut cannot take a larger number from the witnesses.
        cuts = sorted(((len(inputs) - mask.bit_count(), mask, row, t)
                        for row in lines for t, mask in enumerate(masks[row])),
                       reverse=True)
        # Group candidate masks by the ordinary population size.
        by_num = [[(mask,v,t) for size,mask,v,t in cuts if size >= k-second]
                  for k in range(len(inputs)+1)]
        direct = matrices_after = 0
        spectrum = Counter()
    equality_count = 0
    best = len(inputs)+1
    example = None
    count = Counter()
    mass = 0
    for M, multiplicity in matrices(n, lines):
        mass += multiplicity
        masks_M = tuple(masks[row] for row in M)
        count[weight(M[0])] += 1
        if n == 4:
            masks_rows = Counter(tuple(i for i,x in enumerate(row) if x) for row in M)
            blocks = (len(masks_rows) == 2 and all(len(t) == 2 and c == 2
                      for t,c in masks_rows.items()) and
                      len(set().union(*masks_rows)) == 4)
        if n in (2, 4):
            predicted = predicted_cuts(M)
        first_moment = 0
        for b in offsets:
            survivors = (1<<len(inputs))-1
            for j, t in enumerate(b):
                survivors &= masks_M[j][t]
            num = survivors.bit_count()
            first_moment += num*(4 if any(b) else 1)
            if n == 4:
                # A has full rank. On this support pattern, both blocks must
                # therefore be invertible. The adjusted target is b.
                assert (num == 64) == (blocks and not any(b))
                assert num == 64 or num >= 72
                if num == 64:
                    equality_count += multiplicity
            if n in (2, 4):
                # Translating and rescaling variables permutes the family
                # of affine hyperplanes. We can use the same normalization.
                actual = set()
                direct += len(by_num[num])
                for mask, v, t in by_num[num]:
                    left = (survivors & mask).bit_count()
                    assert left == target or left >= second
                    if left == target:
                        actual.add((v, t))
                    elif left == second:
                        second_mass += multiplicity*(4 if any(b) else 1)
                assert actual == (set() if any(b) else predicted), (M, b, actual)
                if actual:
                    matrices_after += multiplicity
                    spectrum[num] += multiplicity * len(actual)
            if num < best:
                best, example = num, (M,b)
        # Each input avoids exactly 4^n of the 5^n output offsets.
        assert first_moment == 16**n
    assert mass == prod(5**n - 5**j for j in range(n))
    assert best == (3, 8, 24, 64)[n-1]
    if n == 4:
        # Partition the rows and columns and match their pairs.
        block_matrices = 4**4 - 4**3
        assert equality_count == 3*3*2*block_matrices**2 == 663552
        print("Equality at four, matrices",equality_count,
              "matrix and offset triples",equality_count*5**4)
    if n in (2, 4):
        ordinary = (192 if n == 2 else equality_count)
        assert sum(spectrum.values()) == n*ordinary*5**(n-2)
        assert matrices_after == ordinary*(1+n*(5**(n-2)-1))
        expected = {8: 384} if n == 2 else {64: 1, 72: 16, 76: 8}
        if n == 4:
            expected = {v: k*n*ordinary for v, k in expected.items()}
        assert spectrum == expected
        assert second_mass == (29696 if n == 2 else 2123366400)
        print("After deletion, second count",second,"triples for fixed a",second_mass)
        cases = sum(count.values())*len(offsets)*len(cuts)
        print("Cuts at order", n, "direct", direct, "by size", cases-direct,
              "matrices attaining", target, matrices_after,
              "pairs by ordinary count", sorted(spectrum.items()))
    M, b = example
    assert sum(all(sum(i*j for i,j in zip(row,x)) % 5 != c
                   for row,c in zip(M,b)) for x in inputs) == best
    print(f"Order {n}, representatives by max row weight {sorted(count.items())}, "
          f"covered matrices {mass}, tests {sum(count.values())*len(offsets)}, "
          f"minimum {best}, example {example}", flush=True)


if __name__ == '__main__':
    for n in range(1,5):
        check(n)
