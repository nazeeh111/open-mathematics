"""Exact low-order checks of the fixed-length coefficient and the path marking.

No asymptotic sign is assumed. All calculations are integral. We use the
coefficient of the first power of z, scaled by n, as a second component.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, perm
import sys


def check(n, change_triangle, all_arcs):
    labels = tuple(range(n))
    arcs = {(i, (i+d) % n) for i in labels for d in range(1, n//2+1)}
    if change_triangle:
        for e in ((0, 2), (2, 4), (4, 0)):
            arcs.remove(e)
            arcs.add(e[::-1])
    assert all(sum(a == i for a, b in arcs) == n//2 for i in labels)

    def sign(a, b):
        return int((a, b) in arcs)-int((b, a) in arcs)

    # Root actual cycles at the least letter. Count tuples by reading
    # consecutive path words in order; every illegal step requires a break.
    def direct(g):
        cyclic = Counter()
        ordered = Counter()
        for length in range(3, n+1):
            for w in permutations(labels, length):
                ok = sum((a, b) in g for a, b in zip(w, w[1:]))
                if w[0] == min(w) and ok == length-1 and (w[-1], w[0]) in g:
                    cyclic[length] += 1
                for j in range(1, length+1):
                    ordered[length, j] += comb(ok, length-j)
        return cyclic, ordered

    base, tuples = direct(arcs)
    samples = sorted(arcs) if all_arcs else [(0, 1)]
    cycles, cuts = 0, 0
    for i, j in samples:
        after, paths = direct((arcs-{(i, j)}) | {(j, i)})

        def h(a):
            return int(a == i)-int(a == j)

        def mark(a, b):
            return int((a, b) == (i, j))-int((a, b) == (j, i))

        # Evaluate the low-dimensional pairing expression in the paper.
        # Remove the global n^(-s) factor; the replacement cancels it.
        value, dot = Counter(), Counter()
        for k in range(1, n+1):
            for I in combinations(labels, k):
                det, ddet = 0, 0
                for pi in permutations(I):
                    inversions = sum(a > b for a, b in combinations(pi, 2))
                    u, v = (-1)**inversions, 0
                    for a, b in zip(I, pi):
                        f = 1+sign(a, b)
                        u, v = u*f, v*f+u*n*mark(a, b)
                    det += u
                    ddet += v
                if not det and not ddet:
                    continue
                mult = (-1)**(k-1)*k
                free = [x for x in labels if x not in I]

                # Pair the x labels in R bijectively to distinct y labels.
                # Each row-only label contributes r and each column-only l.
                def rook(row, mask, cols, p, u, v):
                    if row == len(free):
                        idx = k+p, (mask & ~cols).bit_count()
                        value[idx] += mult*det*u
                        extra = sum(h(x)*(((cols >> x) & 1)-((mask >> x) & 1))
                                    for x in (i, j))
                        dot[idx] += mult*(ddet*u + det*(v+u*extra))
                        return
                    a = free[row]
                    rook(row+1, mask, cols, p, u, v)
                    for b in free:
                        if a == b or (cols >> b) & 1:
                            continue
                        y = sign(a, b)
                        dy = n*mark(a, b)-h(a)+h(b)
                        rook(row+1, mask | (1 << a), cols | (1 << b),
                             p+1, u*y, v*y+u*dy)
                rook(0, 0, 0, 0, 1, 0)

        for length in range(3, n+1):
            def replace(H):
                return sum(Fraction(x*perm(length-s, q), perm(n, s+q))
                           for (s, q), x in H.items() if s+q <= length)
            delta = after[length]-base[length]
            assert replace(value) == Fraction(length*2**length*base[length], perm(n, length))
            assert replace(dot) == Fraction(-n*length*2**(length-1)*delta, perm(n, length))
            cycles += 1

            # Signed derivative at one marked step. Each remaining step
            # has weight either 1+u or u. Cut h times and compare with
            # the independent count of ordered tuples before and after.
            polynomial = Counter()
            rest = [v for v in labels if v not in (i, j)]
            for middle in permutations(rest, length-2):
                for a, b in ((j, i), (i, j)):
                    w = (a, *middle, b)
                    good = sum((x, y) in arcs for x, y in zip(w, w[1:]))
                    for degree in range(length):
                        polynomial[degree] += mark(b, a)*comb(good, length-1-degree)
            assert polynomial[0] == -delta
            for count in range(1, length+1):
                assert count*polynomial[count] == tuples[length, count]-paths[length, count]
                cuts += 1
    print('n', n, 'triangle reversed', int(change_triangle), 'arcs', len(samples),
          'cycle coefficients', cycles, 'path coefficients', cuts)


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--all']):
        raise SystemExit('Usage: python3 length-certificate.py [--all]')
    for order in (3, 5, 7):
        check(order, False, len(sys.argv) > 1)
    check(7, True, len(sys.argv) > 1)
