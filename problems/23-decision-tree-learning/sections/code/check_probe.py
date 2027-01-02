"""Joint growth, distraction by a lower rank and two different transfers."""

from fractions import Fraction as Q
from itertools import product

from groups import bits, cube
from low_rank import Plan, rank, join, trial, clipped


def matrix(table, rows, z, cols):
    return tuple(tuple(table[x | z | b] for b in cols) for x in cube(rows))


def joint(table, q, cols, a, c, mask, k, raw=False):
    """True probability on paired words. Enumerate all choices independently."""
    rest = q ^ (a | c)
    assert not mask & ~rest
    r = len(cols)
    stacks = {}
    for z in cube(rest):
        rows = []
        for b in cube(c):
            m = matrix(table, a, z | b, cols)
            rows.extend(m if raw else clipped(m, k, r))
        stacks[z] = tuple(rows)
    total = hits = 0
    for z, first in stacks.items():
        for flips in cube(mask):
            total += 1
            hits += rank(join(first, stacks[z ^ flips])) > k
    return Q(hits, total)


def example():
    i, x, y, z, a, j, d, p, q = tuple(bits(511))
    X = x | y | z
    U = i | X | a | j
    def f(v):
        all4 = (v & (i | X)) == (i | X)
        lit = (v & a and all4)
        branch = ((v & a and v & (i | X)) or
                  (v & j and v & X) or (v & a and v & q))
        return int(bool((v & d) and (lit or (v & p and branch))))
    t = tuple(map(f, cube(511)))
    assert all(t[w] <= t[w | b] for w in cube(511) for b in bits(511))
    exterior = tuple(cube(511 ^ U))
    assert rank(matrix(t, U, 0, exterior)) == 3
    pi = sum(rank(matrix(t, U, 0, cols)) == 3
             for cols in product(exterior, repeat=3))
    assert pi == 12
    print("nine-bit example, independent triples", pi, "of 512")
    free = U | d
    cols = (0, p, p | q)
    def height(b):
        return max(rank(matrix(t, b, w, cols)) for w in cube(free ^ b))
    assert height(i) == 2
    assert all(height(i | b) == 2 for b in bits(free ^ i))
    assert height(i | X) == 3
    masses = [joint(t, free, cols, i, x, mask, 2) for mask in (y, z, y | z, y | z | d)]
    assert masses == [0, 0, Q(1, 32), Q(1, 64)]
    print("mask probabilities", *masses)
    before = joint(t, free, cols, i, a, j, 2, raw=True)
    after = joint(t, free, cols, i, a, j, 2)
    assert before == Q(1, 32) and after == 0
    print("spurious edge before clipping", before, "after", after)
    a0 = i | X
    m = {w: matrix(t, a0, w, cols) for w in cube(free ^ a0)}
    assert any(m[w] != m[w ^ j] for w in m)
    assert all(m[w] == m[w ^ j] for w in m if rank(m[w]) == 3)
    assert joint(t, free, cols, a0, j, a, 3) == Q(1, 4)
    assert U in trial(t.__getitem__, free, cols, Plan(512, 7, 3, 6), 511)
    print("after full rank, j is visible only at a lower rank. Group recovered")


def transfers():
    # The three columns arise by setting i,j to 00,10,01.
    a, b, y, z, i, j = tuple(bits(63))
    def f(x):
        return int(bool(x & z and ((x & a and x & b) or
                                    (x & a and (x & i or (x & j and x & y))) or
                                    (x & b and x & j))))
    t = tuple(map(f, range(64)))
    base = matrix(t, a | b, z, (0, i, j))[1:]
    assert rank(base) == 3
    changed = matrix(t, a | b, z | y, (0, i, j))[1:]
    assert changed == (tuple(x+y for x, y in zip(*base[:2])), *base[1:])
    assert rank(changed) == 3
    for pin in (0, y):
        assert rank(matrix(t, a | b, pin, (0, i, j))) == 0
    assert a | b in trial(t.__getitem__, 15, (0, i, j), Plan(64, 3, 3, 8), 63)
    print("base rows", base, "changing y adds the second row to the first")
    print("setting z to zero removes all rows")


if __name__ == "__main__":
    assert __debug__
    example()
    transfers()
