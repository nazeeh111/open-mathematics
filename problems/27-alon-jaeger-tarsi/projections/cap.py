"""Obstruction to a 15-column quinary code in dimension five.

Every column of the distinguished hyperplane lives in F_5^4.
Affine columns are represented by (x,1). Use at most one representative
of each direction for the first difference, with all affine triples
tested against each of the six points at infinity.
"""

from functools import lru_cache
from itertools import product

P = range(5)
V = tuple(product(P, repeat=4))
O = (0, 0, 0, 0)
H = [tuple(int(i == j) for j in range(4)) for i in range(4)]
H += [(1, 1, 1, 1), (1, 2, 3, 4)]
N = len(V)


def check(ok, obj):
    if not ok:
        raise ValueError(obj)


def lin(a, x, b, y):
    return tuple((a * u + b * v) % 5 for u, v in zip(x, y))


def main():
    # Check the frame property and rule out all pair directions on a secant.
    ids = {x: i for i, x in enumerate(V)}
    bad = {lin(a, x, b, y) for x, y, a, b in product(H, H, P, P)}
    safe = [i for i, x in enumerate(V) if x not in bad]
    check(len(safe) == 360, len(safe))
    plus = [[ids[lin(1, x, 1, y)] for y in V] for x in V]
    mult = [[ids[lin(a, x, 0, O)] for x in V] for a in P]
    neg = mult[4]
    # Lexicographic representatives. Each nonzero representative starts
    # with 1 after any initial zeros.
    direction = [min(col[i] for col in mult[1:]) for i in range(N)]
    roots = sorted({direction[i] for i in safe})
    check(len(roots) == 90, roots)
    unit = [1 << i for i in range(N)]

    def bits(it):
        z = 0
        for i in it:
            z |= unit[i]
        return z

    lines = [lin(a, h, 0, O) for a in range(1, 5) for h in H]
    cosets = [bits(row[ids[h]] for h in lines) | unit[i]
              for i, row in enumerate(plus)]
    planes = {r: [mult[a][r] for a in P] for r in roots}
    # With (x,1),(y,1) chosen, reject any z in the affine plane
    # x + span(y-x,h), for each h in H. Planes are unions of five
    # translates of a direction from H.
    @lru_cache(maxsize=None)
    def forbidden(x, y):
        r = direction[plus[neg[x]][y]]
        return union(cosets[plus[x][a]] for a in planes[r])

    def union(it):
        z = 0
        for p in it:
            z |= p
        return z

    # As the least allowed difference increases, remove one direction
    # at a time from every neighbourhood.
    pairs = [bits(row[a] for a in safe) for row in plus]
    levels = [0] * 10
    for root in roots:
        def extend(chosen, candidates):
            size = len(chosen)
            levels[size] += 1
            if size == 9:
                raise AssertionError(("completion", [V[i] for i in chosen]))
            while candidates.bit_count() >= 9 - size:
                bit = candidates & -candidates
                candidates ^= bit
                x = bit.bit_length() - 1
                nxt = candidates & pairs[x]
                if nxt.bit_count() < 8 - size:
                    continue
                for y in chosen:
                    nxt &= ~forbidden(y, x)
                    if nxt.bit_count() < 8 - size:
                        break
                else:
                    extend(chosen + (x,), nxt)

        extend((0, root), pairs[0] & pairs[root] & ~forbidden(0, root))
        for i, row in enumerate(plus):
            pairs[i] &= ~bits(row[a] for a in planes[root][1:])
    check(levels[9] == 0 and levels[2] == 90, levels)
    print("Allowed affine differences", len(safe))
    print("Recursive calls at sizes 2 through 9", *levels[2:])


if __name__ == "__main__":
    main()
