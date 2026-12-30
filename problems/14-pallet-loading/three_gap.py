"""An exact free-deficit-three LP gap in ordinary Python 3.10+.

Coordinates of a box are its lower left corner and total width and height.
Its tile width and tile height specify the grid inside. Positive weights
are either one half or one. All arithmetic is integral.
"""
from itertools import product
from collections import Counter


HALF = (
    (0, 0, 9, 15, 3, 5), (0, 0, 10, 9, 5, 3),
    (0, 9, 3, 30, 3, 5), (0, 15, 10, 9, 5, 3),
    (0, 24, 9, 15, 3, 5), (3, 9, 5, 6, 5, 3),
    (3, 15, 6, 15, 3, 5), (3, 30, 10, 9, 5, 3),
    (8, 10, 6, 5, 3, 5), (9, 0, 10, 9, 5, 3),
    (9, 9, 3, 10, 3, 5), (9, 20, 5, 9, 5, 3),
    (9, 24, 5, 6, 5, 3), (9, 29, 3, 10, 3, 5),
    (10, 0, 12, 10, 3, 5), (10, 15, 12, 5, 3, 5),
    (10, 19, 12, 5, 3, 5), (12, 10, 10, 9, 5, 3),
    (12, 30, 10, 9, 5, 3), (13, 29, 9, 10, 3, 5),
    (14, 9, 5, 6, 5, 3), (14, 20, 3, 10, 3, 5),
    (14, 24, 3, 5, 3, 5), (17, 20, 5, 9, 5, 3),
    (17, 24, 5, 6, 5, 3), (19, 0, 3, 15, 3, 5),
)
LOW = ((8, 9), (9, 9), (9, 19), (12, 9), (12, 29), (13, 9))


def parameters(b, q):
    if b < 5 or b % 3 != 2 or q < 8 or q % 3 != 2:
        raise ValueError('Use b=5+3t and q=8+3v with t,v nonnegative.')
    W, H = 5*b-3, q*b-1
    n, rem = divmod(W*H-3, 3*b)
    assert not rem
    return W, H, n


def lift(z, b):
    return z + ((z+4)//5)*(b-5)


def fractional(b, q):
    """Return the grids with integer multiplicities in units of 1/2."""
    W, H, n = parameters(b, q)
    gs = []
    for x, y, w, h, a0, b0 in HALF:
        X, Y = lift(x, b), lift(y, b)
        u, v = lift(x+w, b)-X, lift(y+h, b)-Y
        gs.append((X, Y, u, v, b if a0 == 5 else 3, b if b0 == 5 else 3, 1))
    if q > 8:
        gs += [(0, 8*b-1, 3*(b-1), (q-8)*b, 3, b, 2),
               (3*(b-1), 8*b-1, 2*b, (q-8)*b, b, 3, 2)]
    return gs


def verify(b, q, gs):
    W, H, n = parameters(b, q)
    X, Y = {0, W}, {0, H}
    count = 0
    for x, y, w, h, a0, b0, d in gs:
        assert (a0, b0) in {(3, b), (b, 3)}
        assert min(w, h, d) > 0 and w % a0 == 0 and h % b0 == 0
        assert x >= 0 and y >= 0 and x+w <= W and y+h <= H
        X.update([x, x+w])
        Y.update([y, y+h])
        count += d*(w//a0)*(h//b0)
    assert count == 2*n
    low = {(lift(x, b), lift(y, b)) for x, y in LOW}
    for x, y in low:
        X.update([x, x+1])
        Y.update([y, y+1])
    for i, j in product(sorted(X)[:-1], sorted(Y)[:-1]):
        load = sum(d for x, y, w, h, _, _, d in gs if x <= i < x+w and y <= j < y+h)
        assert load == 2-int((i, j) in low), (i, j, load)
    return count//2


def ordinary(b, q):
    """Five disjoint grids realizing the lower bound."""
    W, H, n = parameters(b, q)
    gs = [(0, 0, 2*b-4, 2*b, 3, b),
          (0, 2*b, 2*b-1, b, 3, b),
          (0, 3*b, 2*b, H-3*b, b, 3),
          (2*b, 2*b-1, 3*b-3, (q-2)*b, 3, b),
          (2*b-3, 0, 3*b, 2*b-1, b, 3)]
    total = 0
    for i, (x, y, w, h, a, c) in enumerate(gs):
        assert min(x,y) >= 0 and min(w,h) > 0 and x+w <= W and y+h <= H
        assert (a,c) in {(3,b),(b,3)} and w % a == h % c == 0
        for r, s, u, v, _, _ in gs[:i]:
            assert r+u <= x or x+w <= r or s+v <= y or y+h <= s
        total += (w//a)*(h//c)
    assert total == n-1
    return gs


def seed_cells():
    tiles = Counter((x+i, y+j, a0, b0)
                    for x, y, w, h, a0, b0 in HALF
                    for i in range(0, w, a0)
                    for j in range(0, h, b0))
    assert sum(tiles.values()) == 114
    counts = Counter((x+i, y+j) for (x, y, w, h), c in tiles.items()
                     for i, j in product(range(w), range(h)) for _ in range(c))
    assert counts == Counter({z: 2-int(z in LOW) for z in product(range(22), range(39))})
    print('22 by 39:', len(tiles), 'distinct placements, 114 half-tiles, 852 full cells and 6 half cells')


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions.')
    seed_cells()
    done = 0
    for t, v in product([0, 1, 2, 9, 17, 2**155, 2**2048],
                        [0, 1, 2, 3, 4, 2**255, 2**2048]):
        b, q = 5+3*t, 8+3*v
        W, H, n = parameters(b, q)
        assert verify(b, q, fractional(b, q)) == n
        ordinary(b, q)
        assert 2*(H//3)-(n-q*(b-1)) == 1
        done += 1
    print(done, 'parameter checks, largest bit lengths', W.bit_length(), H.bit_length(), n.bit_length())


if __name__ == '__main__':
    main()
