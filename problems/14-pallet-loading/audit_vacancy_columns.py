"""Arithmetic checks and physical examples for the vacancy-count theorems.

The arithmetic predicates below check the published size hypotheses.
Failure to meet them says nothing about the existence of a packing.
"""
if not __debug__:
    raise SystemExit("Enable Python assertions to run the audit.")

from collections import Counter
from math import gcd, isqrt
from random import Random

from clean_columns import encode, threshold, verify
from audit_clean_columns import read
from waste_kernel import _floor_sum, Grid, Instance, check_grids


def avoids(h, m, K, L):
    """Whether all 0 < r < m/L have L * distance(hr,mZ) > K."""
    if min(h, m, K, L) <= 0 or gcd(h, m) != 1:
        raise ValueError("positive parameters and coprime sides required")
    count = (m - 1) // L
    if not count:
        return True
    t = K // L
    if 2*t + 1 >= m:
        return False

    def initial(v):
        return _floor_sum(count, m, h, h) - _floor_sum(count, m, h, h-v)

    return initial(t+1) == 0 and initial(m-t) == count


def direct(h, m, K, L):
    return all(min(h*r % m, -h*r % m)*L > K for r in range(1, (m-1)//L + 1))


def fibonacci_case(j, a, b):
    """Three explicit grids at an arbitrarily large width in the nonclean family."""
    K = a
    P = a*b
    L = 4*(1 + isqrt(K))
    H = 2*P+1
    R = 2*(1+(H//P+3)*L)
    t = (4*R+4)*(K+1)
    W = t*P+a
    n = (W*H-K)//P
    assert avoids(a, b, K, L) and avoids(b, a, K, L)
    assert j % 2 and j >= 7 and a*a+a*b-b*b == 1
    low, rem = divmod(a*a-1, b)
    assert rem == 0
    assert 2*(a-low)+1 < a and a < (b-a)*(b-1)
    bottom = a*a
    tiles = (
        Grid(0, 0, b, a, t*a, a),
        Grid(0, bottom, a, b, t*b, (H-bottom)//b),
        Grid(t*P, 0, a, b, 1, 2*a),
    )
    assert check_grids(Instance(W, H, a, b, n), tiles)
    if j < 25:
        assert all((k*b+1 >= a*((k*b+1)*pow(a, -1, b) % b)) == (k >= low)
                   for k in range(2*a+1))
        assert direct(a, b, K, L) and direct(b, a, K, L)
    return n.bit_length()


def main():
    stats = Counter()
    rng = Random(393)
    for _ in range(20000):
        h, m = rng.randrange(2, 801), rng.randrange(2, 801)
        if gcd(h, m) != 1:
            continue
        K = rng.randrange(1, 3*m+3)
        L = rng.choice((rng.randrange(1, 100), 1, isqrt(K)+1, 4*(isqrt(K)+1)))
        assert avoids(h, m, K, L) == direct(h, m, K, L)
        stats['floor-sum tests'] += 1
        if not avoids(h, m, K, L):
            stats['failed size hypotheses'] += 1
    a, b = 0, 1
    for j in range(1, 6010):
        a, b = b, a+b
        if j in (7, 9, 11, 13, 15, 19, 23, 101, 601, 1001, 2001, 6009):
            size = fibonacci_case(j, a, b)
            stats['explicit Fibonacci packings'] += 1
            stats['largest tile count bits'] = max(stats['largest tile count bits'], size)
    states = Counter()
    W, a, b = 649, 3, 4
    marker = encode(a, b, 1, [(0, [1])])
    assert marker == '0100000101'
    for H, n, T in ((25, 1352, 648), (13, 703, 456)):
        assert threshold(H, a, b, 1) == T and W*H-a*b*n == 1
        ok = [format(i, '010b') for i in range(1024)
              if verify(W, H, a, b, n, format(i, '010b'))]
        assert ok == ([marker] if H == 25 else [])
        for word in ok:
            read(W, H, a, b, n, word, True, states)
        print(W, H, n, ok)
    assert states['whole tiles'] == 1352
    tie = Counter()
    for b in (3, 5, 7, 9):
        H = 2*b+1
        W = threshold(H, 2, b, 1) + 1
        n = (H*W-1)//(2*b)
        alternate = encode(2, b, 1, [(b, [1])])
        assert alternate == "0101000101"
        assert not verify(W, H, 2, b, n, marker)
        assert verify(W, H, 2, b, n, alternate)
        read(W, H, 2, b, n, alternate, True, tie)
    print("Mod-two tie", alternate, tie["whole boards"], tie["whole tiles"])

    for K in range(30, 230):
        a, b = K+2, K+3
        P = a*b
        H = 2*P + 1
        T = threshold(H, a, b, K)
        assert T >= 54*K*P and T % P == 0
        assert not avoids(b, a, K, K)
        assert verify(54*P+1, H, a, b, ((54*P+1)*H-1)//P, marker)
        assert (T+K) < (8*(1+5*(K+1))+4)*(K+1)*P
        stats["converse examples"] += 1

    # In Fig. 2 all affected tiles meet one of the two full columns.
    local = ((-5,0,5,4), (-4,4,4,5), (-3,9,4,5), (-3,14,5,4),
             (0,0,5,4), (1,4,5,4), (2,8,4,5), (3,13,4,5))
    cells = Counter((i,j) for x,y,w,h in local
                    for i in range(x,x+w) for j in range(y,y+h))
    assert max(cells.values()) == 1
    missing = [[y for y in range(18) if not cells[x, y]] for x in range(-1,4)]
    assert missing == [[], list(range(4,9)), list(range(8,14)), list(range(13,18)), []]
    print("Cluster heights", list(map(len, missing)))
    print(dict(sorted(stats.items())))
    print('PASS')


if __name__ == "__main__":
    main()
