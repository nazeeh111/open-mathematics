"""Arithmetic checks for the unrestricted integer criterion. No external libraries."""
from collections import Counter
from functools import cache
from itertools import product, combinations
from math import comb


def direct(n, edges):
    # Split the edges into two halves. An even subset uses the same
    # odd-degree vertices on both sides. This lists every mask once.
    halves = []
    for a, b in [(0, len(edges)//2), (len(edges)//2, len(edges))]:
        by = {}
        for z in range(1 << (b-a)):
            t = 0
            for i in range(a, b):
                if z >> (i-a) & 1:
                    u, v = edges[i]
                    t ^= (1 << u) ^ (1 << v)
            by.setdefault(t, []).append(z << a)
        halves.append(by)
    pairs = [x | y for t, xs in halves[0].items()
             for x in xs for y in halves[1].get(t, ())]
    E = (1 << len(edges)) - 1
    assert E in pairs and len(set(pairs)) == len(pairs) == 1 << (len(edges)-n+1)

    @cache
    def calc(mask):
        return 1 - sum(calc(x) for x in pairs if x & 1 and x != mask and (x & mask) == x)

    return calc(E)


def transfer(q):
    # Every entry from the four colours of a labelled array.
    m = Counter()
    for a, b, c, d in product([1 << j for j in range(q)], repeat=4):
        m[a ^ b ^ c ^ d, a ^ b, a ^ c] += 1
    states = {D: set() for D, _, _ in m}
    for D, i, j in m:
        states[D].update([i, j])
    assert len(states) == 1 + comb(q, 2) + comb(q, 4)
    for D, r in states.items():
        k = D.bit_count()
        assert len(r) == {0: 1+comb(q, 2), 2: 2*q-2, 4: 6}[k]
        for a, b in product(r, repeat=2):
            if not D:
                x = q if not (a or b) else 2 if not a or not b or a == b else 0
            elif k == 2:
                x = 2 if a in (0, D) and b in (0, D) else int(
                    a in (0, D) or b in (0, D) or (a & ~D) == (b & ~D))
            else:
                x = int((a & b).bit_count() == 1)
            assert m[D, a, b] == x


def traces(n):
    # Pairs record the constant and linear coefficients.
    a, b = (2, 0), (2, 1)
    r, s = 2, 6
    for _ in range(2, n+1):
        a, b = b, (2*b[0], 2*b[1]+b[0]-4*a[0])
        r, s = s, 6*s-16*r
    return b[1] - (1 << (n-1)) - (s-3*2**n)//2 - (4**n+2*(-2)**n)//4


def formula(n):
    a, b = 2, 3
    for _ in range(2, n+1):
        a, b = b, 3*b-4*a
    z = 2-n-b-2**(n-1)-(-1)**n
    assert (z & -z) == (n & -n)
    return z*2**(n-1)


def wreath(n):
    return [(2*i+a, 2*((i+1) % n)+b)
            for i in range(n) for a, b in product(range(2), repeat=2)]


if __name__ == "__main__":
    for q in range(4, 10):
        transfer(q)
    for k in range(4, 257):
        assert traces(k) == formula(k)
    assert direct(5, list(combinations(range(5), 2))) == 0
    for k in range(4, 7):
        assert direct(2*k, wreath(k)) == formula(k)
    print("Checked all square arrays on 4 to 9 colours, traces through 256, K5 and W4 to W6.")
