"""Check the two transfer inequalities by direct cyclic orders of the pivots.

Each ordinary block precedes every later block. A path in a gap uses at
most one word in a given block. Status includes whether the two outer
steps of the gap are legal. Length-two augmented inputs are counted.
"""
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent


def arc(g, a, b):
    return bool((g[a] >> b) & 1)


@cache
def words(g, block):
    ans = Counter()
    for r in range(1, len(block)+1):
        for w in permutations(block, r):
            if all(arc(g, u, v) for u, v in zip(w, w[1:])):
                ans[sum(1 << i for i in w), w[0], w[-1]] += 1
    return ans


def count(g, k, sizes, split):
    groups, start = [], k
    for size in sizes:
        block = tuple(range(start, start+size))
        assert all(arc(g, u, v) for u in range(k, start) for v in block)
        groups.append(block)
        start += size
    assert start == len(g)
    A = range(k, k+sum(sizes[:split]))
    B = range(A.stop, len(g))
    assert A and B
    U = [sum(arc(g, b, x) for b in B) for x in range(k)]
    V = [sum(arc(g, x, a) for a in A) for x in range(k)]
    Z, P, Q = Counter(), Counter(), Counter()
    for length in range(1, k+1):
        for chosen in combinations(range(k), length):
            for perm in permutations(chosen[1:]):
                piv = (chosen[0], *perm)
                pairs = tuple(zip(piv, piv[1:]+piv[:1]))
                # Bit 0 means A visited, bit 1 B visited, bit 2 first step
                # illegal and bit 3 current last step illegal.
                dp = {(0,)*length: 1}
                for i, block in enumerate(groups):
                    @cache
                    def options(j, tag):
                        x, y = pairs[j]
                        opt = Counter({(0, tag): 1})
                        for (mask, a, b), mult in words(g, block).items():
                            wrong = tag & 4 if tag else 4*int(not arc(g, x, a))
                            if i < split and wrong:
                                continue
                            visit = (tag & 3) | (1 if i < split else 2)
                            status = visit | wrong | 8*int(not arc(g, b, y))
                            opt[mask, status] += mult
                        return opt

                    update = Counter()
                    for state, ways in dp.items():
                        local = {(0, ()): ways}
                        for j, tag in enumerate(state):
                            new = Counter()
                            for (seen, out), n in local.items():
                                for (mask, st), mult in options(j, tag).items():
                                    if not seen & mask:
                                        new[seen | mask, out+(st,)] += n*mult
                            local = new
                        for (_, status), n in local.items():
                            update[status] += n
                    dp = update
                for status, n in dp.items():
                    if any((not val and not arc(g, x, y)) or
                           (val & 2 and val & 8)
                           for val, (x, y) in zip(status, pairs)):
                        continue
                    a = sum(bool(t & 1) for t in status)
                    b = sum(bool(t & 2) for t in status)
                    c = sum((t & 3) == 3 for t in status)
                    fp = sum(bool(t & 8) for t in status)
                    fq = sum(bool(t & 4) for t in status)
                    dest = {(0, 0): Z, (1, 0): P, (0, 1): Q}.get((fp, fq))
                    if dest is not None:
                        dest[a, b, c] += n
    return U, V, Z, P, Q


def check(g, k, sizes, split):
    U, V, Z, P, Q = count(g, k, sizes, split)
    u, v = min(U), min(V)
    for (a, b, c), n in P.items():
        out = a, b+1, c+1
        assert a > c and (u-b)*n <= ((c+1)*b+1)*Z[out]+(c+1)*Q[out]
    for (a, b, c), n in Q.items():
        out = a+1, b, c+1
        assert b > c and (v-a)*n <= ((c+1)*a+1)*Z[out]+(c+1)*P[out]
    L = sum((a+b)*n for (a, b, _), n in Z.items())
    G = sum(P.values())+sum(Q.values())
    assert P[1, 0, 0] >= sum(V) and Q[0, 1, 0] >= sum(U)
    if k >= 3 and min(u, v) >= 3*k-3:
        M = Fraction(1, 2*k-2)
        for i in range(1, k):
            M = (1+i*M)/(2*k-2)
        factor = (k-1+Fraction(1, k))*M
        assert G <= factor*L <= L
    return u, v, L, G, G-L-sum(U)-sum(V), sum(Z.values())


def fixture(n, sizes, split):
    if n == 18:
        ref = (HERE / 'score-basin-W.txt').read_text().splitlines()
        g = tuple(map(int, ref[1].split()[1:]))
        total = int(ref[0].split()[1])
        data = ref[2:-1]
    else:
        ref = (HERE / 'score-basin-harden-check.txt').read_text().splitlines()
        g = tuple(map(int, ref[0].split()[1:]))
        total = int(ref[1].split()[2])
        data = (HERE / 'score-basin-harden-all.txt').read_text().splitlines()[:-2]
    assert len(g) == n
    def rotate(u):
        return 3*(u//3)+(u+1)%3
    assert all(arc(g, i, j) == arc(g, rotate(i), rotate(j))
               for i in range(n) for j in range(n))
    endA = 3+sum(sizes[:split])
    sums, number = 0, 0
    for row in data:
        a, b, *_, delta = map(int, row.split())
        if (a < 3 <= b < endA) or (a >= endA and b < 3):
            assert arc(g, a, b)
            sums += 3*delta
            number += 3
    u, v, L, G, change, used = check(g, 3, sizes, split)
    assert change == sums and G-L-change == number
    base = used
    start = 3
    for size in sizes:
        for (mask, a, b), mult in words(g, tuple(range(start, start+size))).items():
            if mask.bit_count() >= 3 and a == (mask & -mask).bit_length()-1 and arc(g, b, a):
                base += mult
        start += size
    assert base == total
    print('order', n, 'A', endA-3, 'B', n-endA, 'u', u, 'v', v, 'arcs', number,
          'lost', L, 'augmented gains', G, 'change', change)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    fixture(18, (3, 3, 3, 3, 3), 2)
    fixture(27, (6, 3, 3, 3, 3, 6), 3)
    fixture(27, (6, 3, 3, 3, 3, 6), 4)
