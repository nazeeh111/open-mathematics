"""Finite part of the stable-cut bound, using only integer permutations."""
from itertools import product
from math import gcd


def adjacent(i, m):
    """All disjoint adjacent swaps of the integer interval [i,m]."""
    if i > m:
        yield ()
        return
    for a in adjacent(i+1, m):
        yield (i,)+a
    if i < m:
        for a in adjacent(i+2, m):
            yield (i+1, i)+a


def reflections(n):
    middle = () if n % 2 else (n//2,)
    for a in adjacent(1, (n-1)//2):
        b = (0,)+a+middle+tuple(n-i for i in reversed(a))
        r = tuple(-v % n for v in b)
        assert all(r[r[i]] == i for i in range(n))
        assert all(abs(i+r[i]-n) <= 1 for i in range(1, n))
        yield r


def order(t):
    """Uniform cycle length dividing n/gcd(n,2), or zero."""
    n = len(t)
    size = n//gcd(n, 2)
    seen = set()
    length = 0
    for x in range(n):
        if x in seen:
            continue
        j = x
        k = 0
        while j not in seen:
            seen.add(j)
            k += 1
            j = t[j]
        if k <= 1 or size % k or (length and k != length):
            return 0
        length = k
    return length


def admissible(t, length):
    n = len(t)
    a = (n*(n+1)-2)//3
    u = t
    good = list(range(n))
    for _ in range(length//2):
        if not good:
            break
        good = [h for h in good
                if sum(abs((i-h) % n-(j-h) % n) for i, j in enumerate(u))
                in (a, a+2)]
        u = tuple(t[j] for j in u)
    return good


def check(n):
    R = list(reflections(n))
    tested = uniform = passed = 0
    for d in range(1, (n+1)//2):
        S = [tuple((r[(i-d) % n]+d) % n for i in range(n)) for r in R]
        for x, y in product(R, S):
            tested += 1
            t = tuple(y[v] for v in x)
            length = order(t)
            if length:
                uniform += 1
                if admissible(t, length):
                    passed += 1
    print(n, len(R), tested, uniform, passed, flush=True)
    return len(R), tested, uniform, passed


if __name__ == "__main__":
    print("n, reflections per cut, products, allowed cycle lengths, survivors")
    for n, totals in [(4, (1, 1, 1, 1)), (7, (3, 27, 18, 5)),
                      (10, (5, 100, 22, 0)), (13, (13, 1014, 528, 0)),
                      (16, (21, 3087, 381, 0)), (19, (55, 27225, 12980, 0))]:
        assert check(n) == totals
