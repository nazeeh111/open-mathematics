"""Exact finite checks of the base layout, its inverse ratios and Latin property."""
from math import isqrt

def primes(limit):
    return [q for q in range(3, limit+1, 2)
            if all(q % d for d in range(3, isqrt(q)+1, 2))]


def base(p):
    # Round p(1-1/sqrt(3))/2 with integer arithmetic. The inequalities
    # below say p - 2b is within 1 of p/sqrt(3).
    b = (p-isqrt(p*p//3))//2
    assert 3*(p-2*b-1)**2 < p*p < 3*(p-2*b+1)**2
    q = []
    for x in range(p):
        t = (4*x+2*b+1) % (4*p)
        q.append((min(t, 4*p-t)-1)//2)
    assert sorted(q) == list(range(p))
    assert q[0] == b
    assert {x for x in range(p) if q[x] < b} == {p-i for i in range(1, b+1)}
    result = [-1] + [t-(t>b) for t in q[1:]]
    assert sorted(result[1:]) == list(range(p-1))
    return b, q, result


def actual(p, q):
    return {c: sum(abs(q[x]-q[x*c % p]) for x in range(1, p))
            for c in range(2, p)}


def latin(p, q, check_all=True):
    # Recover the square and independently locate each symbol.
    n = p-1
    target = list(range(n))
    positions = [[q[(i+1)*(j+1) % p] for j in target] for i in target]
    square = [[0]*n for _ in target]
    for i in target:
        for j in target:
            square[i][positions[i][j]] = j
    for t in square + list(zip(*square)):
        assert sorted(t) == target
    if check_all:
        D = actual(p, q)
        for i in target:
            for j in range(i):
                d = sum(abs(square[i].index(x)-square[j].index(x)) for x in target)
                assert d == D[(i+1)*pow(j+1, -1, p) % p]


def test():
    count = 0
    orders = primes(251)
    for p in orders:
        b, q, a = base(p)
        D = actual(p, a)
        assert 3*sum(D.values()) == p*(p-1)*(p-2)
        for c, d in D.items():
            count += 1
            assert d == D[pow(c, -1, p)] and d % 2 == 0
            if c == p-1:
                assert d == p-1+2*b*(p-2-b)
            else:
                overlap = sum(x*c % p <= b for x in range(1, b+1))
                assert 3*(d+2*(b-overlap)) == p*p-1
        if p <= 43:
            latin(p, a)
        if p == 5:
            assert sorted(D.values()) == [6, 6, 8]
    print("Base permutations", len(orders), "nonidentity ratios", count)


if __name__ == "__main__":
    test()
