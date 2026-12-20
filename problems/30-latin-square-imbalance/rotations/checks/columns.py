"""Finite equality cases and the crossing estimate, checked independently."""
from itertools import permutations


def value(p):
    return sum(abs(x-y) for x, y in zip(p, p[1:]+p[:1]))


def check(n):
    b = n//2+1
    c = n-1-b
    cap = (b+1)**2//2+(c+1)**2//2+2*c-2
    assert 4*cap <= n*n+6*n-15
    budget = [min((l+1)//2, (n-l+1)//2+1, n-l) for l in range(1, n)]
    assert cap == 2*sum(budget)
    a = (n*(n+1)-2)//3
    if n >= 13:
        assert cap < a
        return
    assert cap == a
    tight = []
    tested = 0
    for tail in permutations(range(2, n)):
        p = (0, 1)+tail
        if not all(2*i-n <= p[i] <= 2*i-1 for i in range(1, n)):
            continue
        tested += 1
        runs = [sum(p[i-1] >= l > p[i] for i in range(n)) for l in range(1, n)]
        assert all(u <= v for u, v in zip(runs, budget))
        assert 2*sum(runs) == value(p) <= cap
        if value(p) == a:
            tight.append(p)
    print("Order", n, "tested", tested, "tight", tight)
    assert len(tight) == {7: 1, 10: 2}[n]
    for p in tight:
        for q in tight:
            # Other column chosen independently. Cross ranks at origin 1
            # for order 7, and at origin 0 for order 10.
            if n == 7:
                assert abs((p[3]-1) % n+(q[-1]-1) % n-n) > 1
            if n == 10:
                assert abs(p[4]+q[-4]-n) > 1


if __name__ == "__main__":
    for size in range(7, 1501, 3):
        check(size)
    print("Crossing budget checked through order 1498")
