"""Compute all base fractions and both signs of each doubling, from row pairs."""
from collections import defaultdict
from math import gcd
from audit import golay, pairs, scale, signs
from finite import det_search


def reduced(x, y, p):
    def trim(a):
        while a and not a[-1]:
            a.pop()
        return a

    def divide(r, b):
        r = r.copy()
        quotient = [0] * (len(r) + 1 - len(b))
        inverse = pow(b[-1], -1, p)
        while len(r) >= len(b):
            k = len(r) - len(b)
            c = quotient[k] = inverse * r[-1] % p
            for j, v in enumerate(b, k):
                r[j] = (r[j] - c * v) % p
            trim(r)
        return quotient, r

    u, v = rows = [list(i % p for i in row) for row in (x, y)]
    while v:
        u, v = v, divide(u, v)[1]
    quotients = [divide(a, u) for a in rows]
    assert not any(r for q, r in quotients)
    s = pow(quotients[0][0][0], -1, p)
    return tuple(tuple(i*s % p for i in q) for q, _ in quotients)


def test(p, rounds):
    rows = set(pairs(2*p))
    base_count = len(rows)//4
    assert base_count == {5: 32, 13: 16}[p]
    q = 2*p
    for j in range(rounds+1):
        classes = defaultdict(set)
        for x, y in rows:
            assert golay(x, y)
            classes[reduced(x, y, p)].add((x, y))
        assert len(classes) == base_count * (2**j)
        for (a, b), members in classes.items():
            assert len(a) == len(b) and a[0] == 1
            assert (b[-1]**2 + 1) % p == 0
            assert b == tuple(b[-1]*i % p for i in reversed(a))
            assert gcd(*(i for i, v in enumerate(a) if v)) == 1
            assert len(members) == 4
            x, y = next(iter(members))
            assert (scale(y[::-1], -1), x[::-1]) in members
            if j:
                # Independently rebuild the fraction from the inverse transform.
                eps = b[0] if b[0] == 1 else -1
                low = tuple((u+eps*v)*pow(2, -1, p) % p for u,v in zip(a,b))
                high = tuple((u-eps*v)*pow(2, -1, p) % p for u,v in zip(a,b))
                assert not any(low[q//2:]) and not any(high[:q//2])
                assert (low[:len(a)-q//2],high[q//2:]) in previous
            if q <= 20:
                assert det_search(a,b,q,p) == {q: members}
        print("prime, length, filters, degrees", p, q, len(classes),
              sorted({len(a)-1 for a, _ in classes}), flush=True)
        if j < rounds:
            previous = set(classes)
            rows = {(x+y,scale(x+scale(y,-1),eps))
                    for x,y in rows for eps in signs}
            q *= 2


if __name__ == "__main__":
    for p in (5, 13):
        test(p, 3)
