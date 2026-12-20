"""Verify reciprocity, path components and endpoint interpolation exactly."""
from fractions import Fraction as F
from math import gcd


def labels(c):
    assert c not in (0, 1, -1)
    return (abs(1/(1+c)), abs(c/(1+c)))


def ratio(w, z):
    assert w > 0 and z > 0 and w != z
    if w+z == 1:
        return max(w, z)/min(w, z)
    assert abs(w-z) == 1
    return -max(w, z)/min(w, z)


def check(B):
    # Include both signs and every component with a prescribed edge.
    targets = {F(i, j): F((17*i+11*j) % 9-4, 4)
               for i in range(2, B+1) for j in range(1-i, i)
               if j and gcd(i, j) == 1}
    weights = {}
    steps = B+1
    length = 2*B+3

    def put(w, d):
        assert w not in weights and w > 0
        assert not d or w.numerator > 1
        weights[w] = d

    def ray(base, d):
        for i in range(steps):
            put(base+i, d)
            d = targets.get(ratio(base+i, base+i+1), 0)-d
        assert abs(d) <= steps+1
        for i in range(length):
            put(base+steps+i, (-1)**i*d*F(length-i, length))

    ray(F(1), F(0))
    ray(F(1, 2), F(0))
    for d in range(3, B*2+1):
        for k in range(1, (d+1)//2):
            if gcd(d, k) == 1:
                a = F(k, d)
                ray(a, F(0))
                ray(1-a, targets.get(ratio(a, 1-a), 0))
    tested = set(targets)
    for w in weights:
        tested.add(ratio(w, w+1))
        if w < 1 and w != F(1, 2):
            tested.add(ratio(w, 1-w))
        if w > 1:
            tested.add(ratio(w, w-1))
    for c in tested:
        w, z = labels(c)
        assert (z, w) == labels(1/c)
        assert ratio(w, z) == c
        err = weights.get(w, 0)+weights.get(z, 0)-targets.get(c, 0)
        assert abs(err) <= F(steps+1, length)
        if c in targets:
            assert err == 0
    print(f"height={B} targets={len(targets)} vertices={len(weights)}"
          f" checked edges={len(tested)}")


if __name__ == "__main__":
    for limit in (1, 2, 5, 11, 21):
        check(limit)
