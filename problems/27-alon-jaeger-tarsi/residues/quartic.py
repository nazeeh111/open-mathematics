"""Check the polynomial identity and the remaining tensor rank ranges."""

from collections import Counter
from itertools import combinations_with_replacement
from math import factorial


def multiply(f, g):
    prod = Counter()
    for u, a in f.items():
        for v, b in g.items():
            prod[tuple(sorted(u + v))] += a * b
    return {u: a % 5 for u, a in prod.items() if a % 5}


def add(*terms):
    ans = Counter()
    for scalar, f in terms:
        for k, v in f.items():
            ans[k] += scalar * v
    return {u: a % 5 for u, a in ans.items() if a % 5}


def power(v, m):
    ans = {(): 1}
    for _ in range(m):
        ans = multiply(ans, v)
    return ans


def identity():
    # Independent variables for the 20 lifts. Each polynomial is keyed
    # by its sorted tuple of variables, repeated by multiplicity.
    e = [{(i,): 1} for i in range(20)]
    h = add(*[(1, v) for v in e])
    z = []
    for i in range(0, 20, 4):
        total = add(*[(1, v) for v in e[i : i + 4]])
        for v in e[i : i + 4]:
            z.append(add((1, v), (1, total), (2, h)))
    B = add((2, power(h, 2)), *[(1, power(v, 2)) for v in z])
    Q = add((2, power(h, 4)), (3, power(B, 2)), *[(-1, power(v, 4)) for v in z])
    for key in combinations_with_replacement(range(20), 4):
        # Extract the coefficient directly in the outside product
        # with Y5 = -(Y1+Y2+Y3+Y4).
        wanted = 0
        if len(set(key)) == 4:
            a, b, c, d, last = (sum(j // 4 == i for j in key) for i in range(5))
            wanted = (-1) ** (4 - last) * factorial(4 - last)
            for val in (a, b, c, d):
                wanted //= factorial(val)
        if (24 * Q.get(key, 0) - wanted) % 5 != 0:
            raise ArithmeticError((key, wanted, Q.get(key)))
    print("Quartic identity checked on 8855 degree-four monomials")


def rank():
    rows = []
    for r in range(8, 16):
        cap = 2 * r + 5 if r < 15 else 40
        for t in range(2 * r - 16, r + 1):
            D = t * (t + 1) // 2 - (t % 5 == 3)
            s = r - t
            if D + 3 * s <= cap:
                rows.append((r, t, s, D, cap - D - 3 * s))
    if rows != [(8, 2, 6, 3, 0), (8, 3, 5, 5, 1), (9, 3, 6, 5, 0)]:
        raise ArithmeticError(rows)
    print("Remaining ranks", rows)


if __name__ == "__main__":
    identity()
    rank()
