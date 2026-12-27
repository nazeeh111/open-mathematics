"""Check a column certificate on dense matrices across and beyond order 28.

In the indicator for B = [-A | I] we select one copy of each
left column and three of each right column. The shifted subsets
represent nonzero coefficients. Characteristic five arithmetic only.
"""

from itertools import permutations, product
from math import factorial, prod


def matrix(u, v):
    return [
        [(int(i == j) + a * b) % 5 for j, b in enumerate(v)] for i, a in enumerate(u)
    ]


def permanent(u, v):
    # Expanding the permanent by the rows using the rank-one term
    # gives k! times the elementary symmetric function of degree k.
    # k >= 5 contributes zero.
    e = [1, 0, 0, 0, 0]
    for x, y in zip(u, v):
        for k in range(4, 0, -1):
            e[k] = (e[k] + x * y * e[k - 1]) % 5
    return sum(factorial(k) * t for k, t in enumerate(e)) % 5


def mul(A, x):
    return [sum(a * b for a, b in zip(row, x)) % 5 for row in A]


def certificate(n):
    # Keep all entries nonzero. A = I + u v^T is invertible
    # precisely when 1 + v^T u is nonzero.
    u = [i % 4 + 1 for i in range(n)]
    for d in product((1, 2, 3), repeat=min(4, n)):
        c = [1 + i % 3 for i in range(n - len(d))] + list(d)
        v = [z * pow(x, -1, 5) % 5 for x, z in zip(u, c)]
        if (1 + sum(c)) % 5 and permanent(u, v):
            return u, v
    raise ValueError(n)


def count(u, v, a, b):
    # The baseline coefficient of each original column is one.
    # Left choices are 1 + e_i with e_i in {0,1}. At a guessed
    # value h of v^T x, the right choice is forced to 1 + k_i.
    # Accumulate signed subset counts, and recover an actual x.
    signed, witness = 0, None
    for h in range(5):
        dp, paths = [1, 0, 0, 0, 0], {0: []}
        for r, s, t, w in zip(u, v, a, b):
            new, path = [0] * 5, {}
            for e in (0, 1):
                x = (t + 1 + e) % 5
                k = (x + r * h - w - 1) % 5
                if k == 4:
                    continue
                factor = (-1) ** (e + k) * (1, 3, 3, 1)[k]
                for j, values in paths.items():
                    pos = (j + s * x) % 5
                    new[pos] = (new[pos] + factor * dp[j]) % 5
                    path[pos] = values + [x]
            dp, paths = new, path
        signed += dp[h]
        if h in paths:
            witness = paths[h]
    return signed % 5, witness


def main():
    for n in (2, 3, 4, 5, 6, 7, 8, 27, 28, 29, 50, 101):
        u, v = certificate(n)
        A = matrix(u, v)
        assert all(all(row) for row in A)
        assert (1 + sum(x * y for x, y in zip(u, v))) % 5
        value = permanent(u, v)
        if n <= 8:
            exact = (
                sum(
                    prod(A[i][j] for i, j in enumerate(perm))
                    for perm in permutations(range(n))
                )
                % 5
            )
            assert exact == value
        for j in range(26):
            a = [(i * i + (j // 5) * i + j) % 5 for i in range(n)]
            b = [((j % 5) * i * i + i + j // 5) % 5 for i in range(n)]
            if j == 25:
                a = b = [0] * n
            total, x = count(u, v, a, b)
            # The indicator supplies (-1)^n, each row supplies 4!,
            # and the n negative columns supply a further (-1)^n.
            assert total == ((-1) ** n * value) % 5 != 0
            assert x is not None
            y = mul(A, x)
            assert all((r - t) % 5 and (s - w) % 5 for r, s, t, w in zip(x, y, a, b))
            if n == 28 and j == 25:
                print("n=28, u, v, witness and image")
                for row in (u, v, x, y):
                    print("".join(map(str, row)))
        print("n", n, "permanent", value, "signed sum", total, "26 target checks")


if __name__ == "__main__":
    main()
