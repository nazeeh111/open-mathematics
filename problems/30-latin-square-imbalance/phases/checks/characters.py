"""Direct tests of the character formula, including small exceptional groups."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd, lcm, prod
from latin import prime
from phase import primitive, det


def test_group(M):
    H = list(product(*(range(m) for m in M)))
    q, N = lcm(*M), prod(M)

    def opposite(t):
        return tuple(-a % m for a, m in zip(t, M))

    def val(t, x):
        w = sum(a*b*(q//m) for a, b, m in zip(t, x, M)) % q
        return w*(q-w)
    pairs = [t for t in H if t <= opposite(t)]
    table = {t: [val(t, x) for x in H[1:]] for t in pairs}
    ranks = {p: sum(m % p == 0 for m in M) for p in range(2, N+1) if prime(p) and N % p == 0}
    scale = Fraction(2, N) * prod(Fraction(p*p, p*p-1) for p in ranks)
    coeff = {}
    for t in pairs:
        coeff[t] = scale*prod((1-Fraction(p**a, p*p)) for p, a in ranks.items()
                              if all(z % gcd(p, m) == 0 for z, m in zip(t, M)))
    count = 0
    for k in range(1, 7):
        for word in combinations_with_replacement(pairs, k):
            C = Counter(word)
            moment = all(6*sum(table[t][i] for t in word) == k*q*q
                         for i in range(N-1))
            predicted = all((2 if t == opposite(t) else 1)*C[t] == coeff[t]*k
                            for t in pairs)
            assert moment == predicted, (M, word)
            count += 1
    return count


def test():
    count = sum(test_group(ms) for ms in [
        (1,), (2,), (3,), (4,), (5,), (6,), (7,), (8,), (2, 2), (2, 3),
        (2, 4), (2, 2, 2), (3, 3), (2, 6), (4, 4)])
    print("Character lists, including repetitions and the zero character", count)
    tests = 0
    for h in range(3, 26):
        indices = primitive(h)
        k = len(indices)
        assert 2*k == h*h*prod(
            Fraction(d*d-1, d*d) for d in range(2, h+1) if prime(d) and h % d == 0)
        for u in product(range(h), repeat=2):
            if not any(u):
                continue
            Y = [det(u, v) % h for v in indices]
            assert 6 * sum(y*(h-y) for y in Y) == h*h*k
            tests += 1
    print("Nonzero differences in the codes for h=3 through 25", tests)


if __name__ == "__main__":
    test()
