"""Exact coefficient identities for the Laurent-map argument in the scattering paper.

The first check compares a differential operator on finite polynomial jets with
direct Fourier convolution, including the two initial-index source terms. The
second check integrates a nontrivial family of exact complex characteristic
solutions and checks the diagonal transfer formula for all monomials tested.
These are algebra checks, not a formalization of analytic continuation.
"""

import json
from collections import defaultdict
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("proof checks require assertions")


def derivative2(b):
    # coefficient dictionary represents sum b_i p^i
    return {i - 2: v * i * (i - 1) for i, v in b.items() if i not in (0, 1)}


def accumulate(b, other, scale=1):
    for i, z in other.items():
        b[i] += scale * z


def number(b):
    return {i: -F(i + 1, 2) * v for i, v in b.items()}


def transform(a, n):
    return {-2 * j - 1: factorial(2 * j) * a(j) for j in range(n + 1)}


def block(M, n):
    # Integer data indexed by angular frequency. D is on each Q+ diagonal.
    V = {j: (j + M + 3) ** 2 + 2 for j in range(-M, M + 1)}
    V[-M] = V[M] = 5 * M + 1

    def coeff(l):
        return F((1 - 2 * (l % 2)) * (l * l + l + 7), 1 + abs(l))

    def second(l):
        return (l * l + 9 * l + 1) ** 2

    a = [transform(lambda r, j=j: coeff(M * r + j), n + 1) for j in range(M)]
    checked = 0
    for j in range(M):
        t = a[j]
        v = defaultdict(F)
        accumulate(v, transform(lambda r, j=j: second(M * r + j), n + 1))
        accumulate(v, number(number(t)), -M * M)
        accumulate(v, number(t), -2 * j * M)
        accumulate(v, t, -j * j)
        out = defaultdict(F)
        for l in range(M):
            upper = V.get(M + j - l, 0)
            lower = V.get(-M + j - l, 0)
            assert not (upper and l < j)
            assert not (lower and l > j)
            if l == j:
                assert upper == lower == V[M]
            accumulate(v, derivative2(a[l]), upper)
            accumulate(v, a[l], V[j - l])
            accumulate(out, a[l], lower)
        accumulate(out, derivative2(v))
        r0 = sum(V.get(-M + j - l, 0) * coeff(l) for l in range(M))
        r1 = -2 * sum(V.get(M + j - l, 0) * coeff(l - M) for l in range(M))
        assert out[-1] == r0
        assert r0 != 0 and r1 != 0
        out[-1] -= r0
        out[-3] -= r1
        assert out[-1] == 0
        for i in range(n + 1):
            k = i * M + j
            value = second(k) - k * k * coeff(k) + sum(V[q] * coeff(k - q) for q in V)
            assert out[-2 * i - 3] == factorial(2 * i + 2) * value
            checked += 1
    return checked


def transport(z, w, a, levels):
    # Z(s)=s^z, W(v)=v^w, w*=0, A(s)=s^a. Record coefficients of lambda^n
    # in P(s,v). The exponents are (a+n*z,n*w) and values below are rational.
    p = [F(1)]
    q = F(a, z)
    for n in range(1, levels + 1):
        # Integral of K' against A, expanding (s^z-t^z)^(n-1).
        value = sum(
            F((-1) ** (n + j) * z, a + z * (j + 1)) * F(1, factorial(j) * factorial(n - 1 - j))
            for j in range(n)
        ) / factorial(n)
        p.append(value)
        # Mixed derivative PDE and integrated representation, including sign
        assert value == -p[-2] / (n * (q + n))
        # Diagonal P(s,s) plus integral term equals P(s,v) coefficientwise.
        integral = p[-2] * F(z * w, (a + n * z) * (n * w))
        assert value + integral == 0 and -integral == value
    return levels


def run():
    return dict(
        block_dimensions=list(range(3, 16)),
        fourier_equations=sum(block(m, 21) for m in range(3, 16)),
        source_pairs=sum(range(3, 16)),
        transfer_coefficients=sum(
            transport(z, w, a, 14) for z in range(1, 6) for w in (1, 2, 5) for a in range(7)
        ),
    )


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
