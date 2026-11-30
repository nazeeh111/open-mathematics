"""Independent multiplicities from matrix ranks, centralizers and modular Fourier inversion."""

from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from verify_dependence import IDENTITY as I, multiply, determinant


def main():
    P = 2013265921
    assert P > 15360 * 15361 // 2 and all(P % i for i in range(2, isqrt(P) + 1))
    z = pow(31, (P - 1) // 15, P)
    assert pow(z, 15, P) == 1 and pow(z, 5, P) != 1 and pow(z, 3, P) != 1
    S = [g for g in range(256) if determinant(g) == 1]
    tab = [[multiply(i, j) for j in range(256)] for i in range(256)]
    inv = {i: next(j for j in S if tab[i][j] == I) for i in S}
    cyc = [I]
    for _ in range(4):
        cyc.append(tab[22][cyc[-1]])
    Cs = [tab[c][s] for c in cyc for s in [I, 130, 195]]
    classes = {g: min(tab[tab[h][g]][inv[h]] for h in S) for g in S}
    class_size = Counter(classes.values())

    def order(g):
        x = I
        for i in range(1, 61):
            x = tab[x][g]
            if x == I:
                return i
        raise AssertionError

    st = {g: {1: 4, 2: 0, 3: 1, 5: -1}[order(g)] for g in S}
    afix = {}
    for u, c in product(S, Cs):
        piv = {}
        for i in range(8):
            x = (1 << i) ^ tab[tab[u][1 << i]][c]
            while x.bit_length() in piv:
                x ^= piv[x.bit_length()]
            if x:
                piv[x.bit_length()] = x
        afix[u, c] = 1 << (8 - len(piv))

    def f(u, t, c):
        if classes[u] != classes[inv[t]]:
            return 0
        return afix[u, c] * (60 // class_size[classes[u]])

    tr = {}
    for u, t, c in product(S, S, Cs):
        n = f(u, t, c)
        m = f(tab[u][u], tab[t][t], tab[c][c])
        tr[u, t, c] = n + (n * n - m) // 2

    def coefficient(k):
        # Convolve the C5 eigenprojector with each central A5 block projector.
        raw = {
            v: pow(z, (-3 * k * i) % 15, P) * pow(5, -1, P) % P
            for i, v in enumerate(cyc)
        }
        stein = {
            v: sum(w * st[tab[inv[h]][v]] for h, w in raw.items()) * pow(15, -1, P) % P
            for v in S
        }
        return {g: ((raw.get(g, 0) - stein[g]) % P, stein[g]) for g in S}

    for b, c, e in [(0, 0, 1), (0, 0, 2), (1, 0, 1), (2, 0, 2), (3, 0, 2), (4, 0, 1)]:
        L = coefficient(b + c)
        R = coefficient(b)
        C = {
            v: pow(z, (-3 * c * (i // 3) - 5 * e * (i % 3)) % 15, P)
            * pow(15, -1, P)
            % P
            for i, v in enumerate(Cs)
        }
        vals = []
        for a, d in [(0, 0), (1, 0), (0, 1), (1, 1)]:
            vals.append(
                sum(n * L[u][a] * R[t][d] * C[k] for (u, t, k), n in tr.items()) % P
            )
        assert vals == ([314726, 0, 0, 0] if b == 0 else [139860, 69900, 69900, 34980])
        print((b, c, e), vals)


if __name__ == "__main__":
    main()
