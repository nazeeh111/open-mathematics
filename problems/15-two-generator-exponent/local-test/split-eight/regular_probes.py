"""Restrict all three value-algebra projections to actual order-96 regular laws."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent / "covers"))
from test import I, mul, bits, xor
from sylow import setup, rank_two, MUL
import regular
import permutation as pm


def main():
    _, gens = setup(96)
    G = [(0, I)]
    idx = {G[0]: 0}
    for x in G:
        for g in gens:
            y = mul(x, g)
            if y not in idx:
                idx[y] = len(G)
                G.append(y)
    even = regular.run(96, export=True)
    piv = {v.bit_length(): v for v in even}
    n = len(G)
    dim = n * (n + 1) // 2
    normal = []
    for i in range(dim):
        if i + 1 in piv:
            normal.append(xor(normal[j] for j in bits(piv[i + 1] ^ (1 << i))))
        else:
            normal.append(1 << sum(j + 1 not in piv for j in range(i)))

    def qr(a, i):
        j = idx[mul((a, I), G[i])]
        return normal[i] ^ normal[j] ^ normal[pm.central(min(i, j), max(i, j))]

    def cross(a, i, j):
        p = (i, idx[mul((a, I), G[i])])
        q = (j, idx[mul((a, I), G[j])])
        return xor(
            normal[pm.central(min(k, l), max(k, l))] for k in p for l in q if k != l
        )

    def proj(e, m):
        det = MUL[m & 3][m >> 6] ^ MUL[(m >> 2) & 3][(m >> 4) & 3]
        return e | (det << 1) | ((e * m) << 3)

    vals = {}
    contradictions = {}
    for a, h in G:
        if h != I or not rank_two(a):
            continue
        for i, (_, h1) in enumerate(G):
            for j in range(i + 1):
                h2 = G[j][1]
                if i == j:
                    row = qr(a, i)
                    v = proj(1, h1)
                else:
                    row = cross(a, i, j)
                    v = proj(0, h1 ^ h2) ^ proj(1, h1) ^ proj(1, h2)
                while row and row.bit_length() in vals:
                    t, w = vals[row.bit_length()]
                    row ^= t
                    v ^= w
                if row:
                    vals[row.bit_length()] = row, v
                else:
                    while v and v.bit_length() in contradictions:
                        v ^= contradictions[v.bit_length()]
                    if v:
                        contradictions[v.bit_length()] = v
    print(
        "good span",
        len(vals),
        "inconsistent projections",
        list(contradictions.values()),
    )


if __name__ == "__main__":
    main()
