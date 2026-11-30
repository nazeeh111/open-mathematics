"""Independent full-tensor replay of matched covers and the 75 Fourier projections."""

from collections import Counter
from functools import cache
from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from verify_dependence import IDENTITY as I, multiply, determinant


def bits(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x ^= bit


def reduce_row(v, rows):
    while v and (w := rows.get(v.bit_length())) is not None:
        v ^= w
    return v


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    sl = [x for x in range(256) if determinant(x) == 1]
    mm = {h: [multiply(h, v) for v in range(256)] for h in sl}

    def mul(x, y):
        a, h = x
        b, k = y
        return a ^ mm[h][b], mm[h][k]

    def power(g, n):
        v = (0, I)
        for _ in range(n):
            v = mul(v, g)
        return v

    a = (0, 69)
    b = next(
        (0, h)
        for h in sl
        if h != I
        and power((0, h), 3) == (0, I)
        and mul(a, (0, h)) != (0, I)
        and power(mul(a, (0, h)), 5) == (0, I)
    )
    G = [(0, I)]
    ids = {G[0]: 0}
    for g in G:
        for s in ((I, I), a, b):
            t = mul(g, s)
            if t not in ids:
                ids[t] = len(G)
                G.append(t)
    assert len(G) == 15360

    def prod(i, j):
        return ids[mul(G[i], G[j])]

    def bad(q, order):
        g = G[q]
        assert power(g, order) == G[0] and power(g, order // 2) != G[0]
        assert g[1] != I or determinant(g[0]) == 0

    lin = {}
    for indices in json.loads(
        (HERE.parents[1] / "free-class-two" / "linear-15360.json").read_text()
    ):
        v = reduce_row(sum(1 << i for i in indices), lin)
        assert v
        lin[v.bit_length()] = v
    p = []
    D = 0
    for i in range(len(G)):
        if v := lin.get(i + 1):
            z = 0
            for j in bits(v ^ (1 << i)):
                z ^= p[j]
        else:
            z = 1 << D
            D += 1
        p.append(z)
    assert D == 82

    def tensor(x, y):
        return sum(x << (D * j) for j in bits(y))

    def trace(sequence):
        out = [0] * D
        prefix = 0
        for i in sequence:
            v = p[i]
            for j in bits(v):
                out[j] ^= prefix
            prefix ^= v
        return sum(x << (D * j) for j, x in enumerate(out))

    @cache
    def partition(q, h):
        J = [0]
        known = {0}
        for i in J:
            for g in (q, h):
                v = prod(g, i)
                if v not in known:
                    known.add(v)
                    J.append(v)

        def pieces(g):
            pool = set(J)
            cycles = []
            while pool:
                u = min(pool)
                seq = [u]
                for _ in range(3):
                    seq.append(prod(g, seq[-1]))
                assert (
                    prod(g, seq[-1]) == u
                    and all(x in pool for x in seq)
                    and len(set(seq)) == 4
                )
                pool.difference_update(seq)
                cycles.append(seq)
            return cycles

        return pieces(q), pieces(h)

    rows = {}
    counts = Counter()
    for data in json.loads((HERE / "valid-basis.json").read_text()):
        kind, q, *args = data
        counts[kind] += 1
        if kind == "cover":
            h, *starts = args
            bad(q, 4)
            bad(h, 4)
            assert starts and all(0 <= s < len(G) for s in starts)
            seqs = [
                [prod(o[t], s) for t in range(4) for s in starts for o in lists]
                for lists in partition(q, h)
            ]
            assert Counter(seqs[0]) == Counter(seqs[1])
            v = trace(seqs[0]) ^ trace(seqs[1])
        else:
            i, j = args
            assert kind in ("deco", "inv")
            bad(q, 2 if kind == "inv" else 4)

            def orbit(i):
                seq = [i]
                for _ in range(3):
                    seq.append(prod(q, seq[-1]))
                return [p[t] for t in seq]

            c, d = orbit(i), orbit(j)
            if kind == "inv":
                u, v = c[0] ^ c[1], d[0] ^ d[1]
                v = tensor(u, u) if i == j else tensor(u, v) ^ tensor(v, u)
            else:
                v = 0
                for x, y in zip(c, d):
                    v ^= tensor(x, x) if i == j else tensor(x, y) ^ tensor(y, x)
        w = reduce_row(v, rows)
        assert w
        rows[w.bit_length()] = w
    assert len(rows) == 3235
    # Reduce AFTER character summation, retaining all D^2 ordered entries.
    raw = {}
    for m, n, l in product(range(5), range(5), range(3)):
        h = power((0, 22), m)[1]
        A = mm[power((0, 22), n)[1]][(I, 130, 195)[l]]
        x = p[ids[0, h]] ^ p[ids[A, h]]
        raw[m, n, l] = tensor(x, x)
    # Reciprocal field polynomial T^4+T^3+1. The root of X^4+X+1
    # corresponding to the original Fourier convention is here T^{-1}.
    tp = [1]
    for _ in range(14):
        v = tp[-1] << 1
        tp.append(v ^ 25 if v & 16 else v)
    assert len(set(tp)) == 15 and tp[0] == 1
    actual = {}
    for b, c, e in product(range(5), range(5), range(3)):
        planes = [0] * 4
        for (m, n, l), z in raw.items():
            scalar = tp[(3 * (b * m + c * n) + 5 * e * l) % 15]
            for j in bits(scalar):
                planes[j] ^= z
        actual[b, c, e] = any(reduce_row(v, rows) for v in planes)
    recorded = {
        (b, c, e): bool(v)
        for b, c, e, v in json.loads((HERE / "fourier-result.json").read_text())
    }
    assert actual == recorded
    print(
        f"Verified {len(rows)} independent lawful full-tensor rows, by type {dict(counts)}."
    )
    print("Surviving projections:", [k for k, v in actual.items() if v])
    # Ordinary character multiplicities by modular Fourier inversion with
    # a prime larger than the full rank. Each answer is then an integer
    # in [0, dimension], so its residue determines it uniquely.
    prime = 2013265921
    from math import isqrt

    assert all(prime % d for d in range(2, isqrt(prime) + 1))
    root = pow(31, (prime - 1) // 15, prime)
    assert (
        pow(root, 15, prime) == 1
        and pow(root, 3, prime) != 1
        and pow(root, 5, prime) != 1
    )
    pow5 = [power((0, 22), j)[1] for j in range(5)]
    fix = {}
    for i, j, k, l in product(range(5), range(5), range(5), range(3)):
        h, g = pow5[i], pow5[j]
        v = mm[pow5[k]][(I, 130, 195)[l]]
        fa = sum(multiply(mm[h][x], v) == x for x in range(256))
        fh = sum(mm[mm[h][x]][g] == x for x in sl)
        f = fa * fh
        fix[i, j, k, l] = f * (f + 1) // 2
    full = len(G) * (len(G) + 1) // 2
    assert prime > full
    count = {}
    for b, c, e in actual:
        s = sum(
            n * pow(root, (-3 * ((b + c) * i + b * j + c * k) - 5 * e * l) % 15, prime)
            for (i, j, k, l), n in fix.items()
        )
        count[b, c, e] = s * pow(375, -1, prime) % prime
        assert 0 <= count[b, c, e] <= full
    remaining = sum(count[k] for k, v in actual.items() if v)
    assert sum(count.values()) == 23597088 and remaining == 1888012
    print(
        "Compatible block coordinates:",
        sum(count.values()),
        "; six remaining:",
        remaining,
    )


if __name__ == "__main__":
    main()
