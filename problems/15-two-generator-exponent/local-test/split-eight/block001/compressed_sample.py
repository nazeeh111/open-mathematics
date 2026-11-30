"""Bounded (0,0,1) elimination after quotienting by certified even relations."""

from random import Random
from time import monotonic
from oracle import Block
from sample import family, axpy, scaled
from high import High

F = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
SQ = (0, 1, 3, 2)
TEICH = (0, 1, 4, 15)


def digits(x):
    lo = (x % 2) | (((x >> 2) % 2) << 1)
    u = TEICH[lo]
    return lo, (((x % 4 - u % 4) % 4) // 2) | ((((x // 4 - u // 4) % 4) // 2) << 1)


DIGITS = list(map(digits, range(16)))


class Compressed:
    def __init__(self, H):
        self.H = H
        self.units = {}
        self.evens = {}
        self.size = 0
        self.maxwidth = 0
        self.act = [[H.times(f, v) for v in range(1 << (2 * H.h))] for f in range(4)]

    def pack(self, row):
        lo = {}
        hi = 0
        for k, c in row.items():
            a, b = DIGITS[c]
            if a:
                lo[k] = a
            hi ^= self.act[b][self.H.cols[k]]
        return lo, hi

    def add_scaled(self, v, s, t, row):
        w, h = row
        s ^= self.act[t][h]
        for k, c in w.items():
            b = F[t][c]
            a = v.get(k, 0)
            if a:
                s ^= self.act[SQ[F[a][b]]][self.H.cols[k]]
            z = a ^ b
            if z:
                v[k] = z
            else:
                v.pop(k, None)
        return s

    def even(self, s, insert=False):
        # Pivots are GF(4) coefficients in packed two-bit lanes.
        while s:
            j = 2 * ((s.bit_length() - 1) // 2)
            r = self.evens.get(j)
            a = (s >> j) & 3
            if r is None:
                if insert:
                    self.evens[j] = self.act[F[a][a]][s]
                return False
            s ^= self.act[a][r]
        return True

    def reduce(self, row, keep):
        v, s = self.pack(row)
        while v:
            self.maxwidth = max(self.maxwidth, len(v))
            k = max(v)
            p = self.units.get(k)
            a = v[k]
            if p is None:
                if not keep:
                    return False
                u = F[a][a]
                w = {j: F[u][c] for j, c in v.items()}
                h = self.act[u][s]
                self.units[k] = w, h
                self.size += len(w)
                double = 0
                for j, c in w.items():
                    double ^= self.act[c][self.H.cols[j]]
                self.even(double, True)
                return True
            s = self.add_scaled(v, s, a, p)
        return self.even(s, keep)


def main():
    B = Block()
    H = High(B)
    C = Compressed(H)
    rng = Random(2049001)
    target = B.target()
    for i in range(100):
        _, v = family(B, rng, i)
        _, w = family(B, rng, i + 1)
        t = 1 + i % 3
        z = v.copy()
        axpy(z, TEICH[t], w)
        l, h = C.pack(v)
        h = C.add_scaled(l, h, t, C.pack(w))
        assert (l, h) == C.pack(z)
        assert C.pack(scaled(v, TEICH[t])) == (
            {k: F[t][c] for k, c in C.pack(v)[0].items()},
            C.act[t][C.pack(v)[1]],
        )
    assert C.pack(target) == ({}, H.targets)
    rng = Random(2049001)
    start = monotonic()
    for i in range(1, 40001):
        _, v = family(B, rng, i)
        C.reduce(v, True)
        if i % 1000 == 0:
            if C.reduce(target, False):
                break
            if C.size > 1_500_000 or C.maxwidth > 20_000 or monotonic() - start > 90:
                print("Stopped at soft fill or time limit.")
                break
    print("GF(4) high dimension", H.h, "target syndrome", H.targets)
    print("100 Teichmueller carry and scaling comparisons passed.")
    print(
        "Rows",
        i,
        "unit pivots",
        len(C.units),
        "new high dimension killed",
        len(C.evens),
        "stored low coefficients",
        C.size,
        "max intermediate low support",
        C.maxwidth,
    )
    print(
        "Target in sampled span plus certified even relations:", C.reduce(target, False)
    )


if __name__ == "__main__":
    main()
