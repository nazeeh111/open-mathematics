"""Bounded sparse elimination of actual (0,0,1) relations over GR(4,2)."""

from collections import Counter
from random import Random
from time import monotonic
from oracle import Block, PLUS, SCALE, ring


def times(x, y):
    a, b = x % 4, x // 4
    c, d = y % 4, y // 4
    return ring(a * c - b * d, a * d + b * c - b * d)


MUL = [[times(x, y) for y in range(16)] for x in range(16)]
NEG = SCALE[3]


def unit(x):
    return bool(x & 5)


NORMAL = {
    x: next(k for k in range(16) if unit(k) and MUL[x][k] == (1 if unit(x) else 2))
    for x in range(1, 16)
}
HALF = {
    x: next(k for k in range(16) if MUL[2][k] == x) for x in range(16) if not unit(x)
}


def axpy(v, t, r):
    tbl = MUL[t]
    for k, z in r.items():
        y = PLUS[v.get(k, 0)][tbl[z]]
        if y:
            v[k] = y
        else:
            v.pop(k, None)


def scaled(v, t):
    return {k: y for k, z in v.items() if (y := MUL[t][z])}


class Echelon:
    def __init__(self):
        self.piv = {}
        self.nnz = 0
        self.widest = 0

    def reduce(self, row, store):
        v = row.copy()
        while v:
            self.widest = max(self.widest, len(v))
            k = max(v)
            c = v[k]
            old = self.piv.get(k)
            if old is None or (unit(c) and old[k] == 2):
                if not store:
                    return False
                v = scaled(v, NORMAL[c])
                self.piv[k] = v
                self.nnz += len(v) - (len(old) if old is not None else 0)
                if v[k] == 2:
                    w = scaled(v, 2)
                    if w:
                        self.reduce(w, True)
                if old is not None:
                    v = old.copy()
                    continue
                return True
            axpy(v, NEG[c if old[k] == 1 else HALF[c]], old)
        return True


def family(B, rng, n):
    q = rng.choice(B.bad)
    idx = rng.randrange(B.n)
    j = rng.randrange(B.n)
    crit = (0, B.ids[65, 65])
    if n % 3 == 0:
        idx = crit[n % 2]
    if n % 7 == 0:
        j = crit[(n // 7) % 2]
    kind = n % 8
    if kind in (0, 1, 2):
        return "singleton", B.norm(q, [(idx, 1)])
    if kind == 3:
        return "doubled letter", B.norm(q, [(idx, 2)])
    if kind == 4:
        return "commutator", B.norm(q, [(idx, -1), (j, -1), (idx, 1), (j, 1)])
    if kind == 5:
        return "shear", B.shear(q, idx, j)
    pair = B.norm(q, [(idx, 1), (j, 1)])
    if kind == 6:
        return "pair", pair
    axpy(pair, 3, B.norm(q, [(idx, 1)]))
    axpy(pair, 3, B.norm(q, [(j, 1)]))
    return "polar difference", pair


def main():
    B = Block()
    basis = Echelon()
    rng = Random(2049001)
    target = B.target()
    started = monotonic()
    counts = Counter()
    density = Counter()
    for n in range(1, 40001):
        typ, row = family(B, rng, n)
        counts[typ] += 1
        density[len(row)] += 1
        basis.reduce(row, True)
        if n % 1000 == 0:
            in_span = basis.reduce(target, False)
            if in_span:
                print("TARGET MEMBERSHIP FOUND; provenance replay required.")
                break
            if (
                basis.nnz > 1_500_000
                or basis.widest > 20_000
                or monotonic() - started > 90
            ):
                print("Stopped at soft fill or time limit.")
                break
    nu = sum(r[k] == 1 for k, r in basis.piv.items())
    print(
        "Rows",
        n,
        "unit pivots",
        nu,
        "even pivots",
        len(basis.piv) - nu,
        "stored coefficients",
        basis.nnz,
        "max intermediate support",
        basis.widest,
    )
    print("Target in sampled span:", basis.reduce(target, False))
    print("Types", dict(sorted(counts.items())))
    print("Support-size histogram", dict(sorted(density.items())))


if __name__ == "__main__":
    main()
