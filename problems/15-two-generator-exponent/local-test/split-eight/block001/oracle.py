"""Sparse GR(4,2) rows for the (0,0,1) projected exponent-eight problem."""

from array import array
from collections import Counter
from itertools import product
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from verify_dependence import IDENTITY as I, multiply, determinant


# Encode a+b*w by a+4*b (0<=a,b<4), where w^2+w+1=0.
def ring(a, b):
    return (a % 4) + 4 * (b % 4)


ROOT = (ring(1, 0), ring(0, 1), ring(-1, -1))
PLUS = [
    [ring((a % 4) + (b % 4), a // 4 + b // 4) for b in range(16)] for a in range(16)
]
SCALE = [[ring(t * (a % 4), t * (a // 4)) for a in range(16)] for t in range(4)]


def accum(out, key, value):
    z = PLUS[out.get(key, 0)][value]
    if z:
        out[key] = z
    else:
        out.pop(key, None)


class Block:
    def __init__(self):
        sl = [i for i in range(256) if determinant(i) == 1]
        tab = [[multiply(i, j) for j in range(256)] for i in range(256)]

        def mul(x, y):
            a, h = x
            b, k = y
            return (a ^ tab[h][b], tab[h][k])

        self.mul = mul

        def power(g, n):
            z = (0, I)
            for _ in range(n):
                z = mul(z, g)
            return z

        a = (0, 69)
        b = next(
            (0, h)
            for h in sl
            if h != I
            and power((0, h), 3) == (0, I)
            and mul(a, (0, h)) != (0, I)
            and power(mul(a, (0, h)), 5) == (0, I)
        )
        self.group = G = [(0, I)]
        self.ids = ids = {G[0]: 0}
        for g in G:
            for s in ((I, I), a, b):
                y = mul(g, s)
                if y not in ids:
                    ids[y] = len(G)
                    G.append(y)
        n = self.n = len(G)
        assert n == 15360
        self.bad = [
            q
            for q, g in enumerate(G)
            if power(g, 4) == G[0] and (g[1] != I or determinant(g[0]) == 0)
        ]
        self.badset = set(self.bad)
        u = [power((0, 22), j)[1] for j in range(5)]
        self.perms = perms = []
        for i, j, k, l in product(range(5), range(5), range(5), range(3)):
            c = tab[u[k]][(I, 130, 195)[l]]
            ma = [tab[tab[u[i]][x]][c] for x in range(256)]
            mh = {s: tab[tab[u[i]][s]][u[j]] for s in sl}
            perms.append(array("H", (ids[ma[x], mh[s]] for x, s in G)))
        # Canonicalize the first index and save a transporter for every vertex.
        self.transport = first = array("H", [0]) * n
        self.rep = rep = array("H", [0]) * n
        reps = []
        seen = set()
        self.stabsize = {}
        second = {}
        transporter = {}
        for r in range(n):
            if r in seen:
                continue
            reps.append(r)
            orbit = {p[r] for p in perms}
            stabilizer = [t for t, p in enumerate(perms) if p[r] == r]
            self.stabsize[r] = len(stabilizer)
            for x in orbit:
                first[x] = next(t for t, p in enumerate(perms) if p[x] == r)
                rep[x] = r
            seen.update(orbit)
            can = array("H", [0]) * n
            tt = array("b", [-1]) * n
            done = set()
            for v in range(n):
                if v in done:
                    continue
                orb = {perms[t][v] for t in stabilizer}
                ok = all(t % 3 == 0 for t in stabilizer if perms[t][v] == v)
                for x in orb:
                    can[x] = v
                    if ok:
                        tt[x] = next(t % 3 for t in stabilizer if perms[t][x] == v)
                done.update(orb)
            second[r] = can
            transporter[r] = tt
        self.reps = reps

        def ordered(i, j):
            t = first[i]
            r = rep[i]
            v = perms[t][j]
            l = transporter[r][v]
            return r * n + second[r][v], ((t + l) % 3 if l >= 0 else -1)

        self.columns = columns = {}
        for r in reps:
            for j in range(n):
                a, t = ordered(r, j)
                if a != r * n + j or t < 0:
                    continue
                b, s = ordered(j, r)
                assert s >= 0
                if a <= b:
                    columns[a] = len(columns)
        self.code = {}
        for r in reps:
            codes = array("i")
            for j in range(n):
                a, t = ordered(r, j)
                b, s = ordered(j, r)
                if t < 0:
                    assert s < 0
                    codes.append(-1)
                elif a <= b:
                    codes.append(6 * columns[a] + ((-t) % 3))
                else:
                    codes.append(6 * columns[b] + 3 + ((-s) % 3))
            self.code[r] = codes
        assert len(columns) == 314726
        self.column_keys = list(columns)

    def address(self, i, j):
        """Return index, sign, and exponent e of the scalar sign*w^e, or None."""
        if not (0 <= i < self.n and 0 <= j < self.n):
            raise ValueError("invalid raw coordinate index")
        t = self.transport[i]
        v = self.code[self.rep[i]][self.perms[t][j]]
        if v < 0:
            return None
        col, s = divmod(v, 6)
        return col, (-1 if s >= 3 else 1), (s % 3 - t) % 3

    def expanded(self, q, word):
        if not 0 <= q < self.n:
            raise ValueError("invalid quotient element")
        seq = []
        v = self.group[0]
        for _ in range(4):
            for i, s in word:
                if not 0 <= i < self.n:
                    raise ValueError("invalid kernel generator")
                seq.append((self.ids[self.mul(v, self.group[i])], s))
            v = self.mul(self.group[q], v)
        if v != self.group[0]:
            raise ValueError("fourth power must project to identity")
        return seq

    @staticmethod
    def raw(seq):
        # Signed chronological pairs are 2c+Gamma(a,a) in scaled coordinates.
        for n, (i, s) in enumerate(seq):
            yield i, i, s
            for j, t in seq[:n]:
                if i != j:
                    yield j, i, s * t

    def project(self, terms):
        out = {}
        for i, j, s in terms:
            v = self.address(i, j)
            if v is None:
                continue
            k, sign, e = v
            accum(out, k, SCALE[(sign * s) % 4][ROOT[e]])
        return out

    def norm(self, q, word):
        """Project a bad eighth-power relation for an integral generator word."""
        if q not in self.badset:
            raise ValueError("not a bad 2-element")
        return self.project(self.raw(self.expanded(q, word)))

    def shear(self, q, i, j):
        """Project the commutator increment after conjugation by x_j."""
        if q not in self.badset:
            raise ValueError("not a bad 2-element")
        return self.project((k, j, 2) for k, _ in self.expanded(q, [(i, 1)]) if k != j)

    def target(self):
        return self.project(self.raw(self.expanded(self.ids[I, I], [(0, 1)])))

    def average(self, terms):
        """Reference projection: sum over all group elements reaching canonical pairs."""
        sums = {}
        for i, j, s in terms:
            for t, p in enumerate(self.perms):
                a, b = p[i], p[j]
                sgn = 1
                if a > b:
                    a, b = b, a
                    sgn = -1
                key = a * self.n + b
                if key not in self.columns:
                    continue
                accum(sums, self.columns[key], SCALE[(s * sgn) % 4][ROOT[-t % 3]])
        for k in sums:
            a, b = divmod(self.column_keys[k], self.n)
            stabilizer = sum(p[a] == a and p[b] == b for p in self.perms)
            assert stabilizer % 2
            sums[k] = SCALE[pow(stabilizer, -1, 4)][sums[k]]
        return sums


def normal_terms(seq):
    counts = Counter()
    inversions = Counter()
    for j, s in seq:
        for i, c in counts.items():
            if i > j:
                inversions[j, i] += s * c
        counts[j] += s
    for i, a in counts.items():
        yield i, i, a
        for j, b in counts.items():
            if i < j:
                yield i, j, 2 * inversions[i, j] + a * b


def stream(B):
    for line in sys.stdin:
        request = json.loads(line)
        kind = request["kind"]
        if kind == "target":
            row = B.target()
        elif kind == "norm":
            row = B.norm(request["q"], request["word"])
        elif kind == "shear":
            row = B.shear(request["q"], request["i"], request["j"])
        elif kind == "column":
            i = request["index"]
            if not 0 <= i < len(B.column_keys):
                raise ValueError("invalid block column")
            print(json.dumps(divmod(B.column_keys[i], B.n)))
            continue
        elif kind == "group":
            i = request["index"]
            if not 0 <= i < B.n:
                raise ValueError("invalid group index")
            print(json.dumps(B.group[i]))
            continue
        else:
            raise ValueError("unknown row request")
        print(json.dumps([[k, v % 4, v // 4] for k, v in sorted(row.items())]))


def main():
    B = Block()
    if sys.argv[1:] == ["--jsonl"]:
        stream(B)
        return
    if sys.argv[1:]:
        raise SystemExit(
            "Use --jsonl for row queries, or no arguments to replay the checks."
        )
    t = B.target()
    assert t and all(not ((x & 1) or ((x >> 2) & 1)) for x in t.values())
    assert t == B.average(list(normal_terms(B.expanded(B.ids[I, I], [(0, 1)]))))
    rng = random.Random(2049)
    nnz = Counter()
    for k in range(512):
        q = rng.choice(B.bad)
        i = rng.randrange(B.n)
        j = rng.randrange(B.n)
        tag = k % 5
        if tag == 4:
            terms = [(v, j, 2) for v, _ in B.expanded(q, [(i, 1)]) if v != j]
            row = B.shear(q, i, j)
        else:
            word = (
                [(i, 1)],
                [(i, 2)],
                [(i, 1), (j, 1)],
                [(i, -1), (j, -1), (i, 1), (j, 1)],
            )[tag]
            terms = list(normal_terms(B.expanded(q, word)))
            row = B.norm(q, word)
        if k < 20:
            assert row == B.average(terms)
        nnz[len(row)] += 1
    print("First-index orbits", len(B.reps), "; block coordinates", len(B.columns))
    print("Target (column: encoded coefficient)", sorted(t.items()))
    print("20 sample rows and target agree with full group averaging.")
    print("512 sampled relation support sizes", dict(sorted(nnz.items())))


if __name__ == "__main__":
    main()
