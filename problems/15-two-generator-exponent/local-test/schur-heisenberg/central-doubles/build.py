"""Build fixed coset graphs and genuine Z/4 relations in either Heisenberg extension."""

from collections import deque
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from sylow import table, I, rank_two
from split_tools import columns, trace_pair


def m5(a, b):
    i, j, k, l = a
    u, v, w, z = b
    return (
        (i * u + j * w) % 5,
        (i * v + j * z) % 5,
        (k * u + l * w) % 5,
        (k * v + l * z) % 5,
    )


class Graph:
    def __init__(self, twist):
        ident = (1, 0, 0, 1)
        lifts = {I: ident}
        sl = [I]
        for h in sl:
            for a, s in ((69, (0, 1, 4, 0)), (45, (0, 4, 1, 4))):
                k = table[h][a]
                if k not in lifts:
                    lifts[k] = m5(lifts[h], s)
                    sl.append(k)
        coc = {
            (h, k): int(twist and m5(lifts[h], lifts[k]) != lifts[table[h][k]])
            for h in sl
            for k in sl
        }
        self.e = e = (0, I, 0)
        self.gens = gs = [(I, I, 0), (0, 69, 0), (0, 45, 0)]

        def mul(x, y):
            v, h, r = x
            w, k, d = y
            hw = table[h][w]
            return (
                v ^ hw,
                table[h][k],
                r ^ d ^ coc[h, k] ^ trace_pair(columns(v)[0], columns(hw)[1]),
            )

        self.mul = mul
        self.G = [e]
        self.words = words = {e: ""}
        for x in self.G:
            for j, g in enumerate(gs):
                y = mul(x, g)
                if y not in words:
                    words[y] = words[x] + str(j)
                    self.G.append(y)
        assert len(self.G) == 30720
        self.bad = []
        for g in self.G:
            y = mul(g, g)
            if mul(y, y) == e and (g[1] != I or not rank_two(g[0])):
                self.bad.append(g)
        k = mul(gs[1], gs[2])
        K = [e]
        while (x := mul(K[-1], k)) != e:
            K.append(x)
        assert len(K) == 5
        cos = {}
        self.reps = []
        for x in self.G:
            if x not in cos:
                for k in K:
                    cos[mul(k, x)] = len(self.reps)
                self.reps.append(x)
        n = len(self.reps)
        assert n == 6144
        self.moves = mv = [[cos[mul(x, g)] for g in gs] for x in self.reps]
        back = [[None] * 3 for _ in range(n)]
        for i, row in enumerate(mv):
            for j, t in enumerate(row):
                back[t][j] = i
        self.back = back
        self.edges = edges = [[None] * 3 for _ in range(n)]
        seen = {0}
        q = deque([0])
        while q:
            i = q.popleft()
            for j, t in enumerate(mv[i]):
                if t not in seen:
                    seen.add(t)
                    edges[i][j] = 0
                    q.append(t)
        c = 0
        for row in edges:
            for j, v in enumerate(row):
                if v is None:
                    row[j] = 1 << c
                    c += 1
        self.n = c
        assert c == 12289

    def null_word(self, g, j):
        last = self.mul(g, self.gens[j])
        return (
            self.words[g]
            + str(j)
            + "".join("abc"[int(s)] for s in self.words[last][::-1])
        )

    def walk(self, i, w):
        start = i
        a = b = 0
        for s in w:
            if s in "abc":
                j = "abc".index(s)
                i = self.back[i][j]
                v = self.edges[i][j]
                b ^= v
            else:
                j = int(s)
                v = self.edges[i][j]
                i = self.moves[i][j]
            b ^= a & v
            a ^= v
        assert i == start
        return a, b


def add(v, w):
    return v[0] ^ w[0], v[1] ^ w[1] ^ (v[0] & w[0])


def negative(v):
    return v[0], v[1] ^ v[0]


def bits(v):
    while v:
        b = v & -v
        yield b.bit_length() - 1
        v ^= b
