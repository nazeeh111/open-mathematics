"""Combine local families after honest embedding in the common global Z/4 row module."""

from collections import Counter
from functools import lru_cache
import json
import sys
from search import (
    Full,
    Local,
    total,
    bits,
    add,
    collect,
    scaled,
    square_tensor,
    here,
)


class Global:
    def __init__(self, F):
        self.F = F
        self.rawbasis = {}
        self.odd = {}
        self.sources = []
        self.gram = [[0] * 113 for _ in range(113)]
        self.diag = []
        for j in range(113):
            self.diag.append(F.gamma[j * (j + 1) // 2 + j])
            for i in range(j):
                self.gram[j][i] = self.gram[i][j] = F.gamma[j * (j + 1) // 2 + i]

    def coordinates(self, x):
        v = x
        c = 0
        while v and v.bit_length() in self.rawbasis:
            a, t = self.rawbasis[v.bit_length()]
            v ^= a
            c ^= t
        if v:
            t = 1 << len(self.rawbasis)
            self.rawbasis[v.bit_length()] = (v, c ^ t)
            return t
        return c

    @lru_cache(None)
    def linear(self, i):
        pos = list(bits(self.F.p[i - 1]))
        return [total(self.gram[a][j] for a in pos) for j in range(113)]

    @lru_cache(None)
    def phi(self, i, j):
        if i == j:
            pos = list(bits(self.F.p[i - 1]))
            return total(self.diag[a] for a in pos) ^ total(
                self.gram[a][b] for a in pos for b in pos if a < b
            )
        return total(self.linear(i)[a] for a in bits(self.F.p[j - 1]))

    def weight(self, pairs):
        result = (0, 0)
        for i, j, c in pairs:
            v = self.phi(min(i, j), max(i, j))
            result = add(result, (v if c & 1 else 0, v if c & 2 else 0))
        return result

    def run(self, L, check=False):
        n = L.n
        raw = []
        base = []
        col = []
        for w in L.loops:
            i, edges = self.F.B.traverse(0, L.global_word(w))
            assert i == 0
            a, c = collect(edges)
            raw.append(a)
            base.append(
                self.coordinates(total(1 << (j - 1) for j, v in a.items() if v & 1))
            )
            a, c = scaled(a, c, 3)
            col.append(
                self.weight(
                    [(i, i, v) for i, v in a.items()]
                    + [(i, j, v) for (i, j), v in c.items()]
                )
            )
        for j in range(n):
            for i in range(j):
                # [k_j,k_i] has signed wedge coordinates A_i,u A_j,v-A_i,v A_j,u.
                col.append(
                    self.weight(
                        (u, v, x * y * (1 if u < v else -1))
                        for u, x in raw[i].items()
                        for v, y in raw[j].items()
                        if u != v
                    )
                )
        checked = 0
        for index, ((low, high), desc) in enumerate(L.seeds()):
            y0 = y1 = 0
            for i in bits(low):
                a, b = col[i]
                y1 ^= b ^ (y0 & a)
                y0 ^= a
            for i in bits(high):
                y1 ^= col[i][0]
            assert not y0
            vec = square_tensor(total(base[i] for i in bits(low & ((1 << n) - 1))))
            if check and index % 23 == 5:
                w = L.global_word(L.word(desc))
                end, rawletters = self.F.B.traverse(0, w * 4)
                assert end == 0
                A, C = scaled(*collect(rawletters), 3)
                computed = self.weight(
                    [(i, i, v) for i, v in A.items()]
                    + [(i, j, v) for (i, j), v in C.items()]
                )
                assert computed == (y0, y1)
                coord = self.coordinates(
                    total(1 << (i - 1) for i, v in A.items() if v & 1)
                )
                assert vec == square_tensor(coord)
                checked += 1
            trace = 1 << len(self.sources)
            while vec and vec.bit_length() in self.odd:
                w, h, t = self.odd[vec.bit_length()]
                vec ^= w
                y1 ^= h
                trace ^= t
            if vec:
                self.sources.append((L, desc))
                self.odd[vec.bit_length()] = (vec, y1, trace)
            elif y1:
                sources = self.sources + [(L, desc)]
                terms = Counter(
                    src.global_word(src.word(term))
                    for i in bits(trace)
                    for src, term in (sources[i],)
                )
                data = {
                    "image": hex(y1),
                    "terms": sorted([v % 4, w] for w, v in terms.items() if v % 4),
                }
                (here / "witness.json").write_text(
                    json.dumps(data, separators=(",", ":")) + "\n"
                )
                return True
        if check:
            assert checked > 10
        return False


def main():
    F = Full()
    engine = Global(F)
    if sys.argv[1:] == ["--check"]:
        assert not engine.run(Local(F, ("xaad", F.B.word_at(1500))), check=True)
        print("32 direct global-word checks passed for the order-eight commuting pair.")
        return
    cases = [
        ("xaad", F.B.word_at(1500)),
        ("xaad", "daxdaddxdaxa"),
        ("xaad", "xdadxaddxdad"),
        ("xaad", "daxadxaadxda"),
        ("xaad", "aaddaxadaa"),
        ("xaad", "addxaxdxdaax"),
        ("xaad", "dxaxdxdxdad"),
    ]
    cases.extend(
        (u + F.B.chord_loop(7 + 11 * i), F.B.chord_loop(5 + 37 * i) + v)
        for i, (u, v) in enumerate(cases[:5])
    )
    for i, pair in enumerate(cases):
        if not F.horder(tuple(map(F.quotient, pair)), 32):
            continue
        L = Local(F, pair)
        found = engine.run(L)
        print(
            i,
            pair,
            len(L.group),
            "global raw linear dimension",
            len(engine.rawbasis),
            "joint low rank",
            len(engine.odd),
            "nonzero",
            found,
            flush=True,
        )
        if found:
            return


if __name__ == "__main__":
    main()
