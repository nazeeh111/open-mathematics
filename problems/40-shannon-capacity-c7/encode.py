#!/usr/bin/env python3
"""Map a zero-based message number to one of the certified C7 words."""
from bisect import bisect_right
from functools import cache
from itertools import accumulate
from math import prod
from verify import (DATA, Grammar, SEED, check, combine, convolution, digits,
                    factor, histogram, mask, read, ten_words, turn)


class Encoder:
    """The order below is for random access. The existence proof permits any order."""
    def __init__(self, path=DATA / "code.json.gz"):
        doc = read(path)
        self.factors = [factor(f) for f in doc["factors"]]
        self.books = doc["books"]
        self.ten = {"outside": [], "inside": []}
        for a, b in sorted(ten_words()):
            kind = "inside" if mask(a) & mask(b) else "outside"
            self.ten[kind].append((a, b))
        sides = {"2": (sum(map(len, self.ten.values())), len(self.ten["outside"]))}
        self.hs = list(map(histogram, self.factors))
        self.cuts = {}
        for key, rows in self.books.items():
            sizes, odds = [], []
            for row in rows:
                t = (0, 1, 0, 0)
                for a in row:
                    t = convolution(t, self.hs[a])
                sizes.append(sum(t))
                odds.append(t[0]+t[2])
            sides[key] = sum(sizes), sum(odds)
            self.cuts["outside", key] = list(accumulate(odds))
            self.cuts["inside", key] = list(accumulate(s-q for s, q in zip(sizes, odds)))
        self.g = Grammar(sides,doc.get("switches",[]),doc.get("variants"),doc.get("links",[]),doc.get("copies",[]))
        self.size = self.g.mass
        check(self.size == int(doc["M"]), "incorrect declared cardinality")
        self.ends = [None if rs is None else
                     list(accumulate(prod(self.g.weights[i] for i in row) for row in rs))
                     for rs in self.g.rows]

    @staticmethod
    def select(ends, rank):
        i = bisect_right(ends, rank)
        return i, rank - (ends[i-1] if i else 0)

    def flat(self, kind, key, rank):
        if key == "2":
            # Exchanged pairs are already in the emitted coordinates.
            return self.ten[kind][rank]
        i, rank = self.select(self.cuts[kind, key], rank)
        row = self.books[key][i]
        tails = [(0, 1, 0, 0)]
        for a in reversed(row):
            tails.append(convolution(self.hs[a], tails[-1]))
        word = []
        prefix = 1
        for j, a in enumerate(row):
            tail = tails[len(row)-j-1]
            for x in self.factors[a]:
                # The higher-width books store preimages, never raw emitted points.
                y = turn(x)
                state = combine(prefix, mask(y))
                n = sum(v for b, v in enumerate(tail)
                        if bool(combine(state, b) & 1) == (kind == "inside"))
                if rank < n:
                    word.append(y)
                    prefix = state
                    break
                rank -= n
            else:
                raise ValueError("parity unranking failed")
        check(rank == 0 and bool(prefix & 1) == (kind == "inside"), "leaf rank")
        return tuple(word)

    def blocks(self, i, rank):
        check(type(rank) is int and 0 <= rank < self.g.weights[i], "message outside range")
        if i in self.g.leaves:
            kind, key = self.g.leaves[i]
            if kind == "base":
                return (SEED[key][rank],)
            return self.flat(kind, key, rank)
        j, rank = self.select(self.ends[i], rank)
        parts = []
        for t in reversed(self.g.rows[i][j]):
            rank, r = divmod(rank, self.g.weights[t])
            parts.append(self.blocks(t, r))
        check(rank == 0, "product rank")
        return tuple(x for p in reversed(parts) for x in p)

    def word(self, rank):
        word = tuple(d for a in self.blocks(self.g.root, rank) for d in digits(a))
        check(len(word) == 700, "wrong word length")
        return word


if __name__ == "__main__":
    import sys
    code = Encoder()
    for arg in sys.argv[1:] or ["0", str(code.size-1)]:
        print("".join(map(str, code.word(int(arg)))))
