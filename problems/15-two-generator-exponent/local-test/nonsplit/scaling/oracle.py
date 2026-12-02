"""Sparse rows for the free-product nonsplit class-two power test."""

from collections import deque
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from sylow import I, setup, table, mul, rank_two

LETTERS = "xadXAD"


def inverse(w):
    return w.swapcase()[::-1]


def accumulate(entries, key, delta):
    v = entries.get(key, 0) + delta
    if v:
        entries[key] = v
    else:
        entries.pop(key, None)


class Basis:
    def __init__(self):
        hs, _ = setup(15360)
        self.gens = ((I, I), (0, hs[1]), (0, table[hs[0]][hs[1]]))
        self.group = G = [(0, I)]
        self.ids = ids = {G[0]: 0}
        self.next = steps = []
        for g in G:
            to = []
            for s in self.gens:
                h = mul(g, s)
                if h not in ids:
                    ids[h] = len(G)
                    G.append(h)
                to.append(ids[h])
            steps.append(to)
        n = len(G)
        assert n == 15360
        self.prev = prev = [[None] * 3 for _ in G]
        for i, to in enumerate(steps):
            for j, t in enumerate(to):
                prev[t][j] = i
        # Each cyclic relation bounds a polygon. Keep all but the final edge
        # of its positive cycle starting at the least numbered vertex.
        self.omit = omit = {}
        for j, order in ((1, 3), (2, 5)):
            seen = set()
            for i in range(n):
                if i in seen:
                    continue
                cycle = [i]
                for _ in range(order - 1):
                    cycle.append(steps[cycle[-1]][j])
                assert steps[cycle[-1]][j] == i and len(set(cycle)) == order
                seen.update(cycle)
                omit[3 * cycle[-1] + j] = tuple(3 * k + j for k in reversed(cycle[:-1]))
        self.tree = tree = set()
        self.parent = parent = {0: (0, "")}
        queue = deque([0])
        while queue:
            i = queue.popleft()
            for k, letter in enumerate(LETTERS):
                j = k % 3
                t = steps[i][j] if k < 3 else prev[i][j]
                edge = 3 * (i if k < 3 else t) + j
                if edge not in omit and t not in parent:
                    queue.append(t)
                    tree.add(edge)
                    parent[t] = i, letter
        assert len(parent) == n
        self.chords = chords = [
            i for i in range(3 * n) if i not in tree and i not in omit
        ]
        self.index = {edge: k + 1 for k, edge in enumerate(chords)}
        assert len(chords) == 22529

    def word_at(self, i):
        letters = []
        while i:
            i, w = self.parent[i]
            letters.append(w)
        return "".join(reversed(letters))

    def chord_loop(self, k):
        if not 1 <= abs(k) <= len(self.chords):
            raise ValueError("invalid signed chord index")
        i, j = divmod(self.chords[abs(k) - 1], 3)
        w = self.word_at(i) + LETTERS[j] + inverse(self.word_at(self.next[i][j]))
        return w if k > 0 else inverse(w)

    def traverse(self, i, w):
        out = []
        for s in w:
            if s not in LETTERS:
                raise ValueError("letters must be x,a,d or uppercase inverses")
            k = LETTERS.index(s)
            j = k % 3
            sgn = 1 if k < 3 else -1
            t = self.next[i][j] if sgn == 1 else self.prev[i][j]
            edge = 3 * (i if sgn == 1 else t) + j
            if edge in self.omit:
                sub = self.omit[edge]
                for e in sub if sgn == 1 else reversed(sub):
                    if e in self.index:
                        out.append(-sgn * self.index[e])
            elif edge in self.index:
                out.append(sgn * self.index[edge])
            i = t
        return i, out

    def row(self, w):
        i, _ = self.traverse(0, w)
        g = self.group[i]
        q2 = mul(g, g)
        if mul(q2, q2) != self.group[0]:
            raise ValueError("image has order not dividing four")
        end, letters = self.traverse(0, w * 4)
        assert end == 0
        a, c = collect(letters)
        good = g[1] == I and rank_two(g[0])
        return {
            "image": g,
            "kind": "good" if good else "bad",
            "signed_chords": letters,
            "integral": serialize(a, c),
            "scaled_mod4": serialize(*scaled(a, c, 3)),
        }


def collect(letters):
    a = {}
    c = {}
    for k in letters:
        i = abs(k)
        sign = 1 if k > 0 else -1
        for j, t in a.items():
            if j > i:
                accumulate(c, (i, j), sign * t)
        accumulate(a, i, sign)
    return a, c


def scaled(a, c, b):
    if b < 3:
        raise ValueError("exponent parameter b must be at least three")
    v = {i: x % 4 for i, x in a.items() if x % 4}
    t = {k: (2 * x) % 4 for k, x in c.items() if (2 * x) % 4}
    factor = 1 if b == 3 else -1
    for i, j in combinations(sorted(v), 2):
        k = i, j
        val = (t.get(k, 0) + factor * v[i] * v[j]) % 4
        if val:
            t[k] = val
        else:
            t.pop(k, None)
    return v, t


def serialize(a, c):
    return {
        "A": [[i, v] for i, v in sorted(a.items())],
        "C": [[i, j, v] for (i, j), v in sorted(c.items())],
    }


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    B = Basis()
    for line in sys.stdin:
        req = json.loads(line)
        if "chord" in req:
            ans = {"word": B.chord_loop(req["chord"])}
        else:
            ans = B.row(req["word"])
        print(json.dumps(ans, separators=(",", ":")))


if __name__ == "__main__":
    main()
