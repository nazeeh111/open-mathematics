#!/usr/bin/env python3
"""Act on a single point of the explicit permutation counterexample.

Run 'python3 example.py --self-test' or 'python3 example.py x --repeat 8'.
Words use x,a,d and their inverses X,A,D; u,v and U,V alias a,d and A,D.
A point is (BFS vertex ID, parity mask, scalar mod 8). Bit 3*i+k labels
edge type k at vertex i. The output is JSON; no full permutations are stored.
"""

import argparse
import json
from functools import lru_cache
from pathlib import Path

IDENTITY = 65
LETTERS = "xad"
FIELD = tuple(tuple(((a if b & 1 else 0) ^
                     (((a << 1) ^ (7 if a & 2 else 0)) if b & 2 else 0))
                    for b in range(4)) for a in range(4))


def entries(m):
    return tuple((m >> shift) & 3 for shift in (0, 2, 4, 6))


def determinant(m):
    a, b, c, d = entries(m)
    return FIELD[a][d] ^ FIELD[b][c]


@lru_cache(maxsize=65536)
def multiply(m, n):
    a, b, c, d = entries(m)
    e, f, g, h = entries(n)
    product = (FIELD[a][e] ^ FIELD[b][g], FIELD[a][f] ^ FIELD[b][h],
               FIELD[c][e] ^ FIELD[d][g], FIELD[c][f] ^ FIELD[d][h])
    return sum(t << (2 * i) for i, t in enumerate(product))


def matrix_planes():
    planes = set()
    for z in range(4):
        add_planes(planes, 1, z)
    add_planes(planes, 0, 1)
    return sorted(planes)


def add_planes(planes, u, v):
    col = u | (v << 4)
    planes.add(tuple(m for m in range(256) if multiply(m, col) == 0))
    planes.add(tuple(sorted({multiply(col, m) for m in range(256)})))


class Example:
    def __init__(self):
        self.vertices = [(0, IDENTITY)]
        self.index = {self.vertices[0]: 0}
        self.steps = []
        for t, h in self.vertices:
            row = []
            for element in ((t ^ h, h), (t, multiply(h, 45)), (t, multiply(h, 47))):
                if element not in self.index:
                    self.index[element] = len(self.vertices)
                    self.vertices.append(element)
                row.append(self.index[element])
            self.steps.append(row)
        self.back = [[0, 0, 0] for _ in self.vertices]
        for i, row in enumerate(self.steps):
            for k, j in enumerate(row):
                self.back[j][k] = i
        self.planes = matrix_planes()
        self.linear, self.beta = Path(__file__).with_name('labels.txt').read_text().split()
        self.matrices = {h: i for i, h in enumerate(h for h in range(256)
                                                     if determinant(h) == 1)}
        if (len(self.vertices), len(self.planes), len(self.linear), len(self.beta)) != (
                15360, 10, 46080, 1800):
            raise ValueError("unexpected group or certificate dimensions")
        if set(self.linear) - set("0123") or set(self.beta) - set("01"):
            raise ValueError("invalid certificate coefficients")

    @lru_cache(maxsize=1024)
    def preceding_mask(self, edge):
        i, k = divmod(edge, 3)
        t, h = self.vertices[i]
        mask = 0
        for p, plane in enumerate(self.planes):
            if self.beta[180 * p + 3 * self.matrices[h] + k] == "1":
                for s in plane:
                    j = self.index[t ^ s, h]
                    if j < i:
                        mask ^= 1 << (3 * j + k)
        return mask

    def traverse(self, point, edge, sign):
        mask, scalar = point
        cross = (mask & self.preceding_mask(edge)).bit_count() & 1
        return mask ^ (1 << edge), (scalar + sign * int(self.linear[edge]) + 4 * cross) % 8

    def act(self, word, point=(0, 0, 0)):
        vertex, mask, scalar = point
        for letter in word.translate(str.maketrans("uvUV", "adAD")):
            k = LETTERS.index(letter.lower())
            forwards = letter.islower()
            nxt = (self.steps if forwards else self.back)[vertex][k]
            if k:
                mask, scalar = self.traverse((mask, scalar), 3 * vertex + k, 1)
                mask, scalar = self.traverse((mask, scalar), 3 * nxt + k, -1)
            else:
                start = vertex if forwards else nxt
                mask, scalar = self.traverse((mask, scalar), 3 * start, 1 if forwards else -1)
            vertex = nxt
        return vertex, mask, scalar


def check(condition, message):
    if not condition:
        raise ValueError(message)


def self_test(group):
    origin = (0, 0, 0)
    check(group.act("x" * 8) == (0, 0, 4), "distinguished eighth power")
    starts = [origin, (1, 5, 7), (571, (1 << 2908) | (1 << 112), 3),
              (15359, (1 << 46080) - 1, 1)]
    bad_examples = {}
    # Enumerate shortest positive words once, then add inverse letters to
    # each witness without changing its image (x² is trivial downstairs).
    words = [""]
    seen = {0}
    for i, word in enumerate(words):
        t, h = group.vertices[i]
        square = (t ^ multiply(h, t), multiply(h, h))
        if square[1] == IDENTITY and (h != IDENTITY or not determinant(t)):
            category = ("order 4" if square[0] else "rank-one" if h == IDENTITY and t
                        else "outside involution" if h != IDENTITY else "identity")
            bad_examples.setdefault(category, "Axxa" + word)
        if len(bad_examples) == 4:
            break
        for k, j in enumerate(group.steps[i]):
            if j not in seen:
                seen.add(j)
                words.append(word + LETTERS[k])
    check(len(bad_examples) == 4, "missing bad image type")
    for point in starts:
        for word in ("aaa", "ddddd", "xX", "Xx", "aA", "Aa", "dD", "Dd", "x" * 16):
            check(group.act(word, point) == point, word)
        for word in bad_examples.values():
            check(group.act(word * 8, point) == point, word)
    print("x^8 sends (0,0,0) to (0,0,4).")
    print("Odd relators, inverses, x^16, and four bad eighth powers pass at four starts.")
    print(json.dumps(bad_examples, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="")
    parser.add_argument("--repeat", type=int, default=1)
    parser.add_argument("--vertex", type=int, default=0)
    parser.add_argument("--mask", type=lambda s: int(s, 0), default=0)
    parser.add_argument("--scalar", type=int, default=0)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if (args.repeat < 0 or not 0 <= args.vertex < 15360 or args.mask < 0 or
            args.mask.bit_length() > 46080 or not 0 <= args.scalar < 8 or
            set(args.word.lower()) - set("xaduv")):
        parser.error("invalid power, input point, or generator")
    group = Example()
    if args.self_test:
        self_test(group)
    else:
        point = args.vertex, args.mask, args.scalar
        for _ in range(args.repeat):
            point = group.act(args.word, point)
        i, mask, scalar = point
        print(json.dumps(dict(vertex=i, translation=group.vertices[i][0],
                              matrix=group.vertices[i][1], mask=hex(mask), scalar=scalar)))


if __name__ == "__main__":
    main()
