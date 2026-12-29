#!/usr/bin/env python3
"""Verify the 192 complementary words used in the four-colour argument."""
from collections import Counter
from itertools import product
from pathlib import Path
from re import search, findall
from ast import literal_eval


def require(statement, message):
    if not statement:
        raise ValueError(message)


def step(u, j):
    a, b, c, p, q, r, v, w = ((u >> i) & 1 for i in range(8))
    if j == 0:
        return u ^ 1 ^ (b << 3) ^ (c << 4) ^ ((b*c) << 6) ^ ((r ^ (b*c)) << 7)
    if j == 1:
        return u ^ 2 ^ (c << 5) ^ (q << 6)
    if j == 2:
        return u ^ 4 ^ ((3*p) << 6)
    raise ValueError("invalid mark")


def collect(word):
    u = 0
    for j in word:
        u = step(u, j)
    return u


def choices():
    out, seen = [], set()
    for length in range(5):
        for word in product(range(3), repeat=length):
            for i in range(3):
                conj = word[::-1] + (i,) + word
                code = collect(conj)
                if code not in seen:
                    out.append((i, word, conj))
                    seen.add(code)
    require(len(out) == 24, "conjugate enumeration")
    return out


def witnesses(options):
    best = {}

    def add(word, code):
        u = collect(word)
        if u not in best or len(word) < best[u][0]:
            best[u] = (len(word), code)

    for s, (i, _, x) in enumerate(options):
        for t, (j, _, y) in enumerate(options):
            if i == j:
                continue
            add(x+y, s+(t << 5))
            for r, (k, _, z) in enumerate(options):
                if i != k:
                    add((x+y)*2+z, s+(t << 5)+((r+1) << 10))

    require(set(best) == {x for x in range(256) if 1 <= x % 8 <= 6}, "coverage")
    classes = Counter((u & 7).bit_count() for u in best)
    require(classes == {1: 96, 2: 96}, "incorrect parity counts")
    return sum(code << (15*u) for u, (_, code) in best.items())


def main():
    source = Path(__file__).with_name("ComplementWitness.lean").read_text(encoding="utf-8")
    stored = int(search(r"def packed : Nat := (0x[0-9a-f]+)", source).group(1), 16)
    rows = findall(r"\| (\d+) => ⟨(\d+), (\[[^\]]*\])⟩", source)
    options = choices()
    require([(int(n), int(i), tuple(literal_eval(w))) for n, i, w in rows] ==
            [(n, i, w) for n, (i, w, _) in enumerate(options)], "choice table")
    require(witnesses(options) == stored, "witness table")
    print("24 conjugate codes and 192 matching witnesses, 96 in each weight")


if __name__ == "__main__":
    main()
