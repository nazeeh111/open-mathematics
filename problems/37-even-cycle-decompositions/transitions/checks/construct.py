#!/usr/bin/env python3
"""Build the central paths, then partition the unused edges piece by piece."""
from itertools import product
import json
from pathlib import Path


def edge(a, b):
    return tuple(sorted((a, b)))


def cycles(edges):
    # At a first repetition, delete the closed segment. Use the
    # least neighbour and never reverse a step.
    while edges:
        walk = [min(edges)[0]]
        while True:
            choices = [b if a == walk[-1] else a for a, b in edges if walk[-1] in (a, b)]
            if len(walk) > 1:
                choices.remove(walk[-2])
            u = min(choices)
            if u in walk:
                word = walk[walk.index(u):]
                for a, b in zip(word, word[1:]+word[:1]):
                    edges.remove(edge(a, b))
                yield word
                break
            walk.append(u)


def leaf():
    contacts = {edge(i, (i+d) % 6) for i, d in product(range(6), (1, 2))}
    contacts.remove((0, 1))
    ids = {t: 30+j for j, t in enumerate(sorted(contacts))}
    pieces = []
    for i in range(6):
        e = {edge(5*i+a, 5*i+b) for a, b in product(range(2), range(2, 5))}
        for d, pair in zip((-2, -1, 1, 2), ((0, 1), (2, 3), (2, 4), (3, 4))):
            key = edge(i, (i+d) % 6)
            if key != (0, 1):
                e.update(edge(5*i+v, ids[key]) for v in pair)
        pieces.append(e)
    row = [2, 0, 3, ids[0, 2], 10, 12, ids[1, 2], 7]
    column = [4, ids[0, 2], 11, 13, ids[1, 2], 9, 5, 8]
    for path in row, column:
        for u, v in zip(path, path[1:]):
            pair = edge(u, v)
            (part,) = (e for e in pieces if pair in e)
            part.remove(pair)
    return row, column, [c for e in pieces for c in cycles(e)]


def build():
    row, column, interior = leaf()
    words = []
    vertical = []
    for i in range(8):
        def lift(path):
            return [48+41*i+v for v in path]
        words.extend(lift(c) for c in interior)
        words.append(lift(row)+list(range(6*i, 6*i+6)))
        vertical.extend(lift(column))
    words.append(vertical)
    words.extend(list(range(j, 48, 6)) for j in range(6))
    return words


if __name__ == "__main__":
    result = build()
    target = Path(__file__).with_name("cycles.json")
    data = "[\n"+",\n".join(json.dumps(c, separators=(",", ":")) for c in result)+"\n]\n"
    if target.exists():
        if target.read_bytes() != data.encode():
            raise SystemExit("stored certificate differs")
        print("reproduced", len(result), "cycles")
    else:
        with target.open("xb") as f:
            f.write(data.encode())
        print("created", len(result), "cycles")
