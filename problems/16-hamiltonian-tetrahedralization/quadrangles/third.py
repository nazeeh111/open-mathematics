#!/usr/bin/env python3
"""Extend unsolved lists by enumerating normalized colorings on the same rim."""
import sys
from repair import data, verify, witness


def normalized(instance, k):
    sites, _, _, rim, *_ = instance
    if len(rim) == 3:
        fixed = 1 << rim[k]
    else:
        code = 2 if k == 7 else k
        fixed = (1 << rim[0]) | sum(1 << v for i, v in enumerate(rim[1:]) if (code >> i) & 1)
    free = sum(1 << v for v in sites.difference(rim))
    part = free
    while True:
        yield part | fixed
        if not part:
            break
        part = (part - 1) & free


def find(instance, j, k, maximum):
    """Keep one mask per omission set, using no cycle-rank test."""
    faces = [sum(1 << x for x in f) for f in instance[1]]
    options = {}
    for mask in normalized(instance, k):
        count = 0
        for f in faces:
            if (f & mask) in (0, f):
                count += 1
                if count > maximum:
                    break
        if count > maximum:
            continue
        try:
            missed = witness(instance, j, mask)
        except ValueError:  # wrong mixed dual or touching omissions
            continue
        options.setdefault(missed, mask)
    return options


def extend(line):
    word, opening, code, *colors = line.split()
    j, k = int(opening), int(code)
    if verify(word, j, k, map(int, colors)) is not None:
        return line
    extra = find(data(word, j, k), j, k, 3)
    # Masks proposed here go through the same two subsequent checks.
    more = [str(v) for m, v in extra.items() if len(m) == 3]
    return " ".join([word, opening, code, *colors, *more]) + "\n"


if __name__ == "__main__":
    for line in sys.stdin:
        sys.stdout.write(extend(line))
