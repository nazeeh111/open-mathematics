#!/usr/bin/env python3
"""Standalone, scalar zero-one checker. One layer per line, wires numbered 1..n."""
import sys


def read_network(path, n, depth):
    with open(path, encoding="ascii") as stream:
        return parse_rows(stream.read().splitlines(), n, depth)


def parse_rows(rows, n, depth):
    if len(rows) != depth:
        raise ValueError(f"expected {depth} layers, found {len(rows)}")
    layers = []
    for t, line in enumerate(rows, 1):
        row = []
        seen = set()
        for token in line.split():
            a, b = map(int, token.split(","))
            if not 1 <= a < b <= n or a in seen or b in seen:
                raise ValueError(f"layer {t}: illegal or overlapping pair {token}")
            seen.update((a, b))
            row.append((a-1, b-1))
        layers.append(row)
    return layers


def check(n, layers):
    comparisons = [pair for layer in layers for pair in layer]
    for word in range(1 << n):
        bits = [(word >> i) & 1 for i in range(n)]
        target = sorted(bits)
        for i, j in comparisons:
            if bits[i] > bits[j]:
                bits[i], bits[j] = bits[j], bits[i]
        if bits != target:
            raise ValueError(f"input {word:0{n}b} (wire 1 at right) gives {bits}")
    print(f"{n} wires, {len(layers)} layers, {len(comparisons)} comparisons: "
          f"all {1 << n} inputs sorted")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: python3 check.py WIRES DEPTH FILE")
    wires, depth = map(int, sys.argv[1:3])
    check(wires, read_network(sys.argv[3], wires, depth))
