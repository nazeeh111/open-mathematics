"""Independent verification of a square certificate or a sorting completion.

For a negative certificate the checker never constructs the full image.
It uses scalar simulation of the listed inputs and Boolean implications.
A positive certificate is checked on the entire cube in parallel.
"""
import argparse
import json
from pathlib import Path


def need(ok, text):
    if not ok:
        raise ValueError(text)


def validate(n, rows):
    need(type(rows) is list, "expected a list of layers")
    for row in rows:
        need(type(row) is list, "expected a list of comparisons")
        seen = set()
        for pair in row:
            need(type(pair) is list and len(pair) == 2, "expected a pair")
            a, b = pair
            need(type(a) is int and type(b) is int and 1 <= a < b <= n, "invalid wires")
            need(a not in seen and b not in seen, "wire used twice")
            seen.update(pair)


def parse(text):
    return [[[int(v) for v in gate.split(",")] for gate in line.split()]
            for line in text.splitlines()]


def simulate(n, rows, x):
    wire = [(x >> i) & 1 for i in range(n)]
    for row in rows:
        for a, b in row:
            if wire[a-1] > wire[b-1]:
                wire[a-1], wire[b-1] = wire[b-1], wire[a-1]
    return sum(v << i for i, v in enumerate(wire))


def sort_check(n, rows):
    size = 1 << n
    ones = (1 << size) - 1
    wire = []
    for i in range(n):
        step = 1 << i
        wire.append((ones // ((1 << (2*step))-1)) * (((1 << step)-1) << step))
    for row in rows:
        for a, b in row:
            x, y = wire[a-1], wire[b-1]
            wire[a-1], wire[b-1] = x & y, x | y
    need(all(not (x & ~y) for x, y in zip(wire, wire[1:])), "unsorted output")


def impossible(n, data):
    # Positive k means a final comparison on (k,k+1).
    arcs = {i: set() for k in range(1, n) for i in (k, -k)}
    for k in range(1, n-1):
        arcs[k].add(-k-1)
        arcs[k+1].add(-k)
    for k, a in data:
        for l, b in data:
            if a != b and a & b:
                arcs[-k].add(l)

    def reaches(start, goal):
        done, queue = set(), [start]
        while queue:
            u = queue.pop()
            if u == goal:
                return True
            if u not in done:
                done.add(u)
                queue.extend(arcs[u] - done)
        return False

    return any(reaches(i, -i) and reaches(-i, i) for i in range(1, n))


def verify(n, prefix, claim):
    need(type(n) is int and n >= 2, "invalid width")
    need(type(claim) is dict and type(claim.get("n")) is int and claim["n"] == n,
         "inconsistent certificate width")
    validate(n, prefix)
    if set(claim) == {"n", "rows"}:
        rows = claim["rows"]
        validate(n, rows)
        need(len(rows) == 2, "expected two additional layers")
        sort_check(n, prefix + rows)
        return "sorting completion"

    need(set(claim) == {"n", "squares"}, "unexpected certificate fields")
    squares = claim["squares"]
    need(type(squares) is list and 1 <= len(squares) <= n+5, "square count")
    data = []
    for test in squares:
        need(type(test) is list and len(test) == 4, "expected four inputs")
        need(all(type(x) is int and 0 <= x < 1 << n for x in test), "invalid input")
        low, a, b, high = [simulate(n, prefix, x) for x in test]
        need(low == (a & b) and high == (a | b) and (a ^ b).bit_count() == 2
             and a.bit_count() == b.bit_count(), "invalid cut square")
        data.append((n-a.bit_count(), a ^ b))
    need(impossible(n, data), "certificate does not force a contradiction")
    return "no two-layer completion"


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("width", type=int)
    cli.add_argument("prefix", type=Path)
    cli.add_argument("certificate", type=Path)
    args = cli.parse_args()
    print(verify(args.width, parse(args.prefix.read_text()),
                 json.loads(args.certificate.read_text())))
