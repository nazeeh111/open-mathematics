#!/usr/bin/env python3
"""Generate the ten-wire case trees. No external SAT solver is used.

Usage: python3 -B generate.py output.xz
The output file must be new. Verification does not import this file.
"""
from itertools import product
from pathlib import Path
import lzma
import struct
import sys

N = 10
FULL = (1 << N) - 1


def representatives():
    covered = set()
    for v in range(1 << N):
        if v in covered:
            continue
        yield v
        for a, sign in product(range(5), (1, -1)):
            perm = [(a + sign*i) % 5 for i in range(5)]
            perm += [5 + (a + sign*i + (sign < 0)) % 5 for i in range(5)]
            u = sum(((v >> i) & 1) << perm[i] for i in range(N))
            covered.update((u, FULL ^ u))


def image(code):
    # Every possible state just after the five initial comparisons.
    inputs = {sum(x << (2*i) for i, x in enumerate(t))
              for t in product((0, 2, 3), repeat=5)}
    wire = list(range(N))
    for offset, step in [(0, 1), (5, 2)]:
        def stay(i):
            return 2*i + (code >> (offset + i) & 1)

        ports = []
        for gate in range(5):
            a = wire[stay(gate)]
            b = wire[stay((gate-step) % 5) ^ 1]
            i, j = sorted((a, b))
            ports += [i, j]
            change = (1 << i) | (1 << j)
            inputs = {x ^ change if x & change == 1 << i else x for x in inputs}
        wire = ports
    return sorted(inputs)


def prove(words):
    proof = bytearray()
    rows = [[] for _ in range(4)]
    forbidden = [0] * 40
    busy = [0] * 4
    # A set bit j>=i+1 in higher[i] indicates a possible partner.
    higher = [FULL ^ ((2 << i) - 1) for i in range(N)]
    goals = [1024 - (1 << (N-x.bit_count())) for x in range(1024)]
    tests = [(k, x) for k, x in enumerate(words) if x != goals[x]]
    # Examine nearly sorted tests early. This only affects tree size.
    tests.sort(key=lambda p: ((p[1] ^ goals[p[1]]).bit_length(),
                              (p[1] ^ goals[p[1]]).bit_count(), p[1]))

    def visit():
        winner = None
        size = 1000
        for index, x in tests:
            y = x
            choices = []
            for t in range(4):
                ones = y & ~busy[t]
                zeros = (FULL ^ y) & ~busy[t]
                while ones:
                    u = ones & -ones
                    ones -= u
                    i = u.bit_length() - 1
                    z = zeros & higher[i] & ~forbidden[10*t+i]
                    while z:
                        v = z & -z
                        choices.append((t, i, u, v))
                        z -= v
                for a, b in rows[t]:
                    if y & a and not y & b:
                        y ^= a | b
            if y != goals[x] and len(choices) < size:
                size = len(choices)
                winner = index, choices
                if size <= 1:
                    break
        if winner is None:
            raise RuntimeError("a four-layer completion exists")
        index, choices = winner
        proof.append(index)
        for t, i, a, b in choices:
            rows[t].append((a, b))
            busy[t] |= a | b
            visit()
            busy[t] ^= a | b
            rows[t].pop()
            forbidden[10*t+i] |= b
        for t, i, _, b in choices:
            forbidden[10*t+i] ^= b

    visit()
    return proof


def main(name):
    data = bytearray()
    count = nodes = 0
    for code in representatives():
        proof = prove(image(code))
        data += struct.pack("<HI", code, len(proof))
        data += proof
        count += 1
        nodes += len(proof)
        if count % 8 == 0:
            print("Completed", count, "trees", nodes, "nodes", flush=True)
    with Path(name).open("xb") as stream:
        stream.write(lzma.compress(data, preset=4))
    print(count, "trees", nodes, "nodes")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    main(sys.argv[1])
