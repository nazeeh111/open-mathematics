"""Search for an exact Z/4 certificate in the transitive affine point action."""

from collections import Counter
import argparse
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from sylow import I, MUL, rank_two, table

N = 256


def pair(i, j):
    return N + j * (j - 1) // 2 + i


def affine_elements():
    for h in range(N):
        if MUL[h & 3][h >> 6] ^ MUL[(h >> 2) & 3][(h >> 4) & 3] != 1:
            continue
        if table[h][h] != I:
            continue
        for a in range(N):
            if h != I or not rank_two(a):
                yield a, h


def add(u, v):
    a, b = u
    c, d = v
    return a ^ c, b ^ d ^ (a & c)


def orbit(a, h, i):
    for _ in range(4):
        yield i
        i = a ^ table[h][i]


def law(spec):
    tag, a, h, i, j = spec
    first = tuple(orbit(a, h, i))
    second = tuple(orbit(a, h, j)) if tag in ("pair", "comm") else ()
    return row_from_orbits(tag, first, second, j)


def row_from_orbits(tag, first, second, j):
    if tag == "shear":
        high = 0
        for k in first:
            if k != j:
                high ^= 1 << pair(min(k, j), max(k, j))
        return 0, high
    if tag == "one":
        word = first
    elif tag == "pair":
        word = tuple(x for t in zip(first, second) for x in t)
    elif tag == "two":
        word = tuple(x for a in first for x in (a, a))
    elif tag == "comm":
        hi = 0
        for i, k in zip(first, second):
            if i != k:
                hi ^= 1 << pair(min(i, k), max(i, k))
        return 0, hi
    else:
        raise ValueError(tag)
    counts = Counter(word)
    lo = hi = 0
    for i, ci in counts.items():
        lo |= (ci & 1) << i
        hi |= (ci >> 1 & 1) << i
    for t, j in enumerate(word):
        for i in word[:t]:
            if i == j:
                continue
            bit = 1 << pair(min(i, j), max(i, j))
            lo, hi = add((lo, hi), (bit, bit if i > j else 0))
    return lo, hi


class Basis:
    def __init__(self):
        self.units = {}
        self.evens = {}
        self.nodes = []

    def reduce(self, row):
        lo, hi = row
        operations = []
        while lo and (known := self.units.get(lo.bit_length())) is not None:
            other, ref = known
            lo, hi = add((lo, hi), other)
            operations.append(ref)
        if not lo:
            while hi and (known := self.evens.get(hi.bit_length())) is not None:
                other, ref = known
                hi ^= other
                operations.append(ref)
        return (lo, hi), operations

    def append_node(self, spec, operations):
        self.nodes.append((spec, operations))
        return len(self.nodes) - 1

    def insert(self, row, spec):
        (lo, hi), operations = self.reduce(row)
        if lo:
            ref = self.append_node(spec, operations)
            self.units[lo.bit_length()] = (lo, hi), ref
            self.insert((0, lo), ref)
        elif hi:
            ref = self.append_node(spec, operations)
            self.evens[hi.bit_length()] = hi, ref

    def certificate(self, target):
        assert not target[0]
        residual, operations = self.reduce(target)
        if any(residual):
            return None
        weights = [0] * len(self.nodes)
        for ref in operations:
            weights[ref] += 1
        result = Counter()
        for ref in reversed(range(len(self.nodes))):
            value = weights[ref] % 4
            if not value:
                continue
            spec, ops = self.nodes[ref]
            if isinstance(spec, int):
                weights[spec] += 2 * value
            else:
                result[spec] += value
            for dependency in ops:
                weights[dependency] += value
        return [[a % 4, *spec] for spec, a in result.items() if a % 4]

    def separator(self, target, point_count):
        (lo, hi), _ = self.reduce(target)
        assert not lo and hi
        odd = 1 << (hi.bit_length() - 1)
        for i, (row, _) in sorted(self.evens.items()):
            if (row & odd).bit_count() & 1:
                odd |= 1 << (i - 1)
        upper = 0
        for i, ((lo, hi), _) in sorted(self.units.items()):
            value = (lo & odd).bit_count() + 2 * (
                (hi & odd).bit_count() + (lo & upper).bit_count()
            )
            assert value % 2 == 0
            if value & 2:
                upper |= 1 << (i - 1)
        data = []
        for j in range(point_count):
            for i in range(j + 1):
                k = i if i == j else pair(i, j)
                value = (odd >> k & 1) + 2 * (upper >> k & 1)
                if value:
                    data.append([i, j, value])
        return data


TARGET = ("one", I, I, 0, 0)
PRIME = [x for x in range(N) if not x & 170]


def search(count, output):
    basis = Basis()
    bad = list(affine_elements())
    target = law(TARGET)

    def check():
        certificate = basis.certificate(target)
        if certificate is None:
            return False
        print("target eliminated with", len(certificate), "terms",
              "unit pivots", len(basis.units), "even pivots", len(basis.evens), flush=True)
        output.write_text(json.dumps(certificate, separators=(",", ":")) + "\n")
        return True

    for a, h in bad:
        if a not in PRIME or h not in PRIME:
            continue
        for i in PRIME:
            specs = [("one", a, h, i, 0)]
            specs += [(tag, a, h, i, j) for j in PRIME for tag in ("pair", "shear")]
            for spec in specs:
                basis.insert(law(spec), spec)
        if check():
            print("membership already follows on the prime-subfield points", flush=True)
            return
    print("prime subfield", len(basis.units), len(basis.evens), flush=True)
    rng = Random(2049256)
    for step in range(1, count + 1):
        a, h = rng.choice(bad)
        i = rng.randrange(N) if step % 7 else rng.choice((0, I))
        j = rng.randrange(N) if step % 11 else rng.choice((0, I))
        tag = rng.choice(("one", "one", "pair", "pair", "shear"))
        spec = (tag, a, h, i, j)
        basis.insert(law(spec), spec)
        if step % 500 == 0 and check():
            print("sample rows after prime-subfield rows", step, flush=True)
            return
        if step % 5000 == 0:
            print("sample", step, "ranks", len(basis.units), len(basis.evens), flush=True)
    if not check():
        print("sample exhausted without a membership certificate", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--count", type=int, default=30000)
    args = parser.parse_args()
    search(args.count, args.output)
