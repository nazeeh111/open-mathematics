"""Exact projected power-law test on the prime-subfield affine subgroup."""
from random import Random
from oracle import Block
from high import High
from linear_rows import F, LinearRows, focused


class PackedBasis:
    """Two binary integers hold the coefficient planes of a GF(4) row."""
    def __init__(self):
        self.columns = {}
        self.pivots = {}

    def pack(self, row):
        x = y = 0
        for col, a in row.items():
            j = self.columns.setdefault(col, len(self.columns))
            x |= (a & 1) << j
            y |= (a >> 1) << j
        return x, y

    def reduce(self, row, store, residual=False):
        x, y = self.pack(row)
        while x or y:
            j = (x | y).bit_length() - 1
            a = ((x >> j) & 1) + 2 * ((y >> j) & 1)
            if j not in self.pivots:
                if store:
                    if a == 2:
                        x, y = x ^ y, x
                    elif a == 3:
                        x, y = y, x ^ y
                    self.pivots[j] = x, y
                return (x, y) if residual else False
            u, v = self.pivots[j]
            if a == 2:
                u, v = v, u ^ v
            elif a == 3:
                u, v = u ^ v, u
            x ^= u
            y ^= v
        return (0, 0) if residual else True

    def separator(self, target):
        # Set one free variable on the residual, then satisfy each pivot.
        x, y = self.reduce(target, False, residual=True)
        j = (x | y).bit_length() - 1
        a = ((x >> j) & 1) + 2 * ((y >> j) & 1)
        u = (F[a][a] & 1) << j
        v = (F[a][a] >> 1) << j
        for i, (x, y) in sorted(self.pivots.items()):
            lo = ((u & x) ^ (v & y)).bit_count() % 2
            hi = ((u & y) ^ (v & x) ^ (v & y)).bit_count() % 2
            u |= lo << i
            v |= hi << i
        return {k: a for k, i in self.columns.items()
                if (a := ((u >> i) & 1) + 2 * ((v >> i) & 1))}


def main():
    B = Block()
    L = LinearRows(B, High(B))
    basis = PackedBasis()
    target = L.encode(B.target())
    basis.pack(target)
    S = [i for i, (a, h) in enumerate(B.group) if (a | h) & 170 == 0]
    assert len(S) == 96
    laws = [q for q in S if q in B.badset]
    count = 0
    for q in laws:
        for i in S:
            basis.reduce(L.encode(B.norm(q, [(i, 1)])), True)
            count += 1
            for j in S:
                basis.reduce(L.encode(B.norm(q, [(i, 1), (j, 1)])), True)
                basis.reduce(L.encode(B.shear(q, i, j)), True)
                count += 2
    print("subgroup", len(S), "bad elements", len(laws), "rows", count,
          "used columns", len(basis.columns), "rank", len(basis.pivots),
          "target in span", basis.reduce(target, False))


    if not basis.reduce(target, False):
        functional = basis.separator(target)

        def evaluate(row):
            value = 0
            for k, a in row.items():
                value ^= F[a][functional.get(k, 0)]
            return value

        assert evaluate(target) == 1
        for k, (x, y) in basis.pivots.items():
            assert evaluate({col: a for col, i in basis.columns.items()
                             if (a := ((x >> i) & 1) + 2 * ((y >> i) & 1))}) == 0
        print("separator support", len(functional), "target value", evaluate(target))
        order_four = [q for q in B.bad if B.mul(B.group[q], B.group[q]) != B.group[0]]
        rng = Random(2049011)
        for i in range(1, 10001):
            row = L.encode(focused(B, rng, i, order_four))
            if evaluate(row):
                print("first focused row violating zero extension", i, "value", evaluate(row))
                break

        # Every low coordinate obtainable from a subgroup pair and every high slot.
        support = set(L.slots)
        for i in S:
            for j in S:
                address = B.address(i, j)
                if address is not None:
                    support.add(address[0])
        assert set(basis.columns) <= support
        rng = Random(2049011)
        for i in range(1, 50001):
            row = L.encode(focused(B, rng, i, order_four))
            basis.reduce({k: a for k, a in row.items() if k in support}, True)
            if basis.reduce(target, False):
                break
        print("allowed detector columns", len(support), "external stream prefix", i,
              "restricted rank", len(basis.pivots),
              "target in restricted image", basis.reduce(target, False))


if __name__ == "__main__":
    main()
