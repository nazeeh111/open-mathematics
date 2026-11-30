"""Sparse F4 rows of the honest (0,0,1) membership problem after known even laws."""

import argparse
import struct
import hashlib
import json
from random import Random
import sys
from time import monotonic
from oracle import Block, PLUS
from sample import MUL, family, axpy
from high import High
from compressed_sample import F, TEICH, DIGITS, Compressed


class LinearRows:
    def __init__(self, B, H):
        self.B, self.H = B, H
        piv = {}
        self.slots = []
        for k, col in enumerate(H.cols):
            v = col
            while v:
                i = (v.bit_length() - 1) // 2
                a = (v >> (2 * i)) & 3
                if i in piv:
                    v ^= H.times(a, piv[i])
                else:
                    piv[i] = H.times(F[a][a], v)
                    self.slots.append(k)
                    break
            if len(piv) == H.h:
                break
        assert len(piv) == H.h
        self.skip = set(self.slots)
        self.map = [
            [[MUL[x][TEICH[(v >> (2 * j)) & 3]] for j in range(H.h)] for x in range(16)]
            for v in range(1 << (2 * H.h))
        ]

    def encode(self, raw):
        lo = {}
        z = [0] * self.H.h
        for k, c in raw.items():
            v = DIGITS[c][0]
            if v and k not in self.skip:
                lo[k] = v
            t = self.map[self.H.cols[k]][c]
            for j in range(len(z)):
                z[j] = PLUS[z[j]][t[j]]
        for i, x in zip(self.slots, z):
            a, b = DIGITS[x]
            if a:
                raise ValueError("Row has order four after even compression")
            if b:
                lo[i] = b
        return lo


class FieldBasis:
    def __init__(self):
        self.piv = {}
        self.fill = 0
        self.width = 0

    def reduce(self, r, store=False):
        v = r.copy()
        while v:
            self.width = max(self.width, len(v))
            k = max(v)
            a = v[k]
            w = self.piv.get(k)
            if w is None:
                if store:
                    self.piv[k] = {j: F[F[a][a]][b] for j, b in v.items()}
                    self.fill += len(v)
                return False
            for j, b in w.items():
                c = v.get(j, 0) ^ F[a][b]
                if c:
                    v[j] = c
                else:
                    v.pop(j, None)
        return True


def request(B, r):
    if r["kind"] == "target":
        return B.target()
    if r["kind"] == "norm":
        return B.norm(r["q"], r["word"])
    if r["kind"] == "shear":
        return B.shear(r["q"], r["i"], r["j"])
    raise ValueError("expected target, norm or shear")


def sparse(row):
    return json.dumps(sorted(row.items()), separators=(",", ":"))


def focused(B, rng, i, order_four):
    q = rng.choice(order_four)
    a = rng.randrange(B.n)
    b = rng.randrange(B.n)
    if i % 9 == 0:
        a = (0, B.ids[65, 65])[(i // 9) % 2]
    if i % 23 == 0:
        b = (0, B.ids[65, 65])[(i // 23) % 2]
    if i % 3 == 0:
        return B.norm(q, [(a, 1)])
    v = B.norm(q, [(a, 1), (b, 1)])
    if i % 3 == 2:
        axpy(v, 3, B.norm(q, [(a, 1)]))
        axpy(v, 3, B.norm(q, [(b, 1)]))
    return v


def write_binary(row):
    vals = [(k << 2) | v for k, v in sorted(row.items(), reverse=True)]
    sys.stdout.buffer.write(struct.pack("<" + "I" * (len(vals) + 1), len(vals), *vals))


def main():
    parser = argparse.ArgumentParser()
    g = parser.add_mutually_exclusive_group()
    g.add_argument(
        "--jsonl",
        action="store_true",
        help="read norm, shear or target requests on stdin",
    )
    g.add_argument(
        "--sample",
        type=int,
        metavar="N",
        help="emit N sampled sparse GF(4) rows on stdout",
    )
    parser.add_argument("--seed", type=int, default=2049001)
    g.add_argument(
        "--focused",
        type=int,
        metavar="N",
        help="emit an order-four singleton, pair and polarization stream",
    )
    parser.add_argument(
        "--binary",
        action="store_true",
        help="emit compact little-endian coordinates for the native reducer",
    )
    args = parser.parse_args()
    B = Block()
    H = High(B)
    L = LinearRows(B, H)
    if args.binary and args.sample is None and args.focused is None:
        parser.error("--binary needs --sample or --focused")
    if args.binary:
        sys.stdout.buffer.write(b"F4ROWS01" + struct.pack("<I", len(B.columns)))
        write_binary(L.encode(B.target()))
    if args.focused is not None:
        if args.focused < 0:
            parser.error("negative row count")
        rng = Random(args.seed)
        order_four = [q for q in B.bad if B.mul(B.group[q], B.group[q]) != B.group[0]]
        for i in range(1, args.focused + 1):
            row = L.encode(focused(B, rng, i, order_four))
            if args.binary:
                write_binary(row)
            else:
                print(sparse(row))
        return
    if args.jsonl:
        for line in sys.stdin:
            print(sparse(L.encode(request(B, json.loads(line)))))
        return
    if args.sample is not None:
        if args.sample < 0:
            raise SystemExit("sample size must be nonnegative")
        rng = Random(args.seed)
        for i in range(1, args.sample + 1):
            row = L.encode(family(B, rng, i)[1])
            if args.binary:
                write_binary(row)
            else:
                print(sparse(row))
        return
    C = Compressed(H)
    basis = FieldBasis()
    rng = Random(args.seed)
    target = L.encode(B.target())
    digest = hashlib.sha256()
    print("Pivot slots", L.slots, "F4 sparse target", sparse(target), flush=True)
    for i in range(1, 1001):
        _, x = family(B, rng, i)
        _, y = family(B, rng, i + 1)
        a = 1 + i % 3
        z = x.copy()
        axpy(z, TEICH[a], y)
        field = L.encode(x)
        for k, v in L.encode(y).items():
            w = field.get(k, 0) ^ F[a][v]
            if w:
                field[k] = w
            else:
                field.pop(k, None)
        assert field == L.encode(z)
    rng = Random(args.seed)
    start = monotonic()
    for i in range(1, 40001):
        _, raw = family(B, rng, i)
        row = L.encode(raw)
        digest.update((sparse(row) + "\n").encode())
        basis.reduce(row, True)
        if i % 1000 == 0 and (
            basis.reduce(target)
            or basis.fill > 1_500_000
            or basis.width > 20_000
            or monotonic() - start > 90
        ):
            break
    # Independent Teichmueller carry-based state computation on precisely
    # the same stream. This need not share pivots with field elimination.
    rng = Random(args.seed)
    for n in range(1, i + 1):
        C.reduce(family(B, rng, n)[1], True)
    inside = basis.reduce(target)
    assert len(basis.piv) == len(C.units) + len(C.evens)
    assert inside == C.reduce(B.target(), False)
    print("1000 random linear combinations verified.")
    print(
        "Sample rows",
        i,
        "GF(4) rank",
        len(basis.piv),
        "target in span",
        inside,
        "stored coefficients",
        basis.fill,
        "max intermediate support",
        basis.width,
    )
    print("Teichmueller replay: low rank", len(C.units), "new high rank", len(C.evens))
    print("JSON-lines stream SHA-256", digest.hexdigest())


if __name__ == "__main__":
    main()
