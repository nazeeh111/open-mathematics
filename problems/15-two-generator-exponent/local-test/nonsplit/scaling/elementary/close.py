"""Complete the sampled quotient by all necessary transfers and Q-translates."""

import argparse
from pathlib import Path
import struct
import zlib
from scan import Transfers, mul
from oracle import LETTERS


def bits(v):
    while v:
        b = v & -v
        yield b.bit_length() - 1
        v ^= b


def total(it):
    z = 0
    for v in it:
        z ^= v
    return z


def insert(piv, v):
    while v and v.bit_length() in piv:
        v ^= piv[v.bit_length()]
    if v:
        piv[v.bit_length()] = v


def substitution(columns):
    tables = []
    for i in range(0, len(columns), 8):
        tab = [0]
        for c in columns[i : i + 8]:
            tab.extend(v ^ c for v in tab[:])
        tables.append(tab)

    def apply(v):
        z = 0
        i = 0
        while v:
            z ^= tables[i][v & 255]
            v >>= 8
            i += 1
        return z

    return apply


class Projection:
    def __init__(self, T, d, p):
        self.T = T
        self.B = T.B
        self.d = d
        self.p = p
        assert len(p) == T.n and max(p).bit_length() <= d
        self.refresh()

    def refresh(self):
        d = self.d
        p = self.p
        units = {v: i for i, v in enumerate(p) if v.bit_count() == 1}
        self.section = [units[1 << j] for j in range(d)]
        self.edge = [[total(p[i] for i in bits(v)) for v in row] for row in self.T.edge]

    def impose(self, piv):
        old = self.d
        z = []
        d = 0
        for i in range(old):
            v = piv.get(i + 1)
            if v:
                z.append(total(z[j] for j in bits(v ^ (1 << i))))
            else:
                z.append(1 << d)
                d += 1
        apply = substitution(z)
        self.p = [apply(v) for v in self.p]
        self.d = d
        self.refresh()

    def conjugacy(self):
        B = self.B
        seen = set()
        representatives = []
        inv = []
        for s in B.gens:
            h = B.group[0]
            while mul(h, s) != B.group[0]:
                h = mul(h, s)
            inv.append(h)
        for qi in self.T.subgroups:
            g = B.group[qi]

            def key(g):
                return min(B.ids[g], B.ids[mul(mul(g, g), g)])

            first = key(g)
            if first in seen:
                continue
            orbit = [first]
            seen.add(first)
            for i in orbit:
                x = B.group[i]
                for s, t in zip(B.gens, inv):
                    y = key(mul(mul(s, x), t))
                    if y not in seen:
                        seen.add(y)
                        orbit.append(y)
            representatives.append((first, len(orbit)))
        assert len(seen) == len(self.T.subgroups)
        return representatives

    def translated_chords(self):
        B = self.B
        # The current section consists of actual original chord loops.
        for s in B.gens:
            left = [B.ids[mul(s, g)] for g in B.group]
            pot = [0] * len(B.group)
            for i, (parent, letter) in B.parent.items():
                if i:
                    k = LETTERS.index(letter)
                    src = left[parent if k < 3 else i]
                    pot[i] = pot[parent] ^ self.edge[src][k % 3]
            vals = []
            for e in B.chords:
                i, j = divmod(e, 3)
                t = B.next[i][j]
                vals.append(pot[i] ^ self.edge[left[i]][j] ^ pot[t])
            yield s, vals

    def translates(self):
        piv = {}
        for s, vals in self.translated_chords():
            action = substitution([vals[i] for i in self.section])
            for v, c in zip(vals, self.p):
                insert(piv, v ^ action(c))
        return piv

    def finish(self):
        cls = self.conjugacy()
        print("cyclic order-four class representatives and sizes", cls, flush=True)
        piv = {}
        for q, _ in cls:
            for v in self.T.rows(q, self.edge):
                insert(piv, v)
        self.impose(piv)
        print("after class transfers", self.d, flush=True)
        while True:
            piv = self.translates()
            if not piv:
                break
            self.impose(piv)
            print("after invariant closure", self.d, flush=True)
        return self.d

    def verify(self):
        assert not self.translates(), "projection kernel not Q-invariant"
        for q, n in self.conjugacy():
            assert not any(self.T.rows(q, self.edge)), f"transfers survive for {q}"
        print(
            "independent columns span; Q-invariance and every class transfer verified",
            flush=True,
        )


def read_data(raw, padded):
    n, d = struct.unpack_from("<II", raw)
    stride = 8 * ((d + 63) // 64) if padded else (d + 7) // 8
    assert len(raw) == 8 + n * stride
    return d, [
        int.from_bytes(raw[8 + k * stride : 8 + (k + 1) * stride], "little")
        for k in range(n)
    ]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("source", type=Path)
    ap.add_argument("--verify", action="store_true")
    ap.add_argument("--output", type=Path)
    a = ap.parse_args()
    raw = a.source.read_bytes()
    T = Transfers()
    d, p = read_data(zlib.decompress(raw) if a.verify else raw, not a.verify)
    M = Projection(T, d, p)
    if a.verify:
        M.verify()
        return
    print("sample quotient dimension", d, flush=True)
    M.finish()
    M.verify()
    raw = struct.pack("<II", T.n, M.d) + b"".join(
        v.to_bytes((M.d + 7) // 8, "little") for v in M.p
    )
    if a.output:
        a.output.write_bytes(zlib.compress(raw, 9))
    print("exact elementary quotient dimension", M.d)


if __name__ == "__main__":
    main()
