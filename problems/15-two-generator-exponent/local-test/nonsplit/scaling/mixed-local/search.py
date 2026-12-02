"""Complete local Z/4 low-row dependency calculation and projected even images."""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys, zlib

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent))
from oracle import Basis, collect, scaled, inverse
from even_image import square_tensor

sys.path.insert(0, str(here.parent / "tensor"))
from project import load as load_tensor, apply

sys.path.insert(0, str(here.parent / "elementary"))
from close import read_data, bits, total, substitution
from scan import mul


def add(v, w):
    return v[0] ^ w[0], v[1] ^ w[1] ^ (v[0] & w[0])


def reduce_binary(v, p):
    while v and (w := p.get(v.bit_length())) is not None:
        v ^= w
    return v


def collect_value(chords, n):
    a, c = scaled(*collect(chords), 3)
    lo = hi = 0
    for i, x in a.items():
        bit = 1 << (i - 1)
        if x & 1:
            lo |= bit
        if x & 2:
            hi |= bit
    for (i, j), x in c.items():
        idx = n + (j - 1) * (j - 2) // 2 + i - 1
        bit = 1 << idx
        if x & 1:
            lo |= bit
        if x & 2:
            hi |= bit
    return lo, hi


class Full:
    def __init__(self):
        self.B = Basis()
        d, self.p = read_data(
            zlib.decompress((here.parent / "elementary" / "quotient.z").read_bytes()),
            False,
        )
        e, self.gamma = load_tensor()
        assert (d, e) == (113, 941)

    def quotient(self, word):
        i, _ = self.B.traverse(0, word)
        return self.B.group[i]

    def chords(self, word):
        i, s = self.B.traverse(0, word)
        assert i == 0
        return total(self.p[abs(j) - 1] for j in s)

    def horder(self, gens, cap=64):
        group = [self.B.group[0]]
        seen = set(group)
        for q in group:
            for g in gens:
                y = mul(q, g)
                if y not in seen:
                    seen.add(y)
                    group.append(y)
                    if len(group) > cap:
                        return 0
        return len(group)


class Local:
    def __init__(self, F, words):
        self.F = F
        self.words = words
        gens = list(map(F.quotient, words))
        self.group = H = [F.B.group[0]]
        ids = {H[0]: 0}
        self.paths = paths = [""]
        self.steps = steps = []
        self.edge = edge = []
        self.loops = loops = []
        for i, g in enumerate(H):
            row = []
            co = []
            for j, s in enumerate(gens):
                h = mul(g, s)
                w = paths[i] + "uv"[j]
                if h not in ids:
                    ids[h] = len(H)
                    H.append(h)
                    paths.append(w)
                    v = 0
                else:
                    loops.append(w + inverse(paths[ids[h]]))
                    v = len(loops)
                row.append(ids[h])
                co.append(v)
            steps.append(row)
            edge.append(co)
        self.prev = [[None, None] for g in H]
        for i, p in enumerate(steps):
            for j, t in enumerate(p):
                self.prev[t][j] = i
        self.ids = ids
        self.n = n = len(loops)
        assert n == len(H) + 1
        p = [F.chords(self.global_word(w)) for w in loops]
        sq = [square_tensor(x) for x in p]
        high = [apply(F.gamma, v) for v in sq]
        high.extend(
            apply(F.gamma, square_tensor(p[i] ^ p[j]) ^ sq[i] ^ sq[j])
            for j in range(n)
            for i in range(j)
        )
        self.high = substitution(high)

    def global_word(self, w):
        u, v = self.words
        m = {"u": u, "v": v, "U": inverse(u), "V": inverse(v)}
        return "".join(m[c] for c in w)

    def walk(self, start, w):
        i = start
        out = []
        for c in w:
            j = "uv".index(c.lower())
            if c.islower():
                a = self.edge[i][j]
                i = self.steps[i][j]
            else:
                i = self.prev[i][j]
                a = -self.edge[i][j]
            if a:
                out.append(a)
        return i, out

    def bad(self, g):
        return mul(mul(g, g), mul(g, g)) == self.group[0] and (
            g[1] != 65 or self.singular(g[0])
        )

    @staticmethod
    def singular(v):
        from sylow import rank_two

        return not rank_two(v)

    def seeds(self):
        for i, g in enumerate(self.group):
            if not self.bad(g):
                continue
            w = self.paths[i]
            starts = [self.group[0]]
            for _ in range(3):
                starts.append(mul(starts[-1], g))
            oi = [self.ids[x] for x in starts]
            offsets = [self.walk(x, w)[1] for x in oi]
            letters = [[self.walk(x, k)[1] for k in self.loops] for x in oi]
            for typ, indices in self.types():
                traces = []
                for j, off in enumerate(offsets):
                    for k in indices:
                        seq = letters[j][abs(k) - 1]
                        traces.extend(seq if k > 0 else (-s for s in reversed(seq)))
                    traces.extend(off)
                yield collect_value(traces, self.n), (w, indices)

    def types(self):
        yield "plain", ()
        for i in range(1, self.n + 1):
            yield "one", (i,)
            yield "two", (i, i)
        for i, j in combinations(range(1, self.n + 1), 2):
            yield "pair", (i, j)
            yield "comm", (-i, -j, i, j)

    def word(self, desc):
        q, ix = desc
        return (
            "".join(
                self.loops[j - 1] if j > 0 else inverse(self.loops[-j - 1]) for j in ix
            )
            + q
        )


def run(F, words, limit, path, stop_first=True):
    gs = list(map(F.quotient, words))
    order = F.horder(gs, limit)
    if not order:
        return None
    L = Local(F, words)
    odd = {}
    even = {}
    ds = []
    result = {}
    first = None

    def high(v, co):
        nonlocal first
        img = L.high(v)
        if img and first is None:
            terms = Counter()
            for i in bits(co[0] | co[1]):
                k = ((co[0] >> i) & 1) + 2 * ((co[1] >> i) & 1)
                terms[L.global_word(L.word(ds[i]))] += k
            certificate = {
                "generators": words,
                "local_order": order,
                "image": hex(img),
                "terms": [[n % 4, w] for w, n in sorted(terms.items()) if n % 4],
            }
            if path:
                path.write_text(json.dumps(certificate, separators=(",", ":")) + "\n")
            first = certificate
        h = reduce_binary(img, result)
        if h:
            result[h.bit_length()] = h
        z = reduce_binary(v, even)
        if z:
            even[z.bit_length()] = z

    count = 0
    for (a, b), src in L.seeds():
        count += 1
        co = (1 << len(ds), 0)
        while a and (r := odd.get(a.bit_length())) is not None:
            x, y, c = r
            b ^= y ^ (a & x)
            a ^= x
            co = add(co, c)
        if a:
            ds.append(src)
            odd[a.bit_length()] = a, b, co
            high(a, (0, co[0]))
        else:
            if L.high(b) and first is None:
                ds.append(src)
                high(b, co)
            else:
                high(b, co)
        if first and stop_first:
            break
    return (order, count, len(odd), len(even), len(result), first)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("u")
    ap.add_argument("v")
    ap.add_argument("--limit", type=int, default=32)
    ap.add_argument("--witness", type=Path)
    ap.add_argument("--complete", action="store_true")
    a = ap.parse_args()
    r = run(Full(), (a.u, a.v), a.limit, a.witness, not a.complete)
    print("outside cap" if r is None else r[:5], flush=True)


if __name__ == "__main__":
    main()
