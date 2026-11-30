"""The certified even quotient of the (0,0,1) block over GF(4)."""

from pathlib import Path
import sys, json
from oracle import Block

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "covers"))
from test import Covers, bits, xor, folder


class High:
    def __init__(self, B):
        c = Covers()
        assert c.G == B.group
        piv = {}
        for spec in json.loads((folder / "valid-basis.json").read_text()):
            v = c.eval(spec)
            while v and (u := piv.get(v.bit_length())) is not None:
                v ^= u
            assert v
            piv[v.bit_length()] = v
        normal = []
        free = []
        for i in range(3403):
            if i + 1 in piv:
                normal.append(xor(normal[j] for j in bits(piv[i + 1] ^ (1 << i))))
            else:
                normal.append(1 << len(free))
                free.append(i)
        d = len(free)
        assert d == 168

        def apply(m, v):
            return xor(m[j] for j in bits(v))

        pairs = [(a, b) for a in range(82) for b in range(a, 82)]
        acts = []
        for t in (75, 15, 3, 1):
            p = [c.p[B.perms[t][i]] for i in c.rem]
            acts.append(
                [
                    apply(normal, c.tens(p[a], p[a]) if a == b else c.b(p[a], p[b]))
                    for a, b in (pairs[k] for k in free)
                ]
            )
        images = []
        for i in range(d):
            x = 1 << i
            for m in acts[:3]:
                y = x
                z = x
                for _ in range(4):
                    y = apply(m, y)
                    z ^= y
                assert apply(m, y) == x
                x = z
            y = apply(acts[3], x)
            z = apply(acts[3], y)
            assert apply(acts[3], z) == x
            images.append((x ^ y) | ((y ^ z) << d))
        hb = {}
        for v in images:
            while v and (r := hb.get(v.bit_length())) is not None:
                v ^= r
            if v:
                hb[v.bit_length()] = v
        assert len(hb) % 2 == 0
        self.h = len(hb) // 2
        self.d = d
        self.mask = (1 << d) - 1

        def omega(v):
            a = v & self.mask
            b = v >> d
            return b | ((a ^ b) << d)

        for v in images:
            t = omega(v)
            while t and (r := hb.get(t.bit_length())) is not None:
                t ^= r
            assert not t
        # The bilinear polarization is zero on the diagonal in char. two.
        gram = [[0] * 82 for _ in range(82)]
        diag = [0] * 82
        for i, (a, b) in enumerate(pairs):
            v = apply(images, normal[i])
            if a == b:
                diag[a] = v
            else:
                gram[a][b] = gram[b][a] = v
        base = {}
        for r in B.reps:
            idx = list(bits(c.p[r]))
            br = [xor(gram[i][j] for i in idx) for j in range(82)]
            qr = xor(diag[i] for i in idx) ^ xor(
                gram[i][j] for i in idx for j in idx if i < j
            )
            base[r] = (br, qr)
        self.cols = []
        for key in B.column_keys:
            r, t = divmod(key, B.n)
            br, qr = base[r]
            self.cols.append(qr if r == t else apply(br, c.p[t]))
        # Validate selected columns by projecting the actual 375 orbit images.
        for k in [0, 212, 333, 1001, 7181, 55555, 120000, 300001]:
            r, t = divmod(B.column_keys[k], B.n)
            a = b = 0
            for h, per in enumerate(B.perms):
                x, y = c.p[per[r]], c.p[per[t]]
                v = c.tens(x, x) if r == t else c.b(x, y)
                if h % 3 != 1:
                    b ^= v if h % 3 else 0
                else:
                    b ^= v
                if h % 3 != 2:
                    a ^= v
            assert (apply(normal, a) | (apply(normal, b) << d)) == self.cols[k]
        span = {}
        for v in self.cols:
            for u in (v, omega(v)):
                while u and (w := span.get(u.bit_length())) is not None:
                    u ^= w
                if u:
                    span[u.bit_length()] = u
        assert len(span) == 2 * self.h
        # Replace the redundant two 168-bit planes by three GF(4) coordinates.
        self.hmask = sum(1 << (2 * j) for j in range(self.h))
        basis = {}

        def sift(v, tag=0):
            while v and (r := basis.get(v.bit_length())) is not None:
                v ^= r[0]
                tag ^= r[1]
            return v, tag

        for v in images:
            if sift(v)[0]:
                j = len(basis)
                for w, label in ((v, 1 << j), (omega(v), 2 << j)):
                    rem, tag = sift(w, label)
                    assert rem
                    basis[rem.bit_length()] = (rem, tag)
        assert len(basis) == 2 * self.h
        unique = set(self.cols)
        lookup = {}
        for v in unique:
            rem, tag = sift(v)
            assert not rem
            assert sift(omega(v)) == (0, self.times(2, tag))
            lookup[v] = tag
        self.cols = bytearray(lookup[v] for v in self.cols)
        self.targets = self.cols[0] ^ self.cols[212]
        assert self.targets

    def times(self, x, v):
        a = v & self.hmask
        b = (v >> 1) & self.hmask
        if x == 0:
            return 0
        if x == 1:
            return v
        w = b | ((a ^ b) << 1)
        return w if x == 2 else v ^ w


if __name__ == "__main__":
    b = Block()
    h = High(b)
    print("Certified high quotient dimension over GF(4):", h.h)
    print("Projected target syndrome:", hex(h.targets))
