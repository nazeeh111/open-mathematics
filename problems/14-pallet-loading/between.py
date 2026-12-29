"""Indexed packings between successive height periods.

Use python3 -B between.py. Run in the pallet problem directory.
A missing plan means this decision procedure does not apply.
"""

from dataclasses import dataclass, replace

from audit_turns import check
from cyclic import Grid, normalized, verify_grids
from inverse_stacks import bounds as inverse
from multiples import bounds as multiple


@dataclass(frozen=True)
class Between:
    W: int
    H: int
    a: int
    b: int
    transpose: bool
    base: int
    count: int

    def core(self):
        method = multiple if self.b % self.a == 1 else inverse
        return method(self.W, self.base, self.a, self.b)[1]

    def tile_at(self, i):
        if type(i) is not int or not 0 <= i < self.count:
            raise IndexError(i)
        c = self.core()
        if i < c.count:
            g = c.tile_at(i)
        else:
            row, col = divmod(i - c.count, self.W // self.b)
            g = Grid(col * self.b, self.base + row * self.a, self.b, self.a, 1, 1)
        return Grid(g.y, g.x, g.h, g.w, 1, 1) if self.transpose else g


def plan(A, B, u, v):
    """Return a plan for the optimum on a decided instance, else None."""
    P, S, a, b, _ = normalized(A, B, u, v, 1)
    a, b = sorted((a, b))
    if a <= 1:
        return None
    h = pow(b, -1, a)
    for W, H, flip in ((P, S, False), (S, P, True)):
        s = W // b - a
        t = h * H % a
        R = (H - t * b) // a
        if W % b or not 1 <= s < a or s % h or not t or s + t > a or R < b:
            continue
        x = s // h
        M, e = divmod(x * t, a)
        k = (M + e - 1) // e if e else 0
        color = x * (t * b % a) > e * b
        q = h * e
        if not color and k >= 2 and R < k * b and (a - t <= k * q or k * e - M > k):
            continue
        miss = color or R < k * b
        count = W * H // (a * b) - miss
        base = ((1 if miss else max(1, k)) * a + t) * b
        cert = Between(W, H, a, b, flip, base, count)
        core = cert.core()
        if core is None or core.count + (R - (base - t * b) // a) * (W // b) != count:
            raise AssertionError((A, B, u, v, core, cert))
        return cert
    return None


def verify(A, B, u, v, n, cert):
    """Check a request against the recomputed plan, without reading tiles."""
    normalized(A, B, u, v, n)
    if type(cert) is not Between:
        return False
    fields = vars(cert)
    if fields.keys() != Between.__annotations__.keys():
        return False
    if any(type(fields[k]) is not t for k, t in Between.__annotations__.items()):
        return False
    return n <= cert.count and plan(A, B, u, v) == cert


def stress():
    from classify import classify

    examples = [
        (10, 21, 1, 3, 7),
        (12, 25, 1, 5, 5),
        (16, 33, 1, 5, 10),
        (19, 48, 2, 3, 13),
        (25, 63, 2, 7, 11),
        (51, 77, 2, 11, 28),
    ]
    # Cross both the zero cases and the short-side color obstruction
    # with inverse one and with a larger inverse.
    cases = [
        (16, 19, 3, 4, 25),
        (25, 23, 3, 5, 38),
        (30, 34, 4, 5, 50),
        (210, 177, 9, 14, 294),
        (143, 197, 10, 11, 255),
        (323, 249, 11, 17, 429),
    ]
    for W, H, a, b, n in cases:
        c = plan(W, H, a, b)
        assert c.count == n and verify(W, H, a, b, 1, c)
        assert not verify(W, H, a, b, n + 1, c)
        assert not verify(W, H, a, b, 1, replace(c, transpose=int(c.transpose)))
        assert not verify(W, H, a, b, 1, replace(c, count=n + 1))
        for j in (-1, n, False):
            try:
                c.tile_at(j)
            except IndexError:
                pass
            else:
                raise AssertionError("out-of-range index accepted")
        check(W, H, a, b, n, (c.tile_at(i) for i in range(n)))
    print("boundary layouts", len(cases), "tiles", sum(x[-1] for x in cases))
    # Failing a hypothesis of the converse cannot prove rejection.
    for a, b, s, t in [(86, 173, 9, 77), (37, 75, 7, 27), (51, 77, 14, 37)]:
        assert plan((a + s) * b, (a + t) * b + a, a, b) is None
    print("outside the converse: 3 undecided instances")
    boxes = 0
    for a, b, h, x, t in examples:
        s = h * x
        M, e = divmod(x * t, a)
        k = (M + e - 1) // e
        W = (a + s) * b
        for delta in (-1, 0):
            H = (k * a + t) * b + delta * a
            n = W * H // (a * b)
            args = (W, H, a, b)
            c = plan(*args)
            assert c.count == n + delta
            assert verify(*args, n + delta, c)
            assert not verify(*args, n + delta + 1, c)
            assert not verify(*args, 1, replace(c, base=c.base + a))
            check(*args, c.count, [c.tile_at(i) for i in range(c.count)])
            boxes += c.count
            print(args, "area", n, "exact", c.count, "prior", classify(*args, n).result)
            swapped = (7 * H + 2, 7 * W + 4, 7 * b, 7 * a)
            d = plan(*swapped)
            assert d.count == c.count and verify(*swapped, c.count, d)
            for i in (0, c.count // 2, c.count - 1):
                assert verify_grids(*swapped, 1, [d.tile_at(i)])
    print("complete placements", boxes)
    for z in (2, 4, 2**37):
        h = e = k = z
        x = z * (3 * z + 1)
        t = 3 * z**3 + 1
        a = 9 * z**3 + 3 * z * z + 3
        b = (x + 1) * a + pow(h, -1, a)
        assert x * t == z * z * a + z and (b * h) % a == 1
        assert (
            h * x + t <= a
            and a - h * x > 3 * h * e - 2
            and a - t > k * h * e
            and x * (t * b % a) < e * b
        )
        for delta in (-1, 0, 1):
            W = (a + h * x) * b
            H = (k * a + t) * b + delta * a
            args = W, H, a, b
            c = plan(*args)
            assert c.count == W * H // (a * b) - (delta < 0)
            assert verify(*args, c.count, c)
            for i in (0, c.count // 2, c.count - 1):
                assert verify_grids(*args, 1, [c.tile_at(i)])
        print("h=e=K", z, "n bits", c.count.bit_length())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to retain the checks.")
    stress()
