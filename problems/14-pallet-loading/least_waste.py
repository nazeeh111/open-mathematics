"""A minimum-waste representative and a reader for binary pallet loading.

Public requests use positive integer A, B, u, v, n. The profiles of a wall
are its sets of fitting nonnegative counts of the two possible lengths.
Both orientations must fit for the change of profiles to be needed.
"""

from fractions import Fraction
from typing import NamedTuple

import quasilinear
import waste_kernel as wk
from equivalent_scales import ratios
from three import floor_hull

Pair = tuple[int, int]


def _sum(x: Pair, t: int, y: Pair) -> Pair:
    return x[0] + t * y[0], x[1] + t * y[1]


def parents(low: Fraction, high: Fraction) -> tuple[Pair, Pair]:
    """Neighbors of the first mediant strictly inside (low, high).

    Pairs are (denominator, numerator), with (0, 1) at infinity.
    """
    if not 0 < low < high:
        raise ValueError("expected a nonempty positive slope interval")
    l, r = (1, 0), (0, 1)
    while True:
        x, y = _sum(l, 1, r)
        if y <= low * x:
            # Largest jump that still reaches a slope <= low.
            t = (low * l[0] - l[1]) // (r[1] - low * r[0])
            l = _sum(l, t, r)
        elif y >= high * x:
            t = (r[1] - high * r[0]) // (high * l[0] - l[1])
            r = _sum(r, t, l)
        else:
            return l, r


def image(x: int, a: int, b: int, c: int, d: int) -> int:
    """Largest ci+dj over ai+bj <= x. The origin map for one coordinate."""
    return max(i * c + j * d for j, i in floor_hull(-b, x, a, x // b))


def board(z: wk.Instance, v: Pair) -> wk.Instance:
    W, H, a, b, n = z
    return wk.Instance(image(W, a, b, *v), image(H, a, b, *v), *v, n)


def _mixed(C: wk.Instance, P: wk.Instance) -> int:
    return C.W * P.H + C.H * P.W - C.n * (C.a * P.b + C.b * P.a)


def _combine(C, P, m, t):
    """C and P have a common maximizing pair on each of the two walls."""
    return wk.Instance(*(m * x + t * y for x, y in zip(C[:4], P[:4])), C.n)


def _edge(C, P, left):
    """B C+P is the excluded endpoint on this side of the center."""

    def cutoff(D):
        c, d = (C.a, C.b) if left else (C.b, C.a)
        q, p = (P.a, P.b) if left else (P.b, P.a)
        j = D * pow(d, -1, c) % c
        i = (D - j * d) // c
        if i < 0 or d * q - c * p != 1:
            raise ArithmeticError("bad parent or unsupported wall")
        return (i - p) // d

    B = max(0, cutoff(C.W), cutoff(C.H))
    return _combine(C, P, B, 1)


def _coefficients(C, L, R):
    return C.waste, _mixed(C, L), L.waste, _mixed(C, R), R.waste


def _ratio(z):
    return z.W * z.H // (z.a * z.b)


class Reduction(NamedTuple):
    original: wk.Instance
    center: wk.Instance
    left: wk.Instance
    right: wk.Instance

    @property
    def coefficients(self):
        return _coefficients(self.center, self.left, self.right)

    @property
    def excluded(self):
        return min(self.coefficients) < 0

    @property
    def endpoints(self):
        """Primitive limiting directions and supports. The limits are excluded."""
        C = self.center
        return _edge(C, self.left, True), _edge(C, self.right, False)

    @property
    def reversible_coefficients(self):
        """A negative term iff some equivalent board fails the area test."""
        return _coefficients(self.center, *self.endpoints)

    def negative(self):
        """An equivalent primitive board of negative waste, or None if impossible."""
        C = self.center
        if C.waste < 0:
            return C
        for E in self.endpoints:
            mixed = _mixed(C, E)
            if min(E.waste, mixed) < 0:
                t = C.waste + max(0, mixed) + 1
                z = _combine(C, E, 1, t)
                if z.waste >= 0:
                    raise ArithmeticError("failure to realize negative area")
                return z
        return None

    def minimum_floor(self):
        """The exact minimum of the rounded area bound and a realizing board."""
        C = self.center
        m = _ratio(C)
        for E in self.endpoints:
            mixed = (C.W * E.H + C.H * E.W) // (C.a * E.b + C.b * E.a)
            m = min(m, _ratio(E), mixed)
        probe = self._replace(
            center=C._replace(n=m + 1),
            left=self.left._replace(n=m + 1),
            right=self.right._replace(n=m + 1),
        )
        z = probe.negative()
        if z is None or _ratio(z) != m:
            raise ArithmeticError("failed rounded bound")
        return m, z._replace(n=C.n)

    def unique(self, factor: int = 1) -> wk.Instance:
        """Equivalent instance with expressible walls shorter than ab/factor."""
        if type(factor) is not int or factor < 1:
            raise ValueError("positive integer factor required")
        C, L = self.center, self.left
        s = 1 + factor * (max(C.W, C.H) + max(L.W, L.H))
        return wk.Instance(
            s * C.W + L.W, s * C.H + L.H, s * C.a + L.a, s * C.b + L.b, C.n
        )

    def small_ratio(self, factor: int = 1) -> wk.Instance:
        """A shorter multiplier for the same strict inequalities as unique()."""
        if type(factor) is not int or factor < 1:
            raise ValueError("positive integer factor required")
        C = self.center
        s = 1 + factor * max(C.W, C.H) // (C.a * C.b)
        return _combine(C, self.right, s, 1)

    def lift(self, grids):
        """Apply the support map once per grid, then check every footprint."""
        if not wk.check_grids(self.center, grids):
            raise ValueError("not a packing of the representative")
        out = tuple(transfer_grid(self.center, self.original, g) for g in grids)
        if not wk.check_grids(self.original, out):
            raise ArithmeticError("original footprint check failed")
        return out


def transfer_grid(src: wk.Instance, dst: wk.Instance, grid) -> wk.Grid:
    """Map one whole grid. Caller must check the two fitting-profile inclusions."""
    a, b = sorted((src.a, src.b))
    c, d = sorted((dst.a, dst.b))
    x, y, w, h, i, j = grid
    if (w, h) == (a, b):
        u, v = c, d
    elif (w, h) == (b, a):
        u, v = d, c
    else:
        raise ValueError("unexpected tile dimensions")
    return wk.Grid(image(x, a, b, c, d), image(y, a, b, c, d), u, v, i, j)


def reduce(A, B, u, v, n):
    """Return a Reduction, or None if at most one tile orientation fits."""
    original = wk.Instance(A, B, u, v, n)
    z = wk.normalize(*original)
    W, H, a, b, _ = z
    if min(W, H) < b:
        return None
    l, r = ratios(W, a, b)
    p, q = ratios(H, a, b)
    L, R = parents(max(l, p), min(r, q))
    C = _sum(L, 1, R)
    return Reduction(original, board(z, C), board(z, L), board(z, R))


def decode(A, B, u, v, n, raw, stats=None):
    """Original grids, () on an arithmetic acceptance, or None on rejection."""
    if type(raw) is not bytes:
        return None
    try:
        task = reduce(A, B, u, v, n)
        if task is None:
            return quasilinear.decode(A, B, u, v, n, raw, stats)
        if task.excluded:
            return None
        out = quasilinear.decode(*task.center, raw, stats)
        return task.lift(out) if out else out
    except (ValueError, ArithmeticError):
        return None


def verify(A, B, u, v, n, raw):
    return decode(A, B, u, v, n, raw) is not None


def decide(A, B, u, v, n):
    """Use the exact parameterized search. This may be very expensive."""
    task = reduce(A, B, u, v, n)
    if task is None:
        return quasilinear.decide(A, B, u, v, n)
    return not task.excluded and quasilinear.decide(*task.center)


def family(h, m):
    """Both walls tight. Waste (m-1)^2 in coprime units, least waste one."""
    if not all(type(i) is int and i >= 2 for i in (h, m)):
        raise ValueError("h,m must be integers >=2")
    a, b = m * h - 1, m * (h + 1) - 1
    D = h * a + (h - 1) * b
    return wk.Instance(D, D, a, b, 4 * h * (h - 1))


def wheel(a, b):
    """A square of side 2a^2-1 for consecutive sides a,b."""
    if a < 2 or b != a + 1:
        raise ValueError("expected consecutive sides")
    X, Y = a * a, (a - 1) * b
    return (
        wk.Grid(0, 0, a, b, a, a - 1),
        wk.Grid(X, 0, b, a, a - 1, a),
        wk.Grid(Y, X, a, b, a, a - 1),
        wk.Grid(0, Y, b, a, a - 1, a),
    )


def main():
    import argparse
    from collections import Counter
    from pathlib import Path

    def integer(text):
        return int(text, 2 if text.lower().startswith("0b") else 10)

    p = argparse.ArgumentParser(description=__doc__)
    for field in ("A", "B", "a", "b", "n"):
        p.add_argument(field, type=integer)
    p.add_argument(
        "--word", type=Path, help="hexadecimal certificate on the representative"
    )
    args = p.parse_args()
    X = args.A, args.B, args.a, args.b, args.n
    try:
        r = reduce(*X)
        data = bytes.fromhex(args.word.read_text("ascii")) if args.word else b""
    except (ValueError, OSError) as exc:
        p.error(str(exc))
    if r is not None:
        if r.excluded:
            print("infeasible by an area coefficient")
            return
        print(
            "representative",
            *(
                str(t) if t.bit_length() <= 96 else f"[{t.bit_length()} bits]"
                for t in r.center
            ),
        )
    s = Counter()
    out = decode(*X, data, stats=s)
    if out is None:
        print("word rejected")
    elif not out:
        print("accepted by arithmetic")
    else:
        print(
            s["data bits"],
            "data bits |",
            len(out),
            "original grids |",
            args.n.bit_length(),
            "bits in the count",
        )


if __name__ == "__main__":
    main()
