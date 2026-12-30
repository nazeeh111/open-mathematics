"""Read the horizontal projection of the width-threshold construction.

Use a model Plan from width_threshold.py, q >= Q, before any transfer.
Supply integer parts of sample residue and short coordinate. Neither query
expands the grid list. Each returned family gives a single interval.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import ceil

from width_threshold import threshold


@dataclass(frozen=True)
class Sequence:
    first: int
    step: int
    length: int
    top: bool
    previous: int
    bands: int
    start: int
    stride: int


def sequences(p):
    e = p.s if p.beta % 2 == 0 else 0
    a, lower = p.a, p.beta//2
    upper = p.beta-1-lower
    if e:
        yield Sequence(1, 1, e, False, 0, lower, a-1, 2*a-1)
    if upper:
        shift = a*max(0, e-1)
        for first, top, previous, bands in ((e+1, True, 0, upper),
                                            (e+2, False, e, lower)):
            yield Sequence(first, 2, upper*p.s, top, previous, bands,
                           first*(a-1)+shift, 2*(a-1))


def fixed(p):
    """The constant initial and terminal grids, in global coordinates."""
    a, b, H = p.a, p.b, p.H
    lower = p.beta//2
    seq = next(sequences(p))
    u = seq.bands*p.s
    w = (p.beta-1-seq.bands)*p.s
    U = u*a+seq.bands*b
    for lo, hi in ((0, u*a), (U+b, U+b+(p.d+1)*a), (H-w*a, H)):
        if lo < hi:
            y, z = (H-hi, H-lo) if seq.top else (lo, hi)
            yield 0, (a-1)*b, y, z
    last = (threshold(p.beta, p.s)-a+1)*b
    y = (lower+1)*b
    yield last+1, p.W, y, y+(p.d+p.h)*a


def stage(p, seq, m):
    """x endpoints, global y endpoints, and coefficients of a*m.
    The special single-layer row has coefficients None."""
    a, b, d, H = p.a, p.b, p.d, p.H
    i, v = seq.first+seq.step*m, seq.previous+m
    z, c = divmod(v, seq.bands)
    X = (seq.start+seq.stride*m)*b
    repeat = seq.step == 1 and m+1 < seq.length
    F = X+(a-1+(a if repeat else 0))*b
    Y = X+(i+z)*b
    Z = Y+b
    T, G = (X+(a-1)*b+1, X+a*b) if repeat else (F+1, F)
    u = seq.bands*p.s-v
    w = p.h-i-u
    U = u*a+seq.bands*b
    A = (u-1)*a+(seq.bands-c-1)*b
    r = 1 if seq.step == 1 else i
    B = U+(d+r)*a
    C = U+(d+i)*a+b
    delta = seq.step-1
    rows = (
        (X, F, 0, (u-1)*a, (0, -1)),
        (X, Y, (u-1)*a, u*a, (-1, -1)),
        (X, F, H-w*a, H, (delta, 0)),
        (X+1, Y+1, U, U+d*a, (-1, -1)),
        (X+1, T, U+d*a, B, (-1, -1 if seq.step == 1 else 1)),
        (X+1, T, B+b, C, (-1 if seq.step == 1 else 1, delta)),
        (Y, Z, A, A+(d+1)*a, None),
        (Z, G, U-a, U+d*a, (-1, -1)),
        (T, F+1, U+d*a+b, C, (-1, delta)),
        (G, F, U-a+b, U+d*a+b, (-1, -1)),
    )
    if not seq.top:
        return rows
    return tuple((l, r, H-hi, H-lo, None if coeff is None else (-coeff[1], -coeff[0]))
                 for l, r, lo, hi, coeff in rows)


@dataclass(frozen=True)
class Affine:
    slope: Fraction
    intercept: Fraction

    def at(self, j):
        return self.slope*j+self.intercept


@dataclass(frozen=True)
class Reading:
    family: tuple
    lo: int
    hi: int
    left: Affine
    right: Affine

    def interval(self, j):
        return ceil(self.left.at(j)), ceil(self.right.at(j))


def read_layer(p, residue, layer):
    """Yield the active records with the affine formulas on tracks.
    The family identifiers are common to all layers."""
    if not (type(residue) is type(layer) is int and 0 <= residue < p.b and
            0 <= layer and residue+layer*p.b < p.W):
        raise ValueError("invalid model sample")
    if p.q < threshold(p.beta, p.s) or p.q % p.a != p.s-1:
        raise ValueError("expected an attaining model width")
    point = residue+layer*p.b
    for k, (l, r, lo, hi) in enumerate(fixed(p)):
        if l <= point < r:
            yield Reading(('wall', k), lo, hi, Affine(0, lo//p.a), Affine(0, hi//p.a))
    for seq in sequences(p):
        for eps in ((0, 1) if not residue else (0,)):
            m = (layer-seq.start-eps)//seq.stride
            if not 0 <= m < seq.length:
                continue
            for row, (left, right, lo, hi, coeff) in enumerate(stage(p, seq, m)):
                if eps != int(left % p.b > residue) or not (left <= point < right and lo < hi):
                    continue
                if coeff is not None:
                    endpoints = []
                    for value, alpha in zip((lo, hi), coeff):
                        slope = Fraction(alpha, seq.stride)
                        const = value//p.a-alpha*m-slope*(seq.start+eps)
                        if alpha > 0:
                            const -= Fraction(seq.stride-1, seq.stride)
                        endpoints.append(Affine(slope, const))
                    key = (seq.first, row)
                else:
                    z, c = divmod(seq.previous+m, seq.bands)
                    if p.s <= seq.bands:
                        key = (seq.first, row, 'phase', z)
                        slope = Fraction(-1-p.d, seq.stride+seq.step)
                    else:
                        key = (seq.first, row, 'position', c)
                        slope = Fraction(-seq.bands, seq.bands*(seq.stride+seq.step)+1)
                    if seq.top:
                        slope = -slope
                    endpoints = [Affine(slope, v//p.a-slope*layer) for v in (lo, hi)]
                yield Reading(key, lo, hi, *endpoints)


def support(p, residue, layer):
    return [(r.lo, r.hi) for r in read_layer(p, residue, layer)]


def tracks(p, residue, layer):
    return [r.interval(layer) for r in read_layer(p, residue, layer)]
