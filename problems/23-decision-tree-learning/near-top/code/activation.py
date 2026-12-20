"""A literal activation expansion checked by direct interpolation.

This 16-bit instance tests isolation of two overlapping top supports,
the guard penalty, and controller eligibility. It does not instantiate
the asymptotic random allocation or the probability tails.
"""
from collections import Counter
from itertools import product
import json


N = 16
MASK = (1 << N)-1
DATA = (0b011111 << 8, 0b111110 << 8, 1 << 14, 1 << 15)
FIELDS = (0, 2, 3, 5, 7, 11)


def gate(x):
    t = (x >> 5) & 3
    y = ((x >> 1) ^ (x >> 2)) & 1
    enabled = (x >> 4) & 1 and ((x >> 7) & 1) == (t & 1)
    return t if enabled and (t < 2 or y == (t & 1)) else None


def answer(x):
    t = gate(x)
    payload = ((x >> 1) & 7).bit_count() % 2 if t is None else int(x & DATA[t] == DATA[t])
    return (x & 1) ^ payload


def coefficients(values):
    a = values[:]
    for i in range(len(values).bit_length()-1):
        bit = 1 << i
        for base in range(0, len(a), 2*bit):
            for j in range(base, base+bit):
                a[j+bit] -= a[j]
    return {i: c for i, c in enumerate(a) if c}


def restricted(poly, fixed, ones):
    a = Counter()
    for s, c in poly.items():
        if not s & (fixed ^ ones):
            a[s & ~fixed] += c
    return {i: c for i, c in a.items() if c}


def submasks(mask):
    x = mask
    while x:
        yield x
        x = (x-1) & mask
    yield 0


def localized(fixed, ones):
    # Independently reconstruct on the actual subcube, reindexing bits.
    masks = list(submasks(MASK ^ fixed))[::-1]
    a = coefficients([answer(x | ones) for x in masks])
    return {masks[i]: v for i, v in a.items()}


def check():
    if not __debug__:
        raise RuntimeError("enable assertions")
    assert all(s.bit_count() == 5 for s in DATA[:2])
    assert not ((DATA[0] | DATA[1]) & (DATA[2] | DATA[3]))
    table = [answer(x) for x in range(1 << N)]
    assert sum(table) == 1 << (N-1)
    poly = coefficients(table)
    # Coefficient polynomials of the two degree-five supports.
    expected = [coefficients([(1-2*(x & 1))*int(gate(x) == t)
                              for x in range(256)]) for t in (0, 1)]
    c = Counter()
    for idx, cube in enumerate(product((-1, 0, 1), repeat=8)):
        # Vary the auxiliary bit, parity cell, signal, packet and marker,
        # and an endpoint of the first data support.
        coords = [0, 1, 2, 4, 5, 6, 7, 8]
        fixed = sum(1 << j for j, z in zip(coords, cube) if z != -1)
        ones = sum(1 << j for j, z in zip(coords, cube) if z == 1)
        f = restricted(poly, fixed, ones)
        if idx % 137 == 0:
            assert localized(fixed, ones) == f
            c["subcubes_recomputed"] += 1
        c["restrictions"] += 1
        for t in (0, 1):
            if DATA[t] & fixed:
                continue
            actual = {s ^ DATA[t]: v for s, v in f.items() if s & DATA[t] == DATA[t]}
            ref = restricted(expected[t], fixed, ones)
            assert ref == actual
            c["isolated_coefficients"] += 1
            if not actual:
                continue
            for prime in FIELDS:
                terms = [s for s, z in f.items() if z % prime] if prime else f
                degree = max(map(int.bit_count, terms))
                for y in (1, 2):
                    if fixed & (1 << y):
                        continue
                    local = max((s.bit_count() for s in terms if s & (1 << y)), default=0)
                    assert local+1 < degree
                    c["field_and_control_checks"] += 1
    c.update({"inputs": len(table), "integer_terms": len(poly)})
    return dict(c)


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True, indent=2))
