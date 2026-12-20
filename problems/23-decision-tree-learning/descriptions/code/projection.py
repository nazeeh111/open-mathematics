"""Exhaustive weighted restrictions for a signed XOR and its support witnesses."""
from itertools import product
from math import comb, prod
from fractions import Fraction
import json

from walk import coeff, maximal, require


T = 12
# The first two rows are incompatible. Either can hold with the third.
CORE = ((3, 3), (3, 2), (4, 4))
LENGTH = [T - s.bit_count() for s, _ in CORE]
N = 3 + sum(LENGTH)


def holds(i, x):
    support, need = CORE[i]
    return (x & support) == need


def tails(count):
    # Number of raw inputs for which the unpinned positive tail is all ones.
    for flags in product((False, True), repeat=len(count)):
        mult = prod(1 if ok else 2**free - 1 for ok, free in zip(flags, count))
        if mult:
            yield flags, mult


def parity(core, hit):
    return sum(b and holds(i, core) for i, b in enumerate(hit)) % 2


def restrictions():
    profiles = represented = near = 0
    smallest = Fraction(1)
    worst = Fraction(1 << T)
    for support in range(8):
        outside = [x for x in range(8) if x & support == 0]
        inside = [x for x in range(8) if x & support == x]
        for q in product(*(range(d+1) for d in LENGTH)):
            k = support.bit_count() + sum(q)
            if k >= T:
                continue
            free = [d - v for d, v in zip(LENGTH, q)]
            missed = sum(not (s & support or q[i]) for i, (s, _) in enumerate(CORE))
            close = sum(3*(free[i]+(s & ~support).bit_count()) < T
                        for i, (s, _) in enumerate(CORE))
            require(close <= 1)
            near += close
            weights = [0, 0]
            cleared = 0
            for flags, count in tails(free):
                choices = [([False, True] if good and used else [good])
                           for good, used in zip(flags, q)]
                vals = list(product(*choices))
                for x in outside:
                    if not any(hit and holds(i, x | y)
                               for i, hit in enumerate(flags) for y in inside):
                        cleared += count
                    outcomes = {parity(x | y, v) for v in vals for y in inside}
                    if len(outcomes) == 1:
                        weights[outcomes.pop()] += count
            total = 2**(N-k)
            require(4*cleared >= total)
            require(4*(2**T)*min(weights) >= missed*total)
            profiles += 1
            represented += prod(comb(d, v) for d, v in zip(LENGTH, q))
            smallest = min(smallest, Fraction(cleared, total))
            if missed:
                worst = min(worst, Fraction(min(weights)*2**T, missed*total))
    require(represented == sum(comb(N, k) for k in range(T)))
    return {"profiles": profiles, "represented_sets": represented, "one_close": near,
            "minimum_clear": str(smallest), "minimum_forced_scaled": str(worst)}


def witnesses():
    # For every nonempty cell on the core and mask bit, optionally require
    # fresh dummy bits all one to raise its degree to T-1. Work with exact
    # counts over the full raw cube and mask, multiplying out private tails.
    outcomes = []
    mass = 1 << (N+1)
    for z in range(2):
        for x in range(8):
            hist = [0, 0]
            for flags, count in tails(LENGTH):
                hist[parity(x, flags) ^ z] += count
            outcomes.append(hist)
    require([sum(h[b] for h in outcomes) for b in range(2)] == [mass//2]*2)
    ret = []
    for p in (0, 2, 3):
        seen = accurate = comparisons = 0
        for word in range(1, 1 << 16):
            cell = [(word >> j) & 1 for j in range(16)]
            full = coeff(cell, p)
            d = max(s.bit_count() for s in full)
            extra = T - 1 - d
            nz = {s & 7 for s in full}
            choices = [(r.bit_count() + extra, int((r|8) in full),
                        sum(not (r & a) for a, _ in CORE))
                       for r in nz if maximal(r, nz)]
            seen += len(choices)
            for bit in range(2):
                err = sum(h[1-bit] for j, h in enumerate(outcomes) if cell[j])
                size = mass << extra
                valid = err * 4**T <= size
                accurate += valid
                for r, a, misses in choices:
                    require(r + a < T and (err << (T+r+a+2)) >= misses*size)
                    require(not valid or misses <= 2)
                    comparisons += 1
        require(accurate > 0)
        ret.append({"modulus": p, "cells": 65535, "maximal_raw": seen,
                    "checks_both_labels": comparisons, "accurate_labeled": accurate})
    return ret


def masks():
    # The chosen raw supports need not all qualify in a sparse expansion.
    full = {0b0001, 0b1110, 0b1010}
    raw = {u & 7 for u in full}
    eligible = [r for r in raw if maximal(r, raw) and
                max(s.bit_count() for s in full if s & 7 == r) < 3]
    require(eligible == [1])
    return eligible


if __name__ == "__main__":
    print(json.dumps({"width": T, "raw_bits": N, "restrictions": restrictions(),
                      "witnesses": witnesses(), "sparse_raw_support": masks()},
                     sort_keys=True, indent=2))
