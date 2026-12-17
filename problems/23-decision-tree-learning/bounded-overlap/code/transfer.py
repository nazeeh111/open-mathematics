"""Exact tests for the two readouts, addresses, pivots and rare events.

The finite reductions in this file model the relevant gates directly.
They are independent of the greedy learner and the asymptotic CSP solver.
"""
from fractions import Fraction
from itertools import product
from math import comb
import sys

from learn import bits, require, save


def label(pattern, word):
    pins, ones = pattern
    return word & pins == ones


def one_chunks(g, U, J, units):
    """Expand NOT Z as actual layers of disjoint terms."""
    total = J*U
    h = total.bit_length()
    digits = [i for i in range(1, total+1) if units & (1 << (total-i))]
    require(all(i > g+h for i in digits) and len(digits) <= 1 << h)
    pfx = (1 << (g+h))-1
    guard = (1 << g)-1
    layers = [[] for _ in range(J)]
    for j in range(g):
        layers[0].append(((2 << j)-1, (1 << j)-1))
    for a in range(1 << h):
        start = guard | a << g
        if a >= len(digits):
            layers[0].append((pfx, start))
        else:
            size = digits[a]-g-h
            for j in range(size):
                chunk, offset = divmod(j, U)
                first = g+h+chunk*U
                pins = pfx | ((2 << offset)-1) << first
                layers[chunk].append((pins, start | 1 << (first+offset)))
    for ls in layers:
        for p, v in ls:
            require(not v & ~p and p.bit_count() <= U+g+h)
        for i, (p, v) in enumerate(ls):
            for q, w in ls[:i]:
                require((v ^ w) & (p & q), "overlap within address layer")
    return layers, digits


def address_trials():
    cases = []
    for g, U, J, units in [(1, 7, 1, 0), (1, 7, 1, 5), (1, 5, 2, 11),
                           (2, 5, 3, 257), (1, 4, 4, 1023)]:
        layers, digits = one_chunks(g, U, J, units)
        h = (J*U).bit_length()
        N = 1 << (J*U)
        guard = (1 << g)-1
        zeros = depth = 0
        for x in range(N):
            a = (x >> g) & ((1 << h)-1)
            size = digits[a]-g-h if a < len(digits) else 0
            expected = x & guard == guard and size and not (x >> (g+h)) & ((1 << size)-1)
            active = [sum(label(pair, x) for pair in ls) for ls in layers]
            require(max(active) <= 1, "layer failed")
            require(bool(expected) == (sum(active) == 0), "address comparison")
            zeros += int(bool(expected))
            depth = max(depth, sum(active))
        require(zeros == units and zeros + (N-units) == N, "exact mass")
        cases.append(dict(guard=g, chunk=U, layers=J, assignments=N,
                          requested=units, zeros=zeros, max_overlap=depth))
    return cases


def parity(x):
    # Two copies with two final gates each and one selector.
    left = (x & 3).bit_count() % 2
    right = ((x >> 2) & 3).bit_count() % 2
    return 1-right if x & 16 else left


def edit_trials():
    # Enumerate all pivot sets having a free gate in the desired copy,
    # and all values of the pivots including a recomputed selector.
    # In particular, this checks all functions of the free bits, since
    # we ask for the implication on each fiber separately.
    fibers = outputs = two = fragile = 0
    for output, targets in [(1, 3), (0, 12)]:
        for S in range(32):
            for gate in bits(targets & ~S):
                for x in range(32):
                    if x & S or not x & gate:
                        continue
                    fibers += 1
                    for mask in range(32):
                        if mask & ~S:
                            continue
                        y = x | mask
                        outputs += 1
                        exception = (y & 15).bit_count() >= 2
                        require(exception or parity(y) == output, "pivot overwrote a guarantee")
                        if parity(y) != output:
                            two += 1
                        # A shared parity g(X) XOR z admits complete
                        # cancellation by one nonlinear graph constraint.
                        z = (y & 3).bit_count() & 1
                        if S & 16 and output and (z ^ ((y & 3).bit_count() & 1)) == 0:
                            fragile += 1
    require(two > 0 and fragile > 0)
    return dict(fibers=fibers, all_pivot_extensions=outputs, two_high_needed=two,
                single_copy_failures=fragile)


def gate_counts():
    # Four independent gates, each a conjunction on a fresh block of
    # uniform bits. Enumerate their exact joint law rather than the
    # exponentially larger underlying cube.
    rows = []
    for q in [8, 12, 16]:
        total = 1 << (4*q+1)
        bad = ones = 0
        for x in range(32):
            h = (x & 15).bit_count()
            count = ((1 << q)-1)**(4-h)
            ones += count*parity(x)
            bad += count*(h >= 2)
        require(2*ones == total, "balanced selector")
        density = Fraction(bad, total)
        require(density <= Fraction(comb(4, 2), 1 << (2*q)), "two distinct gates")
        bound = 4*2**q*(density + Fraction(1, 1 << (2*q)))
        require(bound < Fraction(1, 8), "short-rule estimate")
        rows.append(dict(q=q, cubes=total, ones=ones, exceptional=bad, upper=str(bound)))
    return rows


def patterns():
    # Exhaust all subcube unions on three bits. The same face can be
    # listed repeatedly or overlap arbitrarily with another face.
    # The only positive point is 111. Its incident cubes need
    # at most three edits to reach it.
    f = 1 << 7
    all_cubes = set()
    unions = {0}
    for trits in product(range(3), repeat=3):
        face = sum(1 << x for x in range(8)
                   if all(b == 2 or b == ((x >> j) & 1) for j, b in enumerate(trits)))
        if face & f:
            all_cubes.add(face)
            unions |= {s | face for s in unions}
    for u in unions:
        require(u.bit_count() <= 8*(u & f).bit_count(), "preimages")
    require(max(map(int.bit_count, unions)) == 8)
    return dict(cubes=len(all_cubes), unions=len(unions))


if __name__ == "__main__":
    save(dict(address=address_trials(), pivots=edit_trials(), gates=gate_counts(),
              preimages=patterns()), "transfer.json", sys.argv[1:])
