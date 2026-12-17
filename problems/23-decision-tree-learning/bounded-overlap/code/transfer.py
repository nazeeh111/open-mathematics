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
    """All 65,536 prediction sets per fixture on a four-dimensional cube.

    Given the prediction set U we take ALL admissible subcubes in U.
    This maximizes the admissible union at the same error set.
    """
    X = range(16)
    cubes = []
    for tri in product(range(3), repeat=4):
        pins = sum(1 << j for j in range(4) if tri[j] != 2)
        ones = sum(1 << j for j in range(4) if tri[j] == 1)
        face = sum(1 << x for x in X if x & pins == ones)
        cubes.append((face, pins))
    require(len(set(face for face, _ in cubes)) == 81)
    out = []
    for targets, split in [([(3, 3)], 0),
                           ([(3, 3), (12, 12)], 0),
                           ([(3, 1), (6, 2), (12, 8)], sum(1 << x for x in X if x & 3 == 1))]:
        allowed = sum(1 << x for x in X if any(label(t, x) for t in targets))
        require(not split & ~allowed)
        positive = allowed ^ split
        # A forcing pattern must work in the ambient cube. Its
        # coordinates are all free in each subcube it certifies.
        forces = [p for face, p in cubes if p.bit_count() <= 2 and not face & ~allowed]
        adm = [face for face, pins in cubes if any(not pins & p for p in forces)]
        tight = without_exception = nonempty = 0
        for U in range(1 << 16):
            charged = 0
            for face in adm:
                if not face & ~U:
                    charged |= face
            missed = (U & positive).bit_count()
            bound = 4*(missed+split.bit_count())
            require(charged.bit_count() <= bound, "narrow ambient prescription")
            tight += int(0 < bound == charged.bit_count())
            nonempty += bool(charged)
            without_exception += charged.bit_count() > 4*missed
        out.append(dict(supports=len(set(forces)), admissible_cubes=len(adm),
                        unions=1 << 16, nonempty=nonempty, tight=tight,
                        fails_without_exception=without_exception))
    require(out[0]["tight"] > 0)
    require(out[-1]["fails_without_exception"] > 0)
    # A rule-dependent promise is weaker. For x0 AND x1 the union
    # x0 OR x1 contains three quarters of the cube. Each component
    # can force a one by setting its other bit, yet errors occupy
    # only one quarter. A width-one ambient guarantee would imply
    # 12 <= 2*4 here. No width-one ambient prescription exists.
    U = {x for x in X if x & 3}
    F = {x for x in X if x & 3 == 3}
    require(all((x | (3 ^ (x & 3))) in F for x in U))
    require(all((3 ^ (x & 3)).bit_count() <= 1 for x in U))
    require(len(U) > 2*len(F))
    return dict(ambient=out, conditional_only=[len(U), len(F)])


if __name__ == "__main__":
    save(dict(address=address_trials(), pivots=edit_trials(), gates=gate_counts(),
              preimages=patterns()), "transfer.json", sys.argv[1:])
