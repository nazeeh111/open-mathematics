"""Exact checks of affine projections and the weighted estimate. Python 3.10+."""
import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent


def check(ok, tag):
    if not ok:
        raise ArithmeticError(tag)


def ip(v):
    # Pair consecutive bits beginning with the two low bits.
    return (v & (v >> 1) & 0x55).bit_count() & 1


def sign(v):
    return 1 if not (v & 1) else -1


def spaces(n, bound):
    """All binary subspaces of rank at most bound, by adding one vector."""
    layer = {frozenset([0])}
    for r in range(bound + 1):
        yield from layer
        if r == bound:
            return
        layer = {u | frozenset(x ^ y for y in u) for u in layer
                 for x in range(1, 2**n) if x not in u}


def all_cosets():
    total = Counter()
    max_sum = 0
    for u in spaces(4, 4):
        remaining = set(range(16))
        while remaining:
            a = min(remaining)
            points = [x ^ a for x in u]
            remaining.difference_update(points)
            for linear in range(16):
                z = abs(sum(sign(ip(x) ^ (linear & x).bit_count()) for x in points))
                check(z <= 4, "unnormalized Walsh estimate")
                max_sum = max(z, max_sum)
                total[len(u)] += 1
    check(sum(total.values()) == 307 * 16 and max_sum == 4, "coset coverage")
    return {"by_number_of_points": {str(k): total[k] for k in sorted(total)},
            "max_absolute_sum": max_sum}


def rank_charges():
    count = Counter()
    for equations in spaces(8, 2):
        # Equations are the annihilator of the direction on two four-bit blocks.
        def loss(b):
            mask = (15 if b & 1 else 0) | (240 if b & 2 else 0)
            r = sum(x & ~mask == 0 for x in equations)
            check(r & (r - 1) == 0, "dimension")
            return r.bit_length() - 1

        def visit(marked):
            check(marked.bit_count() <= loss(marked) <= loss(3), "mark budget")
            after = False
            for b in (1, 2, 3):
                if b & marked:
                    continue
                if loss(marked | b) - loss(marked) >= b.bit_count():
                    after = True
                    visit(marked | b)
            if not after:
                for b in (1, 2, 3):
                    if b & marked == 0:
                        check(loss(marked | b) - loss(marked) < b.bit_count(), "density")
                count["terminal_paths"] += 1

        visit(0)
        count["directions"] += 1
    check(count["directions"] == 11051, "rank at most two")
    return dict(sorted(count.items()))


def soft_moments():
    # All joint laws of two sign bits with denominator 32.
    accepted = tested = 0
    worst = Q(0)
    for a, b, c in combinations(range(35), 3):
        p = [a, b-a-1, c-b-1, 34-c]
        tested += 1
        if any(abs(sum(p[x] * sign((x & mask).bit_count()) for x in range(4)))
               * 4**mask.bit_count() > 32 for mask in [1, 2, 3]):
            continue
        accepted += 1
        for target in range(4):
            v = Q(sum(p[x] * (1 << (x ^ target).bit_count()) for x in range(4)), 128)
            check(v <= Q(49, 64), "softened product estimate")
            worst = max(worst, v)
    check(tested == 6545 and accepted > 0, "histogram coverage")
    return {"joint_laws": tested, "admissible": accepted, "largest_moment": str(worst)}


def dependent_case():
    """Two requested slots, one pivot, and tags depending on the slots.

    The primary bits are p,q. A marked slot block M has bits M0=p^q, M1=0.
    Fixing M leaves p free and fixes q from p. Unmarked slot blocks x,y
    satisfy x0^y0=p. A marked tag block N equals x. Unmarked tag blocks
    u,v satisfy u0^v0=x0. All blocks have eight raw bits, with four pairs.
    """
    slots = [Counter(), Counter()]
    tags = [Counter(), Counter()]
    for x, y in product(range(256), repeat=2):
        row = (x ^ y) & 1
        a, b = sign(ip(x)), sign(ip(y))
        slots[row][a, b, x & 1] += 1
        label = ((x ^ y) >> 1) & 1
        for subset in range(4):
            tags[row][subset] += (sign(label) * (a if subset & 1 else 1)
                                  * (b if subset & 2 else 1))
    evidence = {}
    for p in (0, 1):
        hist = slots[p]
        total = sum(hist.values())
        check(total == 32768, "affine fiber")
        mx, my, mxy = (Q(sum(n * f(x, y) for (x, y, _), n in hist.items()), total)
                       for f in (lambda x, y: x, lambda x, y: y, lambda x, y: x*y))
        check(mx == my == Q(1, 16), "slot mean")
        check(mxy == Q(1+sign(p), 256) and mxy != mx*my, "dependent slots")
        soft = Q(sum(n*(1 if x == 1 else 2)*(1 if y == 1 else 2)
                     for (x, y, _), n in hist.items()), total * 4)
        check(soft == Q(2209+sign(p), 4096) <= Q(49, 64), "soft moment")
        check(Q(tags[p][3], total) == Q(1+sign(p), 256), "affine label")
        for mode, value in tags[p].items():
            check(Q(abs(value), total) <= Q(1, 4)**mode.bit_count(), "tag phase")
        joint = Q(sum(n * tags[z][(x == 1) + 2*(y == 1)]
                      for (x, y, z), n in hist.items()), total**2)
        check(abs(joint) <= soft, "joint conditional estimate")
        evidence[str(p)] = {"slot_product": str(mxy), "soft_moment": str(soft),
                            "full_label_correlation": str(joint)}
    return evidence


def audit():
    return {"character": all_cosets(), "marking": rank_charges(),
            "moments": soft_moments(), "mixed_affine": dependent_case()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    result = json.dumps(audit(), indent=2, sort_keys=True) + "\n"
    if parser.parse_args().check:
        check(result == (HERE / "affine.json").read_text(), "affine.json drift")
    print(result, end="")
