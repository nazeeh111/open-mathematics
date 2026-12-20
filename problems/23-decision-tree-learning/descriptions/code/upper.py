"""Construct and symbolically check real trees and model the adaptive tail."""
from collections import Counter
from functools import lru_cache
import json


def check(test, *arg):
    if not test:
        raise AssertionError(arg)


def bit_list(x):
    while x:
        i = x & -x
        yield i
        x ^= i


def xor_term(poly, term):
    pos, neg = term
    s = neg
    while True:
        poly.symmetric_difference_update({pos | s})
        if not s:
            return
        s = (s-1) & neg


def restrict(poly, zeros, ones):
    out = set()
    for m in poly:
        if not m & zeros:
            out.symmetric_difference_update({m & ~ones})
    return out


def intervene(terms):
    pins = 0
    while terms:
        freq = Counter(i for pos, _ in terms for i in bit_list(pos))
        bit = max(freq, key=freq.get)
        pins |= bit
        terms = [(pos, neg) for pos, neg in terms if not pos & bit]
    return pins


def build(t, terms, masks, cap, keep=5):
    """0 and 1 are leaves and (i, low, high) are explicit nodes."""
    def pin(rows, i, high):
        return [(pos & ~i, neg & ~i) for pos, neg in rows
                if not (neg if high else pos) & i]

    def go(rows, steps, mask):
        wide = [(pos, neg) for pos, neg in rows if
                2*(pos | neg).bit_count() >= t]
        if wide:
            if not steps:
                return 0
            counts = Counter((i, val) for pos, neg in wide
                             for val, bits in ((0, pos), (1, neg))
                             for i in bit_list(bits))
            i, _ = max(counts, key=counts.get)
        else:
            if len(rows) > keep:
                return 0
            active = next((p | q for p, q in rows if p | q), 0)
            if not active:
                if not mask:
                    return len(rows) & 1
                i = mask & -mask
                a = go(rows, steps, mask ^ i)
                b = invert(a)
                return (i, a, b)
            i = active & -active
        return (i, go(pin(rows, i, False), steps-1, mask),
                go(pin(rows, i, True), steps-1, mask))

    def invert(tree):
        if isinstance(tree, int):
            return 1-tree
        return tree[0], invert(tree[1]), invert(tree[2])

    return go(terms, cap, masks)


def verify(tree, n, poly):
    # Resolve each leaf exactly on its entire subcube by the canonical ANF.
    counts = Counter()
    total = 0

    def read(v, zeros, ones):
        nonlocal total
        if isinstance(v, int):
            current = restrict(poly, zeros, ones)
            check(current == ({0} if v else set()), zeros, ones)
            depth = (zeros | ones).bit_count()
            counts[depth] += 1
            total += 2**(n-depth)
            return
        bit, old, new = v
        check(bit.bit_count() == 1 and not bit & (zeros | ones))
        read(old, zeros | bit, ones)
        read(new, zeros, ones | bit)

    read(tree, 0, 0)
    check(total == 2**n)
    return {"checked_leaves": sum(counts.values()), "largest_depth": max(counts),
            "points_certified_by_anf": total}


def real_tree():
    t = 60
    mask = 3 << (2*t)
    n = 2*t+2
    terms = [((2**t-1) ^ 1, 1), ((2**t-2) << t, 1 << t)]
    poly = set(bit_list(mask))
    for term in terms:
        xor_term(poly, term)
    check(max(i.bit_count() for i in poly) == t)
    # A concrete fixed-field encoding with one sign per raw literal.
    # Six 32-bit fields for n,t,mask length,width,term and monomial counts.
    index_bits = (n-1).bit_length()
    length = (6*32 + len(terms)*t*(index_bits+1)
              + sum(32 + i.bit_count()*index_bits for i in poly))
    b = (length+1).bit_length()
    lam = (n+t-1)//t
    check(lam*b <= t and (t+1)**2 <= 2**(t//4))
    pin = intervene(terms)
    check(restrict(poly, pin | mask, 0) == set())
    check(pin.bit_count()+1 < t)
    tree = build(t, terms, mask, 16*t)
    return {"degree": t, "bits": n, "input_length": length, "b": b,
            "lambda": lam, "zero_pins": list(bit_list(pin)),
            **verify(tree, n, poly)}


def minimum_unresolved():
    # Verify the primitive used by the dimension algorithm on every
    # three-bit ANF by a second direct truth-table recursion.
    count = 0
    for word in range(256):
        poly = {i for i in range(8) if word >> i & 1}

        @lru_cache(None)
        def cost(z, o, steps):
            if restrict(poly, z, o) <= {0}:
                return 0
            if not steps:
                return 2**(3-(z | o).bit_count())
            return min(cost(z | i, o, steps-1) + cost(z, o | i, steps-1)
                       for i in bit_list(7 ^ (z | o)))

        def opt(xs, left, steps):
            if len({sum(m & x == m for m in poly) % 2 for x in xs}) == 1:
                return 0
            if not steps:
                return len(xs)
            return min(sum(opt([x for x in xs if bool(x & i) == h], left-{i}, steps-1)
                           for h in (False, True)) for i in left)

        for depth in range(4):
            check(cost(0, 0, depth) == opt(list(range(8)), {1, 2, 4}, depth))
            count += 1
    return count


def adaptive_six():
    # Disjoint width-four rows. Stop at three tests of each row, with
    # irrelevant queries interspersed and the order depending on answers.
    # Calculate mass in integer units of the depth-limit denominator.
    limit = 36

    @lru_cache(None)
    def visit(step, used, alive, history):
        if alive < 6:
            return 0
        if min(used) >= 3:
            return 1 << (limit-step)
        if step >= limit:
            return 0
        if step % 3 == 0:
            return sum(visit(step+1, used, alive, y) for y in (0, 1))
        i = next(j for j in (range(6) if history else reversed(range(6))) if used[j] < 3)
        tail = used[:i] + (used[i]+1,) + used[i+1:]
        return visit(step+1, tail, alive-1, 0)+visit(step+1, tail, alive, 1)
    good = visit(0, (0,)*6, 6, 0)
    check(good * (1 << 18) == 1 << limit)
    for t in range(2, 130):
        check(3**(32*t) * 2**(13*t) < 4**(32*t))
        check(2*(3*t-t//16-6*(t//16)) >= 5*t)
    check(16**2 * 3**32 * 32 < 4**32)
    return {"six_prescribed_bits_each": 3, "survival_numerator": good, "denominator": 2**limit}


if __name__ == "__main__":
    print(json.dumps({"ordinary_tree": real_tree(), "adaptive": adaptive_six(),
                      "three_bit_optimizations": minimum_unresolved()},
                     indent=2, sort_keys=True))
