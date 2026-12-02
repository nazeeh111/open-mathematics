"""Verify the six-lag interval certificate for all odd p>=3 and count the
136-mask screening envelope. Python 3, standard library only. See eightfold.md.
"""
from collections import Counter
from itertools import combinations, product


# Entries are ordered by increasing lag. P_a and S_a have length q+a.
# The two strings on each line give forward and backward neighbors.
INTERVALS = (
    ("P2 P1 S0 P1 S1 P1", "- S1 - - S-1 -"),
    ("- P1 - - P0 -", "S1 S1 P1 S0 P1 S1"),
    ("P1 P1 - P0 - -", "P0 S1 P0 P1 S0 -"),
    ("S0 P1 S1 S1 P-1 -", "S2 S1 - S1 - -"),
)

# Represent a*q+b by (a,b).
ZERO = (0, 0)
P = (2, 1)  # p = 2q+1
# k = 4*h + b, with h affine in q and b constant.
LAGS = (((1, -1), 3), ((1, 0), 0), ((1, 0), 2),
        ((1, 0), 3), ((1, 1), 1), ((3, 1), 1))


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(k, x):
    return k*x[0], k*x[1]


def sub(x, y):
    return add(x, scale(-1, y))


def value(f, q):
    return f[0]*q + f[1]


def predicted(token):
    if token == "-":
        return ZERO, ZERO
    length = (1, int(token[1:]))
    if token.startswith("P"):
        return ZERO, length
    if token.startswith("S"):
        return sub(P, length), P
    raise ValueError(token)


def representatives(forms):
    """Integer representatives for every ordering of these affine functions.

    On the real line their order changes only at a pairwise crossing.
    Checking the floor of each crossing and its successor tests exact
    boundary values and all intervening integer intervals for q>=1.
    """
    samples = {1}
    for x, y in combinations(forms, 2):
        a, b = sub(x, y)
        if a:
            floor_root = (-b)//a
            samples.update(q for q in (floor_root, floor_root+1) if q >= 1)
    samples.add(max(samples)+1)
    return samples


def verify_table():
    forward_totals = []
    for r, directions in enumerate(INTERVALS):
        endpoints = Counter()
        forward = ZERO
        for direction, words in zip((1, -1), directions):
            tokens = words.split()
            assert len(tokens) == len(LAGS)
            for (h, b), token in zip(LAGS, tokens):
                next_r = (r+direction*b) % 4
                base = ZERO if r in (0, 3) else P
                next_base = ZERO if next_r in (0, 3) else P
                delta = add(sub(base, next_base), scale(direction, h))
                delta = add(delta, (0, (r+direction*b)//4))
                lo, hi = predicted(token)
                # Actual interval: [0,p) intersect [-delta,p-delta).
                raw_lo, raw_hi = scale(-1, delta), sub(P, delta)
                for q in representatives([ZERO, P, raw_lo, raw_hi, lo, hi]):
                    a = max(0, value(raw_lo, q))
                    z = min(value(P, q), value(raw_hi, q))
                    first, last = value(lo, q), value(hi, q)
                    assert 0 <= first <= last <= value(P, q)
                    assert ((z <= a and first == last) or
                            (a, z) == (first, last)), (r, direction, token, q)
                endpoints.update((lo, hi))
                if direction == 1:
                    forward = add(forward, sub(hi, lo))
        # Even multiplicity of every formal endpoint gives zero incidence
        # at every integer j, including when two distinct endpoints coincide.
        assert all(count % 2 == 0 for count in endpoints.values())
        forward_totals.append(forward)
    assert forward_totals == [(6, 6), (2, 1), (3, 2), (5, 2)]
    return forward_totals


def direct_edges(p):
    n = 8*p
    occupied = {i for i in range(n) if (i % 4 in (0, 3)) == (i < 4*p)}
    q = (p-1)//2
    lags = [4*value(h, q)+b for h, b in LAGS]
    incidences = Counter()
    edges = 0
    for k in lags:
        for i in occupied:
            if i+k in occupied:
                incidences.update((i, i+k))
                edges += 1
    assert all(count % 2 == 0 for count in incidences.values())
    assert edges == 16*q+11
    return lags, edges


def divisible(e, a, b):
    """Number of normalized mirrors divisible by (1+z)^e f^a h^b."""
    if e > 7 or a > 8 or b > 8:
        return 0
    d = e+8*(a+b)
    width = 136-d
    # For odd width the central coefficient of J/g must vanish.
    if width % 2 and e == 7:
        return 0
    return 1 << ((width+1)//2 - 1)


def exact(e, a, b):
    """Cap valuations at their exponents in J, then remove larger gcds."""
    return sum((-1)**(i+j+l)*divisible(e+i, a+j, b+l)
               for i, j, l in product((0, 1), repeat=3))


def envelope():
    counts = Counter()
    total = 0
    for e, a, b in product(range(8), range(9), range(9)):
        c = exact(e, a, b)
        assert c >= 0
        total += c
        if e not in (3, 5, 6):
            continue
        if a+b > 8:
            counts["high", e] += c
        elif a+b == 8 and a > b:
            counts["split", e] += c
    assert total == 1 << 67
    assert sum(counts.values()) == 69_524_783_104
    return counts


if __name__ == "__main__":
    print("Forward-edge totals (slope, intercept):", verify_table())
    for p in (3, 5, 17):
        print(f"p={p}: lags and number of edges:", direct_edges(p))
    counts = envelope()
    for kind in ("high", "split"):
        entries = [counts[kind, e] for e in (3, 5, 6)]
        print(kind, entries, "subtotal", sum(entries))
    print("Distinct normalized selectors in the envelope:", sum(counts.values()))
