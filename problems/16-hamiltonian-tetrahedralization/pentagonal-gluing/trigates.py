"""Triangular openings and cycles with independent pentagonal substitutions.

The seam checks use the weighted word classes from slots.py.
"""

from functools import cache
from itertools import product

from cycles import partners
from red import F, FLAGS, flags, frame
from tracks import (COLUMN, FULL, L, W, TRI, X, SIX, glue, minima,
                    multiply, pack, unpack)


def seam(*parts):
    """Split one common port into H and J. A spanning H--J path closes there."""
    return "01" in glue("HJ", *parts)


def cycle(parts):
    for p, (first, _) in enumerate(parts):
        for q, (second, _) in enumerate(parts[:p]):
            for c in first:
                if c not in second:
                    continue
                cut = list(parts)
                cut[p] = (first.replace(c, "H"), parts[p][1])
                cut[q] = (second.replace(c, "J"), parts[q][1])
                if seam(*cut):
                    return True
    return False


def balance(out, *parts):
    if len(out) == 4:
        assert glue(out, *parts) == FULL
    else:
        assert len(out) == 3
        assert glue(out, *parts) == TRI
        assert cycle(parts)


def family(words):
    """Endpoint policies '-' (none), '*' (optional), '+' (forced at a leaf)."""

    def columns(policy, leaf):
        return (0,) if policy == "-" else flags(policy == "+" and leaf)

    @cache
    def strip(weight, ends):
        return minima(frame(m, i, j) for m, n, a, b, _ in words if n >= weight
                      for i in columns(ends[0], a) for j in columns(ends[1], b))

    return strip


def elementary():
    # The old four-port rule, including both possible surviving triangles.
    for pins in ("ABxy", "xyAB"):
        balance("ABC", (pins, FULL), ("xyC", TRI))
    for i, j in product(X, repeat=2):
        balance("ABC", ("uaAx", i), ("abxyC", W), ("buyB", j))
        for k in X:
            balance("ABC", ("xyzwA", W), ("yuwh", i), ("uvhlB", L),
                    ("vrlf", j), ("rnfkC", L), ("nxkz", k))


def opposite_red():
    # The green edge is in the opening. Its opposite red site is replaced
    # and has two green neighbors. Its red-only type is R.
    for i, j, k in product(X, repeat=3):
        balance("pdE", ("pqAa", i), ("qvarB", W), ("vwrb", j), ("whbcC", W),
                ("hdcD", k), ("ABCDE", F))


def neighbor_red():
    # Both cells at the green edge were ordinary. The next red site is
    # replaced. Remove its first column and keep all four exposed ports.
    for j, k in product(X, repeat=2):
        balance("pqAa", ("qvarB", W), ("vwrb", j), ("whbcC", W),
                ("hdcD", k), ("pdE", TRI), ("ABCDE", F))
        for ell, y in product(X, (L, W)):
            balance("pqAa", ("qvarB", W), ("vwrb", j), ("whbcC", y),
                    ("hdce", k), ("duetD", W), ("uptE", ell), ("ABCDE", F))


def one(name, masks, out, pins, *fixed):
    desired = set(TRI) | {"cycle"} if len(out) == 3 else set(FULL)
    accept = {w: 0 for w in desired}
    for i, a in enumerate(SIX):
        parts = ((pins, (a,)), *fixed)
        for w in glue(out, *parts):
            accept[w] |= 1 << i
        if len(out) == 3 and cycle(parts):
            accept["cycle"] |= 1 << i
    for w, v in accept.items():
        assert all(m & v for m in masks), (name, w)
    print(name, len(masks), flush=True)


def two(name, left, right, out, x, y, *fixed):
    desired = set(TRI) | {"cycle"} if len(out) == 3 else set(FULL)
    accept = {w: [0] * 51 for w in desired}
    shared = [(str(x.index(c)), str(y.index(c))) for c in x if c in y]
    for i, a in enumerate(SIX):
        for j, b in enumerate(SIX):
            if any((u in a) != (v in b) for u, v in shared):
                continue
            parts = ((x, (a,)), (y, (b,)), *fixed)
            for w in glue(out, *parts):
                accept[w][i] |= 1 << j
            if len(out) == 3 and cycle(parts):
                accept["cycle"][i] |= 1 << j
    for w, row in accept.items():
        images = {partners(m, row) for m in left}
        assert all(t & n for n in right for t in images), (name, w)
    print(name, len(left), len(right), len(left) * len(right), flush=True)


def check(rows, pure):
    from slots import candidates
    strip = family(list(candidates(rows, pure)))
    elementary()
    opposite_red()
    neighbor_red()
    one("Opposite B", strip(3, "++"), "pqE", "pABqDC", ("ABCDE", F))
    one("Neighbor B", strip(3, "-+"), "pqAa", "qaBvDC",
        ("pvE", TRI), ("ABCDE", F))
    for k in FLAGS:
        one("Neighbor BR first", strip(3, "-*"), "pqAa", "qaBtvC",
            ("trvwD", W), ("rpwE", X[k]), ("ABCDE", F))
    one("Neighbor BR last", strip(3, "+*"), "rpwE", "pABqvC",
        ("qrvwD", W), ("ABCDE", F))
    two("Neighbor BB", strip(2, "-*"), strip(2, "-+"), "pqAa", "qaBtvr", "tvspED",
        ("rsC", TRI), ("ABCDE", F))
    two("Neighbor BB twice", strip(1, "-+"), strip(1, "++"), "pqAa", "qaBtsr",
        "tuvpED", ("srCvu", F), ("ABCDE", F))

    # A green sector opposite one blue site. A leaf forces end flags.
    one("One blue with leaf", strip(4, "++"), "ABC", "uvBxyC", ("uxvyA", L))
    one("One blue with positive sector", strip(4, "**"), "ABC", "uvBxyC", ("uxvyA", W))
    two("Two blue sites", strip(3, "--"), strip(3, "**"), "ABC", "xyAvzi", "vzjxyB",
        ("ijC", TRI))
    two("Two blue opposite a marked site", strip(2, "-+"), strip(2, "+*"), "ABC",
        "pqAuvs", "uwtpqB", ("vsCtw", F))
    print("All triangular openings serve every pair and admit a cycle.", flush=True)
