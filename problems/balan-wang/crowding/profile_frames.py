"""Exact square-block and three-dimensional projection tests for Parseval frames.

Read integer row directions. First make the rows unit, then whiten columns.
All proof computations use integers. Mask bits label rows starting from zero.
"""

import argparse
import json
from itertools import combinations
from math import comb, isqrt, prod
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def bits(mask):
    """Singleton submasks in increasing order."""
    while mask:
        i = mask & -mask
        yield i
        mask ^= i


def masks(n, k):
    return (sum(1 << i for i in pick) for pick in combinations(range(n), k))


def squared_minors(rows):
    """Return p[mask] for the Parseval row Gram, with denominator p[0]."""
    check(type(rows) is list and len(rows) >= 5 and len(rows) % 2, "critical row count")
    n = len(rows)
    m = (n + 1) // 2
    check(
        all(
            type(r) is list
            and len(r) == m
            and any(r)
            and all(type(z) is int for z in r)
            for r in rows
        ),
        "nonzero integer directions",
    )
    r2 = {1 << i: sum(x * x for x in row) for i, row in enumerate(rows)}
    common = prod(r2.values())
    prev = {0: 1}
    for k in range(1, m + 1):
        layer = {}
        for mask in masks(n, k):
            z = 0
            for i in bits(mask):
                z = rows[i.bit_length() - 1][k - 1] * prev[mask ^ i] - z
            layer[mask] = z
        prev = layer
    check(len(prev) == comb(n, m) and all(prev.values()), "not full spark")
    p = {
        mask: value**2 * (common // prod(r2[i] for i in bits(mask)))
        for mask, value in prev.items()
    }
    # Each larger summand occurs m-k times in the extension sum at size k.
    for k in range(m - 1, -1, -1):
        for mask in masks(n, k):
            total = sum(p[mask | i] for i in bits(((1 << n) - 1) ^ mask))
            p[mask], left = divmod(total, m - k)
            check(left == 0 and p[mask] > 0, "extension sum")
    return p


def characteristic(p, mask, den):
    """Scaled elementary symmetric functions of the block eigenvalues."""
    m = mask.bit_count()
    e = [0] * (m + 1)
    s = mask
    while s:
        e[s.bit_count()] += p[s]
        s = (s - 1) & mask
    e[0] = p[0]
    return [c * den ** (2 * i) for i, c in enumerate(e)]


def above(e, numerator):
    """All coefficients of det(t I + H - (numerator/den)^2 I) positive."""
    m = len(e) - 1
    shift = numerator**2
    for j in range(m, 0, -1):
        value = 0
        for i in range(j + 1):
            value = comb(m - i, j - i) * e[i] - shift * value
        if value <= 0:
            return False
    return True


def score(p, n, m, den):
    """Minimize the singular value. Use the inverse trace to skip easy tests."""

    def candidates():
        for mask in masks(n, m):
            yield mask, sum(p[mask ^ i] for i in bits(mask))

    best = None
    trace = 0
    for mask, num in candidates():
        if best is None or num * p[best] > trace * p[mask]:
            best, trace = mask, num
    coeffs = characteristic(p, best, den)

    def endpoint(e, cap):
        low = 0
        while cap - low > 1:
            v = (low + cap) // 2
            if above(e, v):
                low = v
            else:
                cap = v
        return cap

    high = endpoint(coeffs, den)
    witness = best
    skipped = 0
    for mask, num in candidates():
        if (high - 1) ** 2 * num < den**2 * p[mask]:
            skipped += 1
            continue
        e = characteristic(p, mask, den)
        if not above(e, high - 1):
            high = endpoint(e, high - 1)
            witness = mask
    check(high > 1, "increase --digits for a positive lower bound")
    check(not above(characteristic(p, witness, den), high), "upper witness")
    return {
        "lo": high - 1,
        "hi": high,
        "den": den,
        "witness": [i.bit_length() - 1 for i in bits(witness)],
        "blocks": comb(n, m),
        "trace_passes": skipped,
    }


def separated(adj, candidates):
    """Maximum independent set size, branching on one nonisolated vertex."""
    fixed = 0
    while candidates:
        i = candidates & -candidates
        candidates ^= i
        neighbors = candidates & adj[i]
        if neighbors:
            return fixed + max(
                separated(adj, candidates),
                1 + separated(adj, candidates ^ neighbors),
            )
        fixed += 1
    return fixed


def profile(p, n, m, den):
    """Weighted packing numbers at sine distance at least 1/sqrt(m)."""
    # Each weight is at least one and 1/sine <= 1/omega <= den.
    # Control absolute error even at large energies or packing sizes.
    scale = den * (den + m + 2) * 10**6
    hist = {}
    count = pairs = 0
    energy_low = energy_high = 0
    for g in masks(n, m - 3):
        left = ((1 << n) - 1) ^ g
        adjacency = {i: 0 for i in bits(left)}
        e = 0
        for i, j in combinations(adjacency, 2):
            top = p[g | i | j] * p[g]
            bottom = p[g | i] * p[g | j]
            check(0 < top <= bottom, "sine")
            if m * top < bottom:
                adjacency[i] |= j
                adjacency[j] |= i
            e += 2 * isqrt(scale**2 * bottom // top)
            pairs += 1
        k = separated(adjacency, left)
        w = isqrt(scale**2 * p[0] // p[g])
        count += 1
        weight, number = hist.get(k, (0, 0))
        hist[k] = weight + w, number + 1
        energy_low += w * e
        energy_high += (w + 1) * (e + (m + 2) * (m + 1))
    check(
        count == comb(n, m - 3) and pairs == count * comb(m + 2, 2),
        "projection count",
    )
    mass = sum(w for w, _ in hist.values())

    def bounds(a, b, d=1):
        return [
            den * a // ((mass + count) * d),
            -((-den * b) // (mass * d)),
        ]

    total = sum(w * k for k, (w, _) in hist.items())
    upper = sum((w + h) * k for k, (w, h) in hist.items())
    return {
        "projections": count,
        "unordered_pairs": pairs,
        "by_packing_size": {
            str(k): {"count": h, "probability": bounds(w, w + h)}
            for k, (w, h) in sorted(hist.items())
        },
        "mean_packing_size": bounds(total, upper),
        "mean_energy": bounds(energy_low, energy_high, m**2 * scale),
        "den": den,
    }


def analyze(rows, digits=12):
    check(type(digits) is int and digits > 0, "positive number of decimal places")
    p = squared_minors(rows)
    n = len(rows)
    m = (n + 1) // 2
    return {
        "format": "bw-parseval-profile-v1",
        "rows": rows,
        "omega": score(p, n, m, 10**digits),
        "angular": profile(p, n, m, 10**digits),
    }


def run(path, digits, save):
    obj = json.loads(path.read_text())
    check(obj.get("format") in ("integer-directions", "bw-direction-v1"), "directions")
    rec = analyze(obj["rows"], digits)
    raw = json.dumps(rec, indent=2) + "\n"
    if not save:
        print(raw, end="")
        return
    if save.exists():
        check(save.read_bytes() == raw.encode("utf-8"), "different existing record")
        print("Reproduced", save)
    else:
        with save.open("x", encoding="utf-8") as f:
            f.write(raw)
        print("Wrote", save)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path)
    parser.add_argument("--digits", type=int, default=12)
    parser.add_argument("--save", type=Path)
    run(**vars(parser.parse_args()))
