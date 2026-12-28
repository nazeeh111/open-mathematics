"""Prepare a weighted list of grid cliques, one row at a time.

The integer kernel vector is primitive. Every deletion is checked
against all edge marginals. Run python3 -BO compress.py to replay.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import factorial, gcd
from pathlib import Path

from uniform import require


def vector(word):
    """One column of edge incidences plus a coordinate for total mass."""
    out = {(): 1}
    for i, j in combinations(range(len(word)), 2):
        out[(i, j, word[i], word[j])] = 1
    return out


def eliminate(u, v, a, b):
    """Return a*u - b*v as a sparse integer dictionary."""
    w = {i: a*c for i, c in u.items()}
    for i, c in v.items():
        d = w.get(i, 0) - b*c
        if d:
            w[i] = d
        elif i in w:
            del w[i]
    return w


def primitive(u, v):
    g = gcd(*u.values(), *v.values())
    require(g > 0, "nonzero combination")
    if g == 1:
        return u, v
    return ({i: c//g for i, c in u.items()}, {i: c//g for i, c in v.items()})


def relation(columns):
    """Reduce until a column depends on the preceding independent ones."""
    basis = {}
    for j, col in enumerate(columns):
        u, v = col, {j: 1}
        while u:
            i = min(u)
            if i not in basis:
                basis[i] = u, v
                break
            y, z = basis[i]
            a, b = y[i], u[i]
            u, v = primitive(eliminate(u, y, a, b), eliminate(v, z, a, b))
        if not u:
            return v
    raise ValueError("expected more columns than coordinates")


def verify(weights, h):
    """Weights are positive integers with an implicit common divisor."""
    total = sum(weights.values())
    require(weights and min(weights.values()) > 0, "positive weights")
    marginals = Counter()
    rows = len(next(iter(weights)))
    for word, c in weights.items():
        require(len(word) == rows and all(0 <= a < h for a in word), "valid grid choices")
        for e in vector(word):
            marginals[e] += c
    require(marginals[()] == total and len(marginals) == rows*(rows-1)//2*h*h+1,
            "total and support")
    require(all(h*h*z == total for e, z in marginals.items() if e), "edge marginal")
    return total


def build(h):
    require(h >= 2, "need a pair of rows")
    weights = {pair: 1 for pair in product(range(h), repeat=2)}
    verify(weights, h)
    sizes = [len(weights)]
    count, largest, precision = 0, 0, (h*h).bit_length()
    for rows in range(3, h+1):
        weights = {word+(v,): c for word, c in weights.items() for v in range(h)}
        sizes.append(len(weights))
        m = rows*(rows-1)//2*h*h
        verify(weights, h)
        while len(weights) > m+1:
            names = list(weights)
            cols = [vector(t) for t in names[:m+2]]
            a = relation(cols)
            # Independently check the kernel vector in the original matrix.
            check = Counter()
            for j, c in a.items():
                for e in cols[j]:
                    check[e] += c
            require(all(z == 0 for z in check.values()) and min(a.values()) < 0 < max(a.values()),
                    "affine dependence")
            largest = max(largest, max(map(abs, a.values())))
            require(max(map(abs, a.values())) <= factorial(m+1), "determinant bound")
            t = min(Fraction(weights[names[j]], c) for j, c in a.items() if c > 0)
            change = [weights[w]*t.denominator - a.get(j, 0)*t.numerator
                      for j, w in enumerate(names)]
            require(min(change) == 0 and sum(change) == t.denominator*sum(weights.values()),
                    "at least one exact deletion")
            divisor = gcd(*change)
            weights = {w: z//divisor for w, z in zip(names, change) if z}
            precision = max(precision, verify(weights, h).bit_length())
            count += 1
        sizes.append(len(weights))
    return weights, dict(sizes=sizes, deletions=count, largest_coefficient=largest,
                         max_denominator_bits=precision)


def checks():
    result = {}
    for h in (2, 3, 4):
        weights, data = build(h)
        data["distinct_weights"] = len(set(weights.values()))
        data["weight_sum"] = verify(weights, h)
        require(len(weights) <= 1+h*h*h*(h-1)//2, "final support bound")
        result[str(h)] = data
    # Sanity test: removing even a small positive weight must be detected.
    damaged = dict(weights)
    w = min(damaged, key=damaged.get)
    del damaged[w]
    try:
        verify(damaged, h)
    except ValueError:
        pass
    else:
        raise ValueError("accepted a damaged distribution")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="save the checked values")
    args = parser.parse_args()
    text = json.dumps(checks(), sort_keys=True, indent=2) + "\n"
    path = Path(__file__).with_suffix(".json")
    if args.write:
        path.write_text(text, encoding="utf-8")
    require(text == path.read_text(encoding="utf-8"), "saved compression values")
    print(text, end="")


if __name__ == "__main__":
    main()
