"""Check the arithmetic and exercise the cyclic grouping in the paper.

The formula for all primes is proved in the article. Testing the finite
samples below does not serve as an induction step or as the general proof.
"""

import re
from itertools import combinations
from math import isqrt
from pathlib import Path


def require(test, description):
    if not test:
        raise ArithmeticError(description)


def interior(triple, p):
    """Use the absence of a containing semicircle."""
    return all(any(2 * ((b - a) % p) > p for b in triple) for a in triple)


def groups(y, p, d):
    y = sorted(y)
    k = 4 * d - 1
    require(len(set(y)) == len(y) == k, "letter count")
    gaps = [(y[(i + 2 * d - 1) % k] - y[i]) % p for i in range(k)]
    require(sum(gaps) == (2 * d - 1) * p, "mean closing gap")
    best = gaps.index(min(gaps))
    y = y[best:] + y[:best]
    # Put the start of the chosen long step at the one-based index 3d.
    origin = 1 - 3 * d
    y = y[origin:] + y[:origin]
    for j in range(d):
        polygon = y[j::d]
        require(len(polygon) == (3 if j == d - 1 else 4), "group size")
        require(
            all(
                2 * ((a - b) % p) < p
                for a, b in zip(polygon, polygon[-1:] + polygon[:-1])
            ),
            "gap",
        )
        require(any(interior(t, p) for t in combinations(polygon, 3)), (p, y, j))


def special():
    tex = (Path(__file__).resolve().parent.parent / "generic.tex").read_text()
    found = re.search(r"X=\\\{([0-9,]+)\\\}", tex)
    letters = list(map(int, found.group(1).split(",")))
    recorded = re.search(
        r"two-step gaps.*?\\\[\s*([0-9,]+)\s*\.", tex.replace(r"\ ", ""), re.DOTALL
    )
    table = list(map(int, recorded.group(1).split(",")))
    require(len(table) == 6, "printed gaps")
    for b in range(1, 13):
        y = sorted((b * a) % 13 for a in letters)
        require(all(0 <= a < 13 for a in letters), "residue")
        delta = max((y[(i + 2) % 7] - y[i]) % 13 for i in range(7))
        require(delta == table[min(b, 13 - b) - 1] <= 6, (b, "printed two-step test"))
        groups(y, 13, 2)
    rows = re.findall(r"([\d,]+)&\\\{([\d,]+)\\\}&\\\{([\d,]+)\\\}", tex)
    matches = re.findall(r"X=\\\{([0-9,]+)\\\}", tex)
    require(len(matches) == 2, "two small alphabets")
    alphabet = set(map(int, matches[1].split(",")))
    require(len(alphabet) == 8 and all(0 <= j < 17 for j in alphabet), "alphabet at 17")
    seen = []
    for freqs, first, second in rows:
        u, v = (set(map(int, z.split(","))) for z in (first, second))
        require(
            len(u) == len(v) == 3 and not u & v and u | v <= alphabet,
            "disjoint triples",
        )
        for j in map(int, freqs.split(",")):
            for b in (j, 17 - j):
                seen.append(b)
                require(
                    all(interior([b * i % 17 for i in w], 17) for w in (u, v)),
                    (b, u, v),
                )
    require(sorted(seen) == list(range(1, 17)), "table at 17")
    print("All 16 nonzero frequencies for the special alphabet at 17 passed.")
    print("All 12 nonzero frequencies for the special alphabet at 13 passed.")


def main():
    special()
    for p in (5, 7, 11):
        for b in range(1, p):
            images = [a * b % p for a in range(1, p // 2 + 1)]
            require(
                sorted(min(i, p - i) for i in images) == list(range(1, p // 2 + 1)),
                "signed permutation",
            )
    require(13**2 < 11 * 4**2 and 7**2 < 13 * 2**2 and 4**2 < 17, "strict costs")
    count = 0
    for p in range(7, 102, 2):
        if any(p % i == 0 for i in range(2, 1 + isqrt(p))):
            continue
        d = (p + 1) // 4
        require((4 * d - 1) ** 2 < p * d**2 or p in (7, 11, 13), "rank ratio")
        # Dilation permutes sets with the same number of missing residues.
        for holes in combinations(range(p), p - (4 * d - 1)):
            groups([i for i in range(p) if i not in holes], p, d)
            count += 1
    print(count, "cyclic configurations checked for primes 7 through 101.")
    print("All signed permutations and strict matrix bounds passed.")


if __name__ == "__main__":
    main()
