"""Exact maximum over all central permutations at m=16 (see splice-search.md)."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from splice import prefix_counts


def whole_pairs(mask):
    return sum(3 << (2 * i) for i in range(8) if mask >> i & 1)


def subset_transform(values, sign):
    values = values.copy()
    for i in range(8):
        for mask in range(256):
            if mask >> i & 1:
                values[mask] += sign * values[mask ^ (1 << i)]
    return values


def main():
    f = prefix_counts(16)
    g = [f[whole_pairs(mask)] ** 2 for mask in range(256)]
    assert all(f[s] ** 2 == g[sum(1 << i for i in range(8)
                                   if s >> (2 * i) & 3 == 3)] for s in range(65536))
    h = subset_transform(g, -1)
    assert min(h) >= 0 and subset_transform(h, 1) == g

    # Multiply each h[X] by 4^(8-|X|); then the product carries an
    # overall extra factor 4^8 relative to the number of choices for S.
    weights = [v << (16 - 2 * x.bit_count()) for x, v in enumerate(h)]
    totals = subset_transform(weights, 1)
    scores = Counter()
    for perm in permutations(range(8)):
        image = [0]
        for j in perm:
            image += [x | (1 << j) for x in image]
        score, remainder = divmod(sum(w * totals[255 ^ y] for w, y in zip(weights, image)),
                                  1 << 16)
        assert remainder == 0
        scores[score] += 1
    aligned = sum((v * f[65535 ^ s])**2 for s, v in enumerate(f))
    print("pair permutations", sum(scores.values()))
    print("distinct scores", len(scores))
    print("identity", aligned)
    print("maximum", max(scores))
    print("maximizing pair permutations", scores[max(scores)])


if __name__ == "__main__":
    main()
