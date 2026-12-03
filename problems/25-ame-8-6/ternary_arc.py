"""Test all eight projective columns of a ternary dimension-three code."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def dot(a, b):
    return sum(x*y for x, y in zip(a, b)) % 3


def main():
    points = [p for p in product(range(3), repeat=3)
              if next((x for x in p if x), 0) == 1]
    entries = tuple(combinations_with_replacement(range(3), 2))
    results = Counter()
    for columns in combinations(points, 8):
        if any(sum(dot(p, h) == 0 for p in columns) > 3 for h in points):
            continue
        count = sum(all(sum(w*p[i]*p[j] for w, p in zip(weights, columns)) % 3 == 0
                        for i, j in entries)
                    for weights in product((1, -1), repeat=8))
        results[count] += 1
    assert results == {0: 117}
    print("117 spanning eight-point sets of distance five, no full-support weights")


if __name__ == "__main__":
    main()
