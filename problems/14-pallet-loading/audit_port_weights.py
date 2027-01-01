"""Physical checks for contractions and expansions of one-spare passages."""

if not __debug__:
    raise SystemExit("Enable assertions.")

from collections import Counter
from random import Random

from opposed_rows import check_columns
from single_spare import solve, word

from lift_hole_ports import _lift, _prefix, _spans


def exterior(row, weights):
    seen = [0, 0]
    out = []
    for letter in row:
        k = int(letter < 0)
        out.extend([letter] * weights[k][seen[k]])
        seen[k] += 1
    return tuple(out)


def reweight(a, b, A, B, X, Y, d, L, R, pieces, weights, stats):
    funcs = tuple(_prefix(k, v) for k, v in zip((b, a), weights))
    ranks = tuple(tuple(sum(v[:i]) for v, i in zip(weights, c)) for c in (X, Y))
    left, right = (exterior(word(A, B, s), weights) for s in (L, R))
    columns = []
    old = None
    changed = 0
    for p in pieces:
        row = tuple(c for c, n in _lift(p, funcs) for _ in range(n))
        columns.extend([row] * (p.hi - p.lo))
        if old is not None:
            changed += old != (p.label < 0)
        old = p.label < 0
    assert check_columns(a, b, d, left, right, *ranks, columns)
    stats["weighted passages"] += 1
    stats["comparisons at cuts"] += d + 1
    stats["zero duration"] += d == 0
    stats["both directions"] += changed >= 2
    stats["opposed"] += (X[0] - Y[0]) * (X[1] - Y[1]) < 0
    stats["positive repeated"] += any(max(v, default=0) > 1 for v in weights)
    stats["deleted"] += any(0 in v for v in weights)


def main():
    rng = Random(67123)
    stats = Counter()

    def trial(a, b, A, B, X, Y, d):
        order = solve(a, b, A, B, X, Y, d)
        if order is None:
            return
        s = _spans(a, b, A, B, X, Y, d, *order)
        assert s is not None
        for mode in range(3):
            weights = []
            for count, width in ((len(A), b), (len(B), a)):
                values = [int(mode == 0)] * count
                if count:
                    for _ in range(rng.randrange(width - sum(values))):
                        values[rng.randrange(count)] += 1
                weights.append(values)
            reweight(a, b, A, B, X, Y, d, *order, s, weights, stats)

    for _ in range(600):
        a, b = rng.choice(
            ((2, 3), (3, 4), (3, 5), (4, 5), (5, 7), (6, 7), (5, 8), (7, 9))
        )
        A = tuple(rng.randrange(b) for _ in range(rng.randrange(b)))
        B = tuple(rng.randrange(a) for _ in range(rng.randrange(a)))
        X, Y = [
            (rng.randrange(len(A) + 1), rng.randrange(len(B) + 1)) for k in range(2)
        ]
        trial(a, b, A, B, X, Y, rng.randrange(1, 9 * a * b))
        trial(a, b, A, B, X, X, 0)
    print(dict(stats))
    assert stats["opposed"] and stats["both directions"]
    print("PASS")


if __name__ == "__main__":
    main()
