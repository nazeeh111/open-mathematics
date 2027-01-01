"""Explicit forward and backward joins, including nested and simultaneous scans."""

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from collections import Counter
from random import Random

from join_channels import join, runs

rng = Random(385102)
stats = Counter()


def shuffle(A, B):
    A = list(A)
    B = list(B)
    ans = []
    while A or B:
        k = int(not A or B and rng.randrange(2)) if A and B else int(not A)
        ans.append((k, (A, B)[k].pop()))
    return tuple(ans)


def endpoint(AR, BR, a, b, s):
    A = AR[:]
    B = BR[:]
    for _ in range(s):
        v, w = rng.choice([(A, b), (B, a)])
        j = rng.randint(0, len(v))
        v[j:j] = [rng.randrange(w)] * w
    return shuffle(A, B)


def example(a, b, left, right, full):
    r1 = sum(runs(left))
    r2 = sum(runs(right))
    for x in range(a * b):
        R = x + (r1 + r2 + 1) * a * b
        join(left, right, a, b, x, R, stats, full)
        stats["tight allocated width"] += 1


def randomcase(a, b, cap, i):
    X = [rng.randrange(b) for _ in range(rng.randrange(8))]
    Y = [rng.randrange(a) for _ in range(rng.randrange(8))]
    s = rng.randrange(cap + 1)
    left = endpoint(X, Y, a, b, s)
    right = endpoint(X, Y, a, b, s)
    P = a * b
    L = rng.randrange(P)
    span = (sum(runs(left)) + sum(runs(right)) + 1) * P
    if i % 2:
        span += rng.randrange(2 * P)
    else:
        stats["tight allocated width"] += 1
    join(left, right, a, b, L, L + span, stats, i < 15)


if __name__ == "__main__":
    example(
        2,
        3,
        ((0, 1), (1, 1), (0, 2), (0, 2), (1, 1), (0, 2), (0, 1), (0, 1)),
        ((1, 0),) * 6,
        True,
    )
    example(3, 4, ((0, 0),) * 4 + ((1, 0),) * 3, ((0, 2),) * 8, True)
    example(3, 5, ((1, 0),) * 3 + ((0, 0),) * 5, ((0, 0),) * 5 + ((1, 0),) * 3, True)
    example(1, 4, ((0, 0),) * 4, ((1, 0),), True)
    for a, b in [(1, 2), (1, 5), (2, 3), (3, 4), (4, 5), (5, 7), (5, 8)]:
        for i in range(220):
            randomcase(a, b, 5, i)
    print(dict(stats))
    print("PASS")
