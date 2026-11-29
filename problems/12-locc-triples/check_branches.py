"""Exact branch checks for I⊗{I,X,Z}. Run with Python 3."""
from itertools import combinations


def bob_image(label, a):
    if label == "X":
        return a ^ 1, 1
    return a, -1 if label == "Z" and a % 2 else 1


def states(support):
    return [
        {(a, b): sign for a in support for b, sign in [bob_image(label, a)]}
        for label in ("I", "X", "Z")
    ]


def inner(v, w):
    return sum(value * w.get(key, 0) for key, value in v.items())


def check_split(parts, finish):
    assert sorted(a for part in parts for a in part) == list(range(4))
    for part in parts:
        branch = states(part)
        assert all(inner(v, v) == 2 for v in branch)  # input squared norm 4
        assert all(inner(v, w) == 0 for v, w in combinations(branch, 2))
        if finish:
            total = [0, 0, 0]
            for lo, hi in ((0, 3), (1, 2)):
                for sign in (1, -1):
                    alice = [
                        {a: v.get((a, lo), 0) + sign * v.get((a, hi), 0)
                         for a in part} for v in branch
                    ]
                    assert all(inner(v, w) == 0 for v, w in combinations(alice, 2))
                    for i, v in enumerate(alice):
                        total[i] += inner(v, v)
            assert total == [4, 4, 4]  # Bob vectors have squared norm 2
        else:
            fixed = part[0] // 2
            assert all(a // 2 == b // 2 == fixed for v in branch for a, b in v)
            reduced = [{(a % 2, b % 2): value for (a, b), value in v.items()}
                       for v in branch]
            assert reduced == states([0, 1])


if __name__ == "__main__":
    check_split(((0, 1), (2, 3)), finish=False)
    check_split(((0, 3), (1, 2)), finish=True)
    print("Verified both first measurements and all eight parity-protocol branches.")
