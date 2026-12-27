"""Verify sharp interpolation for the trace example over F25."""

from itertools import product
from random import Random

from check_copies import ADD, MUL, K, rank


def power(x, d):
    a = 1
    for _ in range(d):
        a = MUL[a][x]
    return a


def test():
    # K uses a+bT with T^2=2, so tr(a+bT)=2a and ker tr has size five.
    trace = [ADD[x][power(x, 5)] for x in K]
    assert trace == [2 * (x % 5) % 5 for x in K]
    zero = {x for x in K if not trace[x]}
    assert len(zero) == 5
    values = list(product(K, repeat=2))
    rows = [[x, y, ADD[x][y], ADD[x][MUL[2][y]]] for x, y in values]
    # The four selected forms omit X+3Y and X+4Y.
    powers = [[power(x, d) for d in range(11)] for x in K]
    evals = [
        [MUL[powers[x][i]][powers[y][d - i]] for d in range(11) for i in range(d + 1)]
        for x, y in values
    ]
    rng = Random(20261227)
    for j in range(7):
        forbidden = [zero] * 4 if j == 0 else [set(rng.sample(K, 5)) for _ in range(4)]
        good = [
            i
            for i, r in enumerate(rows)
            if all(x not in f for x, f in zip(r, forbidden))
        ]
        assert rank([evals[i][:55] for i in good]) == 55
        high = rank([evals[i] for i in good])
        if j == 0:
            assert len(good) == 200
            for i in good:
                x, y = values[i]
                assert any(ADD[trace[x]][MUL[a][trace[y]]] == 0 for a in (3, 4))
            assert high == 65
        print(
            "F25",
            "trace" if not j else f"sample {j}",
            "solutions",
            len(good),
            "ranks through 9 and 10",
            55,
            high,
        )


if __name__ == "__main__":
    test()
