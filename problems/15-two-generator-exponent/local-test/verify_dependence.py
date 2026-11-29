"""Verify dependence.tsv by counting directed edges modulo four. Python 3."""

import csv
from pathlib import Path

FIELD = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
IDENTITY = 65


def entries(m):
    return tuple(m // (4**i) % 4 for i in range(4))


def multiply(a, b):
    left = entries(a)
    right = entries(b)
    result = 0
    for i in range(2):
        for j in range(2):
            x = FIELD[left[2 * i]][right[j]] ^ FIELD[left[2 * i + 1]][right[2 + j]]
            result += x * 4 ** (2 * i + j)
    return result


def determinant(m):
    a, b, c, d = entries(m)
    return FIELD[a][d] ^ FIELD[b][c]


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    stabilizer = {IDENTITY}
    power = 22
    while power not in stabilizer:
        stabilizer.add(power)
        power = multiply(power, 22)
    assert len(stabilizer) == 5 and power == IDENTITY
    sl = [x for x in range(256) if determinant(x) == 1]
    assert len(sl) == 60
    product = {k: [multiply(k, m) for m in range(256)] for k in sl}
    reps = [min(product[k][h] for k in stabilizer) for h in sl]
    coset = {h: sorted(set(reps)).index(r) for h, r in zip(sl, reps)}
    matrices = sorted(set(reps))
    assert len(matrices) == 12
    generators = ((IDENTITY, IDENTITY), (0, 69), (0, 22))
    moves = []
    for linear_class, h in enumerate(matrices):
        for v in range(256):
            transition = []
            for a, l in generators:
                li = next(m for m in sl if product[m][l] == IDENTITY)
                transition.append(coset[product[h][l]] * 256 + product[li][v ^ a])
            moves.append(transition)
    counts = [0] * (3 * len(moves))
    good = bad = good_coeff = 0
    with Path(__file__).with_name("dependence.tsv").open() as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            coeff = int(row["coefficient"])
            linear, base = int(row["linear"]), int(row["base"])
            assert 1 <= coeff <= 3 and 0 <= base <= 255 and linear in sl
            start = coset[linear] * 256 + base
            word = [int(s) for s in row["word"]]
            a, h = 0, IDENTITY
            for j in word:
                assert 0 <= j <= 2
                b, l = generators[j]
                a, h = a ^ product[h][b], product[h][l]
            a2, h2 = a ^ product[h][a], product[h][h]
            assert a2 ^ product[h2][a2] == 0 and product[h2][h2] == IDENTITY
            if (a, h) == (IDENTITY, IDENTITY):
                assert word == [0]
                good += 1
                good_coeff += coeff
            else:
                assert h != IDENTITY or determinant(a) == 0
                bad += 1
            x = start
            for _ in range(4):
                for j in word:
                    counts[3 * x + j] += coeff
                    x = moves[x][j]
            assert x == start
    assert good_coeff % 2 == 1
    assert all(n % 4 == 0 for n in counts)
    print(
        f"{good} target terms with coefficient sum {good_coeff} (odd); {bad} forbidden terms."
    )
    print(f"All {len(counts)} directed-edge coefficients vanish modulo four.")


if __name__ == "__main__":
    main()
