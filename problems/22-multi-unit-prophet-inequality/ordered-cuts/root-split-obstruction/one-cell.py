"""Reconstruct six separately calibrated branch extensions with one shared error."""
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
CUTS = HERE.parent


def atom(word, layer, shared):
    assert len(word) == 9 and word.count("1") == 2 and set(word) == {"0", "1"}
    assert isinstance(layer, int) and 0 < layer <= 10000
    q = Q(layer, 10000)
    a = b = rejections = 0
    column = {}
    for time, bit in enumerate(word):
        select = int(bit)
        a += select
        b += 1 - select
        if a and b:
            branch = "both" if time == 8 or (a, b) == (1, shared) else word[-1]
            column[a, b, branch] = select - q
            rejections += 1 - select
    benchmark = sum(min(2, j) * comb(9, j) * q**j * (1-q)**(9-j) for j in range(10))
    return column, benchmark, (2 + rejections) * q


def solve(matrix):
    """Unique solution of a consistent full-column-rank augmented system."""
    rows = [row[:] for row in matrix]
    width = len(rows[0]) - 1
    for col in range(width):
        pivot = next(i for i in range(col, len(rows)) if rows[i][col])
        rows[pivot], rows[col] = rows[col], rows[pivot]
        scale = rows[col][col]
        rows[col] = [v / scale for v in rows[col]]
        for i in range(len(rows)):
            if i != col and rows[i][col]:
                scale = rows[i][col]
                rows[i] = [u - scale * v for u, v in zip(rows[i], rows[col])]
    return [rows[i][-1] for i in range(width)]


def certificate(shared, support):
    entries = [atom(word, layer, shared) for word, layer in support]
    keys = sorted(set().union(*(column for column, _, _ in entries)))
    rows = [[column.get(key, Q(0)) for column, _, _ in entries] + [Q(0)] for key in keys]
    rows.append([value for _, value, _ in entries] + [Q(1)])
    weights = solve(rows)
    assert all(w > 0 for w in weights)
    for row in rows:
        assert sum(x*w for x, w in zip(row[:-1], weights)) == row[-1]
    return sum(w * cost for w, (_, _, cost) in zip(weights, entries))


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    data = json.loads((HERE / "one-cell-supports.json").read_text())
    assert set(data) == set(map(str, range(1, 7)))
    beta = run_path(str(CUTS.parent / "extremal/beta-potentials/verify.py"))
    records = json.loads((CUTS / "deletion-coupling/uniform/certificates.json").read_text())
    potential, = [row["potential"] for row in records if (row["k"], row["n"]) == (2, 8)]
    assert (potential["k"], potential["m"]) == (2, 6)
    short_lower, _ = beta["bounds"](potential)
    assert short_lower > Q("0.87109")
    for shared in range(1, 7):
        objective = certificate(shared, data[str(shared)])
        assert objective < Q("0.87075")
        print(shared, beta["display"](objective, upward=True))


if __name__ == "__main__":
    main()
