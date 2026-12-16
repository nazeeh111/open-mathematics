"""Square-weight symmetric rows obtained from the two smaller factors."""
import csv
from collections import defaultdict
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def conv(x, y):
    c = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            c[i+j] += a*b
    return c


def code(x, reverse, alternate):
    if reverse:
        x = x[::-1]
    return "".join("0+-"[t*x[0]*(-1 if alternate and (i & 1) else 1)]
                   for i, t in enumerate(x))


def canonical(x, y):
    return min(tuple(sorted((code(x, a, c), code(y, b, c))))
               for a, b, c in product((0, 1), repeat=3))


def lags(x, y):
    return [sum(a*b for row in (x, y) for a, b in zip(row, row[k:]))
            for k in range(len(x))]


def squares():
    with (ROOT / "pairs.tsv").open() as f:
        records = list(csv.DictReader(f, delimiter="\t"))
    good = defaultdict(set)
    seen = set()
    for i, row in enumerate(records, 1):
        w = int(row["weight"])
        if w not in (8, 10, 16):
            continue
        m = w//2
        x, y = ([{"0": 0, "+": 1, "-": -1}[u] for u in row[c]]
                for c in ("row1", "row2"))
        assert lags(x, y) == [w]+[0]*(len(x)-1)
        if sum(t*t for t in x) != m:
            continue
        seen.add(i)
        for a, b in product((x, x[::-1]), (y, y[::-1])):
            f = conv(a, a[::-1])
            f[len(a)-1] -= m
            g = conv(a, b)
            if max(map(abs, f+g)) <= 1:
                assert f == f[::-1]
                assert lags(f, g) == [m*m]+[0]*(len(f)-1)
                good[i].add(canonical(f, g))
    for i in sorted(good):
        for x, y in sorted(good[i]):
            print(i, len(x), x, y)
    print("equal sizes", sorted(seen))
    return good


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("rerun without -O")
    result = squares()
    from channels import orientations, triples
    checked = 0
    for x, y in sorted(result[10]):
        assert sorted(sum(c != "0" for c in z) for z in (x, y)) == [8, 17]
        for _, a, b in orientations(x, y):
            sizes, cycles = triples(a, b)
            assert sizes == [[54, 0]] and not cycles
            checked += 1
    print("orientations at weight 25 excluded on two channels", checked)
    assert {i: len(v) for i, v in result.items()} == {2: 1, 10: 2}
