"""Test the private-table optimizer against direct grammar evaluation."""
import gzip
import json
import sys
from fractions import Fraction
from functools import cache
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("enable assertions")

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "matching"))
from trees import LABELS, best

file = root / "marks" / "ingredients.json"
data = json.loads(file.read_bytes() if file.is_file() else gzip.decompress(file.with_suffix(".json.gz").read_bytes()))
aux = data["auxiliary"]
assert set(aux["atoms"]) == set(LABELS)
order = {k: i for i, k in enumerate(LABELS)}
original = {c: sum(len(data["factors"][i]) for i in ix) for c, ix in aux["atoms"].items()}
reflected = {k: original[j] for k, j in aux["flip"].items()}
rules = aux["binary"]


def combine(x, y, factor):
    row = dict(x)
    row["*"] = factor
    return {k: sum(row[i]*y[j] for i, j in pairs) for k, pairs in rules.items()}


def measure(expr, t):
    stream = iter(expr)

    def read():
        token = next(stream)
        if token in "ab":
            row = original if token == "a" else reflected
            return {k: Fraction(v)/t**5 for k, v in row.items()}
        assert token == "("
        row = combine(read(), read(), 1)
        assert next(stream) == ")"
        return row

    table = read()
    assert next(stream, None) is None
    return table


def test():
    objectives = [[int(k==j) for k in LABELS] for j in LABELS]
    objectives += [[(i*997+j*499+i*j) % 31 for i in range(11)] for j in range(8)]
    for t in (2, 4):
        @cache
        def enumerate_all(n):
            if n == 1:
                return original, reflected
            return tuple(combine(x, y, t**(5*l)) for l in range(1, n)
                         for x, y in product(enumerate_all(l), enumerate_all(n-l)))

        sizes = list(range(1, 6))
        assert sum(len(enumerate_all(n)) for n in sizes) == 550
        for q in objectives:
            def value(table):
                return sum(table[k]*q[i] for k, i in order.items())

            largest = Fraction(0)
            for m in sizes:
                got = max(value(w) for w in enumerate_all(m))
                largest = max(largest, Fraction(got, t**(5*m)))
                expr, price, count = best(Fraction(t), m, q)
                assert count == 2**(m-1)
                assert largest == price == value(measure(expr, Fraction(t)))
        print("rate", t, "objectives", len(objectives), "all trees through width five", 550)
    t = Fraction("3.258851873685")
    q = [1, 30, 2, 1, 32, 1, 2, 4, 6, 3, 1]
    expr, price, count = best(t, 15, q)
    row = measure(expr, t)
    assert price == sum(row[k]*q[i] for k, i in order.items())
    print("rate", t, "exact test", count, expr)


if __name__ == "__main__":
    test()
