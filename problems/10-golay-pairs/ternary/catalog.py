"""Reconcile both arbitrary-span traversals and sign every support from scratch.

Usage with Python 3.10+ and assertions enabled
    python3 -B catalog.py
    python3 -B catalog.py --rerun      # additionally build and rerun both searches
"""
import argparse
import os
import subprocess
from collections import defaultdict
from itertools import product
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
RECORDS = ROOT / "records"
WEIGHTS = (4, 5, 8, 9, 10, 13, 16, 17)


def rerun():
    with TemporaryDirectory() as tmp:
        for program in ("first", "second"):
            exe = Path(tmp) / program
            for even in (False, True):
                flags = ["-DUNALIGNED"] if even else []
                subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                                *flags, ROOT / (program + ".cpp"), "-o", exe],
                               check=True)
                for w in WEIGHTS:
                    if (w % 2 == 0) != even:
                        continue
                    record = RECORDS / f"{program}-{w}.txt"
                    print("checking", record.name, flush=True)
                    output = subprocess.check_output([exe, str(w)])
                    assert output == record.read_bytes(), record


def read(program, w):
    lines = (RECORDS / f"{program}-{w}.txt").read_text().splitlines()
    found = set()
    for line in lines:
        if line.startswith("hit "):
            x, y = (tuple(map(int, s.split())) for s in line[4:].split(" / "))
            assert len(x) + len(y) == w and x[0] == y[0] == 0
            assert x[-1] == y[-1] and gcd(*x, *y) == 1 and x < y
            for row in x, y:
                assert tuple(sorted(set(row))) == row
                assert row <= tuple(row[-1]-u for u in reversed(row))
            assert (x, y) not in found
            found.add((x, y))
    summary = lines[-1].split()
    assert summary[:2] == [("end" if program == "first" else "done"), str(w)]
    assert int(summary[summary.index("records")+1]) == len(found)
    last = list(map(int, lines[-2].split()[1:]))
    assert last[0] == w and last[-1] >= len(found)
    return found, last[-3]


def rows(sites):
    """Positive left endpoint. Return each row and its nonwrapping lag vector."""
    for signs in product((1, -1), repeat=len(sites)-1):
        row = [0]*(sites[-1]+1)
        for i, sign in zip(sites, (1,) + signs):
            row[i] = sign
        yield tuple(row), tuple(sum(x*y for x, y in zip(row, row[k:]))
                                for k in range(1, len(row)))


def code(row, reverse, alternate):
    if reverse:
        row = row[::-1]
    return "".join("0+-"[u * row[0] * (-1 if alternate and (i & 1) else 1)]
                   for i, u in enumerate(row))


def orbit(x, y):
    return min(tuple(sorted((code(x, a, t), code(y, b, t))))
               for a, b, t in product(range(2), repeat=3))


def signings(x, y):
    table = defaultdict(list)
    for u, lags in rows(x):
        table[lags].append(u)
    for v, lags in rows(y):
        for u in table[tuple(-c for c in lags)]:
            yield orbit(u, v)


def catalog():
    result = []
    for w in WEIGHTS:
        shapes, a = read("first", w)
        other, b = read("second", w)
        assert shapes == other
        block = []
        for x, y in sorted(shapes):
            pairs = list(signings(x, y))
            assert len(set(pairs)) == 1
            u, v = pairs[0]
            block.append((w, len(u), u, v, len(pairs)))
        assert len(set(block)) == len(shapes)
        result.extend(sorted(block))
        print(w, a, b, len(shapes), sum(item[-1] for item in block),
              max((item[1] for item in block), default=0))
    return result


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("rerun without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rerun", action="store_true")
    if parser.parse_args().rerun:
        rerun()
    print("weight nodes(first) nodes(second) supports signings max_length")
    data = catalog()
    body = "weight\tlength\trow1\trow2\tpositive_endpoint_signings\n"
    body += "".join("\t".join(map(str, r)) + "\n" for r in data)
    assert body == (ROOT / "pairs.tsv").read_text()
    print("verified", len(data), "classes of weights at least four")
