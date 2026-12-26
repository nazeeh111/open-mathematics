"""Check every integer direction in the fixed calibration benchmark.

Only standard Python and the project integer checkers are imported.
The acceleration is optional. Simulation errors are checked by run.py.
"""

import argparse
import json
import sys
import tempfile
from fractions import Fraction
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "design"))
import accelerate
import certify

DIMS = (4, 7, 10)
TYPES = ("harmonic", "design")
BLOCKS = 32


def expected(dimensions, blocks):
    for m in dimensions:
        for kind in TYPES:
            yield m, kind, 0, 0
            for j in (1, 2):
                for b in range(blocks):
                    yield m, kind, j, b
        for b in range(blocks):
            yield m, "gaussian", -1, b


def read(path, dimensions=DIMS, blocks=BLOCKS):
    needed = set(expected(dimensions, blocks))
    data = {}
    for line in path.read_text().splitlines():
        d = json.loads(line)
        key = tuple(d[k] for k in ("m", "kind", "exponent", "block"))
        if tuple(map(type, key)) != (int, str, int, int) or key not in needed:
            raise ValueError("duplicate or invalid record")
        needed.remove(key)
        c = d["certificate"]
        _, m, _, lo, hi, den = certify.check_format(c)
        certify.require(
            m == key[0] and (hi - lo) * 10**12 <= den, "wrong size or imprecise bracket"
        )
        data[key] = c
    certify.require(not needed, "missing records")
    return data


def middle(values):
    a = sorted(values)
    return (a[(len(a) - 1) // 2] + a[len(a) // 2]) / 2


def summaries(data):
    for m, kind, j in sorted({key[:3] for key in data}):
        records = [c for key, c in data.items() if key[:3] == (m, kind, j)]
        lo, hi = [
            middle([Fraction(r[k], r["den"]) for r in records]) for k in ("lo", "hi")
        ]
        yield m, kind, j, len(records), lo, hi


def run(data, binary):
    total = 0
    for i, (key, record) in enumerate(data.items(), 1):
        if binary is None:
            certify.verify(record)
        else:
            accelerate.verify(record, binary)
        m = key[0]
        total += comb(2 * m - 1, m)
        if i % 32 == 0:
            print("verified", i, "records", flush=True)
    for m, kind, j, count, lo, hi in summaries(data):
        print(m, kind, j, count, lo, "< median <=", hi, flush=True)
    print("total", len(data), "records", total, "bases")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--input", type=Path, default=HERE / "frames.jsonl")
    p.add_argument(
        "--python-only", action="store_true", help="fraction-free recursion, slower"
    )
    p.add_argument(
        "--sanitize", action="store_true", help="compile with undefined-behavior checks"
    )
    a = p.parse_args()
    data = read(a.input)
    with tempfile.TemporaryDirectory() as temp:
        exe = None if a.python_only else accelerate.build(temp, sanitize=a.sanitize)
        run(data, exe)


if __name__ == "__main__":
    main()
