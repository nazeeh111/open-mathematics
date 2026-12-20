"""Fresh prefix checks for both orders of all 303 nonregular balanced pairs.

The input directory must contain the local binaries from replay.py --stage build.
These controls replay the positive prefixes. The exhaustion of other prefixes
belongs to the completed searches described in reproduction.md.
"""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess

from receipt_check import J, REG, exact, factor, gcd, mul, reverse
from vector_run import collect

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def prefixes():
    target = defaultdict(set)
    rows = set()
    for line in (HERE / "certified/signs.tsv").read_text().splitlines():
        tag, s, t, kind = line.split()
        a, b, u = map(int, tag)
        if a + b != 4:
            continue
        assert u == 2 and max(a, b) in (3, 4)
        s, t = int(s, 16), int(t, 16)
        assert s not in REG.values() and t not in REG.values()
        assert s ^ reverse(s) == t ^ reverse(t) == J and s & t & 1
        p = factor(a, b, u)
        q = exact(J, p)
        h, k = exact(s, p), exact(t, q)
        assert gcd(s, J) == p and mul(h, k) == s & t
        assert (s, t) not in rows
        rows.add((s, t))
        sw, branch = int(a < b), max(a, b)
        width = 34 if branch == 3 else 32
        first, second = ((x >> 1) % (1 << 40) for x in (h, t))
        target[tag, sw, branch, "primary", first % (1 << width)].add((first, h, k))
        target[tag, sw, branch, "opposite", second % (1 << 33)].add((second, k, h))
    assert len(rows) == 303
    return target


def main(work):
    info = json.loads((work / "build.json").read_bytes())

    def check():
        for path in ("quarter.cpp", "split.cpp", "vector.cpp", "transpose.cpp"):
            assert (
                sha256((HERE / path).read_bytes()).hexdigest() == info["inputs"][path]
            )
        for exe in ("mixed", "fourth", "opposite"):
            assert (
                sha256((work / "bin" / exe).read_bytes()).hexdigest()
                == info["binaries"][exe]
            )

    check()
    selected = prefixes()
    counts = Counter()
    for key, expected in sorted(selected.items()):
        tag, sw, a, side, pos = key
        if side == "primary":
            name = "mixed" if a == 3 else "fourth"
            cmd = [sw, a, pos, pos + 1, 1]
        else:
            name = "opposite"
            cmd = [a, sw, pos, pos + 1, 1]
        cp = subprocess.run(
            [work / "bin" / name, *map(str, cmd)], capture_output=True, check=True
        )
        actual = [
            (int(i), int(h, 16), int(k, 16))
            for i, h, k in (row.split() for row in cp.stdout.splitlines())
        ]
        assert len(actual) == len(set(actual))
        if side == "primary":
            width = 34 if a == 3 else 32
            q = factor(4 - int(tag[0]), 4 - int(tag[1]), 1)
            collect(cp.stdout, cp.stderr, sw, a, width, pos, pos + 1)
            actual = [row for row in actual if mul(row[2], q) not in REG.values()]
        else:
            stats = list(map(int, cp.stderr.split()))
            assert stats[:6] == [a, sw, 33, pos, pos + 1, 1 << 7]
            assert stats[9] == len(actual)
        assert set(actual) == expected, key
        counts[tag, side, "prefix"] += 1
        counts[tag, side, "output"] += len(actual)
    check()
    for side in ("primary", "opposite"):
        total = 0
        for tag in ("042", "132", "312", "402"):
            n = counts[tag, side, "output"]
            assert n > 0
            print(side, tag, "prefixes", counts[tag, side, "prefix"], "outputs", n)
            total += n
        assert total == 303


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    main(parser.parse_args().work.resolve())
