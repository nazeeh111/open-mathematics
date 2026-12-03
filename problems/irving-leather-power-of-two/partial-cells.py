"""Condition a side score on a single opposite coefficient three or four."""

from functools import cache
from itertools import permutations
from pathlib import Path
import runpy
import subprocess
import sys

here = Path(__file__).resolve().parent
balanced = runpy.run_path(str(here / "balanced-four.py"))
cross = balanced["cross"]
sparse = balanced["sparse"]
refined = runpy.run_path(str(here / "refined-four.py"))
refined["condition"].__globals__["frontier_path"] = here / "six-cost-grid.txt"
pairs = sparse["PAIR_MASKS"]


def check_masks():
    local = runpy.run_path(str(here / "paired-resources.py"))["local_histories"]()
    for count, expected in ((3, 2), (4, 4)):
        masks = {
            ((v & 0x5555) << 1) | ((v & 0xAAAA) >> 1)
            for v, value in local
            if value == count
        }
        minimal = [v for v in masks if not any(u != v and (u & v) == u for u in masks)]
        assert len(minimal) == expected
        for v in minimal:
            allowed = set()
            for p in (0, 1):
                for whole in range(2):
                    edges = {
                        (m, w)
                        for m in range(4)
                        for w in range(4)
                        if m // 2 != w // 2
                        and ((count == 4 and m // 2 == whole) or (m ^ w) & 1 == p)
                    }
                    allowed.add(sum(1 << (4 * m + w) for m, w in edges))
            assert v in allowed
        print("opposite coefficient, minimal masks:", count, len(minimal), flush=True)


@cache
def orbit(v, target):
    result = set()
    for pi in permutations(range(4)):
        mapped = [
            pairs.index(sum(1 << pi[j] for j in range(4) if p >> j & 1)) for p in pairs
        ]
        result.add((tuple(v[j] for j in mapped), mapped.index(target)))
    return result


@cache
def originals():
    return [
        (raw, counts, cost) for raw, counts, cost, pat in cross["build"]() if pat == 0
    ]


class Side(dict):
    def __init__(self, old, partial):
        super().__init__(old)
        self.partial = partial

    def for_pair(self, own, opposite, default):
        result = default
        for target, coefficient in enumerate(opposite):
            if coefficient in (3, 4):
                result = min(
                    result, self.partial.get((own, target, coefficient), result)
                )
        return result


def condition(f, rows):
    old = refined["condition"](f, rows)
    if f > 4:
        return old
    limit = 48 - 8 * f
    cases = [item for item in originals() if item[2] <= limit]
    row_data = "\n".join(" ".join(map(str, r)) for r in rows) + "\n"
    raw_data = "\n".join(" ".join(map(str, raw)) for raw, _, _ in cases)
    triple = min(38, sparse["initial_bound"](6, max(0, 24 - 4 * f)))
    data = row_data + raw_data
    output = subprocess.run(
        [
            here / "partial-cells-joint.local",
            str(limit),
            str(triple),
            here / "six-exact.txt",
            here / "six-cost-grid.txt",
            here / "partial-cells-six3.txt",
            here / "partial-cells-six4.txt",
        ],
        input=data,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.splitlines()
    lines = iter(output)
    partial = [{} for _ in range(limit + 1)]
    for raw, counts, cost in cases:
        for line in lines:
            if line == "E":
                break
            target, coefficient, *values = map(int, line.split())
            assert len(values) == limit - cost + 1
            images = orbit(counts, target)
            for c, x in enumerate(values):
                if x < 0:
                    continue
                table = partial[cost + c]
                for v, t in images:
                    key = v, t, coefficient
                    table[key] = max(table.get(key, -1), x)
    assert next(lines, None) is None
    print("single-cell summaries at missing level", f, ":", len(cases), flush=True)
    return [Side(a, b) for a, b in zip(old, partial, strict=True)]


if __name__ == "__main__":
    check_masks()
    balanced["run"](condition)
