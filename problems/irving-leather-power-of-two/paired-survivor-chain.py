"""Directional tables for a six opposite a chain of three on its complement."""

from pathlib import Path
from functools import cache
import json
import runpy
import subprocess

HERE = Path(__file__).resolve().parent


def chain_scores(rows):
    calc = runpy.run_path(str(HERE / "rank-survivors.py"))
    cross = calc["cross"]
    pairs = calc["pairs"]
    comp = calc["sparse"]["COMPLEMENT"]
    old = calc["admissible"]

    @cache
    def admissible(q, v):
        sig = old(q, v)
        if max(v) == 3:
            sig = tuple(s for s in sig if s[0][v.index(3)] == 0)
        return sig

    calc["score"].__wrapped__.__globals__["admissible"] = admissible
    calc["survivor_bound"].__wrapped__.__globals__["CAP"] = json.loads(
        (HERE / "survivor-caps.json").read_text()
    )
    cases = set()
    for raw, v, cost, pat in cross["build"]():
        if sum(v) not in (3, 6) or sum(v) != max(v):
            continue
        rich = v.index(max(v))
        other = comp[rich]
        if max(v) == 3:
            if cost == 7 and pat == 1 << other:
                cases.add((tuple(raw), v))
            continue
        if pat:
            continue
        assert cost == 8
        untouched = [m for m in range(8) if pairs[other] >> (m // 2) & 1]
        edges = {(m, j) for m in untouched for j in untouched if m // 2 != j // 2}
        assert len(edges) == 8
        for free in edges:
            row = list(raw)
            for m, j in edges - {free}:
                row[15 + m] &= ~(1 << j)
            cases.add((tuple(row), v))
    cases = sorted(cases)
    data = (
        "\n".join(" ".join(map(str, r)) for r in rows + [raw for raw, v in cases])
        + "\n"
    )
    out = subprocess.run(
        [
            HERE / "balanced-four-data.local",
            "38",
            HERE / "six-exact.txt",
            HERE / "six-cost-grid.txt",
        ],
        input=data,
        text=True,
        capture_output=True,
        check=True,
    ).stdout.splitlines()
    first = subprocess.run(
        [
            HERE / "missing-budget-first.local",
            "38",
            HERE / "six-exact.txt",
            HERE / "six-cost-grid.txt",
            "first",
        ],
        input=data,
        text=True,
        capture_output=True,
        check=True,
    ).stdout.splitlines()
    tables = {}
    for (raw, v), line, line2 in zip(cases, out, first, strict=True):
        vals = list(map(int, line.split()))
        sides = list(map(int, line2.split()))
        cost = raw[0]
        assert len(vals) == 3 * (49 - cost) and len(sides) == 49 - cost
        canonical = calc["base"]["canonical"](v)
        for d in range(cost, 41):
            c = d - cost
            other, live, z = vals[3 * c : 3 * c + 3]
            h = min(252, calc["joint"][d], other + min(live, 252, calc["joint"][c]))
            for q in (2, 3, 4):
                if d < 4 * q or d > 48 - 4 * (2 if q == 3 else 3):
                    continue
                value = min(sides[c], calc["score"](d, canonical, h, z, q))
                key = (max(v), q, d)
                tables[key] = max(tables.get(key, -1), value)
    print(
        "chain-specific raw rows",
        len(cases),
        "side score keys",
        len(tables),
        flush=True,
    )
    return tables
