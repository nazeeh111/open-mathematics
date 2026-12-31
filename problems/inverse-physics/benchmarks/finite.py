"""Independent exhaustive consistency checks and exact end-to-end examples."""

import json
import random
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import inf
from pathlib import Path

from inverse_physics import Box, Experiment, Instrument
from inverse_physics.certified import separation_lab
from inverse_physics.networks import chain, star_triangle

ROOT = Path(__file__).resolve().parents[1]


def subsets(s):
    return [frozenset(h) for n in range(1, len(s) + 1) for h in combinations(s, n)]


def exhaustive(spec):
    """Oracle enumerates every possible common group and every complete fixed menu.

    No endpoint masks, maximal-face pruning, obstruction enumeration or greedy
    steps from the implementation appear here.
    """
    keys = tuple(spec["reports"])
    reports = {x: set(r) for x, r in spec["reports"].items()}
    exp = spec["experiments"]
    feasible, stop = {}, set()
    for s in subsets(keys):
        if set.intersection(*(reports[x] for x in s)):
            stop.add(s)
            continue
        hit = set()
        for j, test in enumerate(exp):
            boxes = [test["boxes"][x] for x in s]
            for axis in range(len(boxes[0][0])):
                lower = max(F(b[0][axis]) for b in boxes)
                upper = min(F(b[1][axis]) for b in boxes)
                if lower > upper:
                    hit.add(j)
                    break
        feasible[s] = hit
    costs = [F(t["cost"]) for t in exp]
    fixed = min(
        (
            sum(costs[j] for j in e)
            for e in [frozenset()] + subsets(range(len(exp)))
            if all(e.intersection(hits) for hits in feasible.values())
        ),
        default=inf,
    )

    @lru_cache(None)
    def solve(s):
        if s in stop:
            return 0
        return min(
            (
                costs[j] + max(solve(g) for g in subsets(s) if g in stop or j not in feasible[g])
                for j in feasible[s]
            ),
            default=inf,
        )

    return fixed, solve(frozenset(keys))


def trial(rng):
    reports = {
        f"w{i}": rng.sample(["a", "b", "c", "d"], rng.randint(1, 3))
        for i in range(rng.randint(2, 6))
    }
    menu = []
    for i in range(rng.randint(1, 5)):
        dim = rng.randint(1, 3)
        boxes = {
            w: Box.around(
                [rng.randint(-3, 3) for _ in range(dim)],
                [F(rng.randint(0, 5), 2) for _ in range(dim)],
            )
            for w in reports
        }
        menu.append(Experiment(str(i), F(rng.randint(1, 8), 3), boxes))
    return Instrument(reports, menu)


def run(samples=200):
    rng = random.Random(9551)
    summary = dict(random_seed=9551, samples=samples, impossible=0, feasible=0, adaptive_saves=0)
    for _ in range(samples):
        lab = trial(rng)
        a, b = exhaustive(lab.encode())
        assert lab.fixed().cost == a and lab.adaptive().cost == b and b <= a
        assert lab.encode() == Instrument.from_dict(lab.encode()).encode()
        summary["impossible" if a == inf else "feasible"] += 1
        summary["adaptive_saves"] += int(b < a)
    chains = []
    for n in range(2, 11):
        lab = chain(n, weak=n + 1)
        assert lab.adaptive().cost == (n - 1).bit_length() and lab.fixed().cost == n - 1
        for j in range(1, n + 1):
            state = lab.full
            while not lab.accepted(state):
                name = lab.adaptive(state).tests[0]
                pred = lab.predict(name, state)[f"edge{j}"]
                state = lab.observe(name, pred.hi, state)
            assert lab.accepted(state) == [f"edge{j}"]
        chains.append([n, int(lab.adaptive().cost), int(lab.fixed().cost)])
    summary["resistors_n_adaptive_fixed"] = chains
    lab = star_triangle()
    assert lab.cheapest_pair("star", "triangle")["name"] == "Laplace-1"
    summary["star_triangle"] = lab.cheapest_pair("star", "triangle")
    lab, detail = separation_lab()
    for k, v in detail.items():
        if k == "mixed":
            assert v["gap_lo"] > v["twice_noise"]
        else:
            assert v["gap_hi"] < v["twice_noise"]
    for m in [4, 6, 7]:
        _, other = separation_lab(m)
        for k, v in detail.items():
            assert abs(v["two_mid"] - other[k]["two_mid"]) <= v["two_error"] + other[k]["two_error"]
    assert lab.adaptive().tests == ("mixed",)
    summary["continuum_certificate"] = {
        k: {s: float(t) if isinstance(t, F) else t for s, t in v.items()} for k, v in detail.items()
    }
    summary["certified_menu"] = lab.adaptive().encode()
    return summary, lab


if __name__ == "__main__":
    result, lab = run()
    (ROOT / "benchmarks" / "finite.json").write_text(json.dumps(result, indent=2) + "\n")
    (ROOT / "examples" / "disks.json").write_text(json.dumps(lab.encode(), indent=2) + "\n")
    print(
        result["samples"], result["impossible"], result["adaptive_saves"], result["certified_menu"]
    )
