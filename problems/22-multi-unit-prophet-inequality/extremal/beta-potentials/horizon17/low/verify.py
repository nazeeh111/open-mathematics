"""Replay the strict comparisons from 17 to 18 draws for k=3,...,8."""

from collections import defaultdict
from fractions import Fraction as Q
from gzip import open as gzip_open
import json
from math import lcm
from pathlib import Path
from runpy import run_path


PROBLEM = Path(__file__).resolve().parents[4]
SEARCH = PROBLEM / "ordered-cuts" / "finite-search"
SHORT = 17
LONG = SHORT + 1
CAPACITIES = tuple(range(3, 9))
DISPLAY_SCALE = 10**10


def short_lower(record, search):
    capacity, unit = record["k"], record["scale"]
    return min(
        bound for bound, _, _ in search["primal_intervals"](
            capacity, record["n"], [Q(value, unit) for value in record["primal"]],
            [Q(q) for q in record["grid"]],
        )
    )


def long_upper(record, benchmark):
    capacity, unit = record["k"], record["scale"]
    layer_weights = defaultdict(int)
    for quantile, _, weight in record["dual"]:
        q = Q(quantile)
        assert 0 < q <= 1 and type(weight) is int and weight > 0
        layer_weights[q] += weight
    assert sum(layer_weights.values()) == unit

    layers = [
        (q, Q(layer_weights[q], unit) / benchmark(capacity, record["n"], q))
        for q in sorted(layer_weights)
    ]
    height = sum(width for _, width in layers)
    previous = Q(0)
    law = []
    for quantile, width in layers:
        law.append((quantile - previous, height))
        previous = quantile
        height -= width
    law.append((1 - previous, Q(0)))
    assert height == 0
    assert sum(mass for mass, _ in law) == 1
    assert all(mass >= 0 and reward >= 0 for mass, reward in law)

    # Use a common denominator at each Bellman layer to avoid repeated GCDs.
    mass_unit = lcm(*(mass.denominator for mass, _ in law))
    reward_unit = lcm(*(reward.denominator for _, reward in law))
    atoms = [(int(mass * mass_unit), int(reward * reward_unit))
             for mass, reward in law if mass]
    future_scale = 1
    values = [0] * (capacity + 1)
    for _ in range(record["n"]+1):
        prior = values
        values = [0] + [
            sum(mass * max(prior[j], reward * future_scale + prior[j - 1])
                for mass, reward in atoms)
            for j in range(1, capacity + 1)
        ]
        future_scale *= mass_unit
    online = Q(values[capacity], reward_unit * future_scale)
    prophet = sum(width * benchmark(capacity, record["n"]+1, q) for q, width in layers)
    assert prophet > 0
    return online / prophet


def decimal(value, upward=False):
    units, remainder = divmod(value.numerator * DISPLAY_SCALE, value.denominator)
    if upward and remainder:
        units += 1
    return f"{units // DISPLAY_SCALE}.{units % DISPLAY_SCALE:010d}"


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O).")
    search = run_path(str(SEARCH / "search.py"))
    with gzip_open(SEARCH / "triangle" / "certificates.json.gz", "rt") as stream:
        records = [record for record in json.load(stream)
                   if record["n"] == SHORT and record["k"] in CAPACITIES]
    records.sort(key=lambda record: record["k"])
    assert tuple(record["k"] for record in records) == CAPACITIES
    for record in records:
        lower = short_lower(record, search)
        upper = long_upper(record, search["benchmark"])
        gap = lower - upper
        assert gap > 0, record["k"]
        print(
            f"k={record['k']}: v17 >= {decimal(lower)}, "
            f"v18 <= {decimal(upper, upward=True)}, gap >= {decimal(gap)}"
        )


if __name__ == "__main__":
    main()
