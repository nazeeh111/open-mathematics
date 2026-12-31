"""Certify a continuum interrogation with an independently enclosed input."""

import json
from fractions import Fraction as F
from pathlib import Path

from inverse_physics.certified import pair_interval
from inverse_physics.continuous import Region, invert, report


def run():
    a, p, h = F(1, 200), F(1, 2), F(1, 25)
    cells = [Region("one", (".45", ".55")), Region("two", (".45", ".55"), (".033", ".048"))]
    steps, obs = [], []
    for weights, error in [({1: 1}, F(1, 10**9)), ({2: 1}, F(1, 10**9))]:
        # Rational, printed measurements. A separate, higher-order tail bound
        # certifies that they could have been produced by the proposed truth.
        y = F("0.000050097") if 1 in weights else F("0.0000000809")
        center, rad, _ = pair_interval(weights, a, h, p, order=8)
        assert abs(center - y) + rad <= error
        obs.append((weights, y, error))
        # Revisit all measurements. Each cut must protect the whole continuum.
        cells, stats = invert(
            cells,
            a,
            obs,
            resolution=F(1, 2 * 10**6) if len(obs) == 1 else F(1, 5 * 10**7),
            order=5,
            max_boxes=140,
        )
        hull = report(cells)
        assert any(
            c.family == "two" and c.p[0] <= p <= c.p[1] and c.h[0] <= h <= c.h[1] for c in cells
        )
        steps.append(
            {
                "measurement": str(y),
                "error": str(error),
                "drive": weights,
                **stats,
                "parameter_hulls": {
                    k: {q: list(map(str, v)) for q, v in d.items()} for k, d in hull.items()
                },
            }
        )
        print(stats, hull, flush=True)
    assert (
        stats["unprocessed"] == 0
        and set(hull) == {"two"}
        and hull["two"]["h"][1] - hull["two"]["h"][0] < F("0.001")
    )
    return {
        "radius": str(a),
        "simultaneously_feasible": {"p": str(p), "h": str(h)},
        "meaning": "outer hulls, not every point retained is necessarily feasible",
        "steps": steps,
    }


if __name__ == "__main__":
    out = run()
    Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=2) + "\n")
