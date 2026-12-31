"""Construct and check six noisy readings; solve without knowing alignment."""

import json
from fractions import Fraction as F
from pathlib import Path

from inverse_physics.certified import pair_interval
from inverse_physics.spread import recover_pair


def run():
    a, h, p = F(1, 200), F(1, 25), F(1, 2)
    modes = [
        pair_interval(w, a, h, p, order=7, sine=s)[:2]
        for w, s in [({1: 1}, False), ({1: 1}, True), ({2: 1}, False)]
    ]
    # Central and horizontal symmetry force all three mixed coefficients to zero.
    six = modes + [
        ((modes[i][0] + modes[j][0]) / 2, (modes[i][1] + modes[j][1]) / 2)
        for i, j in ((0, 1), (0, 2), (1, 2))
    ]
    e = F(1, 10**9)
    measurements = [round(mid / e) * e for mid, _ in six]
    assert all(abs(y - v) + r <= e for y, (v, r) in zip(measurements, six))
    result = recover_pair(
        measurements,
        e,
        radius=a,
        separation=(".033", ".048"),
        p_limits=(".45", ".55"),
        rival_radius=F(3, 400),
    )
    l, u = result["half_separation"]
    assert not result["single_not_excluded"] and l <= h <= u and u - l < F(1, 1000)
    assert result["p"][0] <= p <= result["p"][1]
    return {
        "source": "rationally validated simulated readings, not physical measurements",
        "readings": measurements,
        "error": e,
        "truth": {"a": a, "h": h, "p": p},
        "hypotheses": "one disk r<=.0075 vs two radius .005, h in [.033,.048], p in [.45,.55], support in half-disk",
        "bounds": result,
    }


if __name__ == "__main__":
    data = run()
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, indent=2, default=str) + "\n")
    print([float(v) for v in data["readings"]])
    print(
        {
            k: [float(z) for z in v] if isinstance(v, tuple) else float(v)
            for k, v in data["bounds"].items()
        }
    )
