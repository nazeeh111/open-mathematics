"""Adversarial replays for the one-or-two conductivity experiment.

The controller sees only raw powers. The simulator uses circular harmonic
reflections or a single-disk conformal change of variables. It does not
use the limiting sinusoidal signal to generate replies.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, copysign, cos, pi, sin
from pathlib import Path

from inverse_physics.certified import pair_interval
from inverse_physics.feedback import SplitExperiment, setup

BASE = Path(__file__).resolve().parent
RADIUS = F(1, 10**7)
POL = F(1, 2)
ETA = 0.001
SPACINGS = (F(14, 100000), F(181, 1000000), F(23, 100000))
PROTOCOL = setup(float(RADIUS), float(POL), ETA)


@lru_cache(None)
def blocks(h, sine, order):
    centers = []
    radii = []
    for weights in ({1: 1}, {2: 1}, {3: 1}, {1: 1, 3: 1}):
        c, d, _ = pair_interval(weights, RADIUS, h, POL, order=order, rho=500, sine=sine)
        centers.append(c)
        radii.append(d)
    centers[-1] -= (centers[0] + centers[2]) / 2
    radii[-1] += (radii[0] + radii[2]) / 2
    return tuple(float(x) for x in centers), tuple(float(x) for x in radii)


def rotate(drive, angle):
    # Coefficients in the reference frame of the pair.
    return [
        complex(x, -y) * complex(cos(n * angle), sin(n * angle))
        for n, (x, y) in enumerate(drive.coefficients, 1)
    ]


def double_power(drive, h, angle, *, order=4):
    coeffs = rotate(drive, angle)
    value = 0
    for sine in (False, True):
        (a, b, c, d), _ = blocks(h, sine, order)
        x, y, z = [u.imag if sine else u.real for u in coeffs]
        value += a * x * x + b * y * y + c * z * z + 2 * d * x * z
    return value


def single_power(drive, scale, shift, angle):
    # A rotated Mobius image of a concentric disk. The reference radius
    # can be adjusted to change both area and strength.
    r2 = 2 * float(RADIUS) ** 2 * scale / (1 - shift**2) ** 2
    pol = float(POL)
    c = rotate(drive, angle)
    if shift == 0:
        return sum(
            2 * pol * r2**j * abs(x) ** 2 / (j * (1 + pol * r2**j)) for j, x in enumerate(c, 1)
        )
    # Gradient of the nth pulled-back basis potential is
    # (1-b^2)(t+b)^(n-1)/(1+b*t)^(n+1). Read powers t^(j-1).
    value = 0
    for j in range(1, 9):
        v = 0j
        for n, x in enumerate(c, 1):
            v += (
                x
                * (1 - shift**2)
                * sum(
                    comb(n - 1, i)
                    * shift ** (n - 1 - i)
                    * comb(n + j - 1 - i, j - 1 - i)
                    * (-shift) ** (j - 1 - i)
                    for i in range(min(n, j))
                )
            )
        value += 2 * pol * r2**j * abs(v) ** 2 / (j * (1 + pol * r2**j))
    return value


def predicted(drive, case):
    if case["class"] == "pair":
        return double_power(drive, F(case["spacing"]), case["axis"])
    return single_power(drive, case["scale"], case["shift"], case["axis"])


def challenge(drive, value, i, style):
    """Return offsets in units of the raw absolute error limit."""
    base = 4 * PROTOCOL["X"] * sum(v * v for v in drive.coefficients[0])
    if style == "compress":
        return -copysign(1.0, value - base)
    if style == "mimic":
        # Respond near a rival's power when the error interval permits it.
        wanted = base
        if drive.phase is not None:
            wanted += PROTOCOL["U"] * cos(1.24 - drive.phase)
        return max(-1.0, min(1.0, (wanted - value) / PROTOCOL["epsilon"]))
    if style == "same":
        return 1.0
    if style == "alternate":
        return (-1.0) ** i
    raise ValueError("unknown offset policy")


def run_one(case, adaptive, style, keep=False):
    test = SplitExperiment(float(RADIUS), float(POL), ETA, adaptive=adaptive)
    steps = []
    while test.verdict is None:
        d = test.next_drive()
        before = test.arc
        power = predicted(d, case)
        i = len(test.history)
        noise = challenge(d, power, i, style)
        # Leave a conservative allowance for double rounding.
        reply = power + noise * 0.999999 * PROTOCOL["epsilon"]
        assert abs(reply - power) <= PROTOCOL["epsilon"]
        test.observe(reply)
        if keep:
            steps.append(
                dict(
                    drive=d.label,
                    phase=d.phase,
                    coefficients=d.coefficients,
                    arc_before=before,
                    arc_after=test.arc,
                    computed_power=power,
                    raw_reply=reply,
                    normalized_reply=test.replies[-1] if d.phase is not None else None,
                    switched=test.switch,
                    verdict=test.verdict,
                )
            )
    if test.verdict != case["class"]:
        raise ArithmeticError((case, style, test.verdict))
    return dict(
        verdict=test.verdict,
        shots=len(test.history),
        gate=test.gate,
        switched=test.switch,
        refinements=test.steps,
        steps=steps,
    )


def run():
    mat = []
    U = PROTOCOL["U"]
    for h in SPACINGS:
        for sine in (False, True):
            x, r = blocks(h, sine, 4)
            y, t = blocks(h, sine, 5)
            assert all(abs(a - b) <= c + d + 1e-38 for a, b, c, d in zip(x, y, r, t, strict=True))
            mat.append(
                dict(
                    half_spacing=str(h),
                    sine=sine,
                    order_four=x,
                    radius_four=r,
                    order_five=y,
                    radius_five=t,
                )
            )
    print(
        "Largest coefficient radius divided by unit",
        max(max(z["radius_four"]) for z in mat) / U,
        flush=True,
    )
    cases = []
    for h in SPACINGS:
        for j in range(36):
            cases.append(dict({"class": "pair"}, axis=pi * j / 36, spacing=str(h)))
    for scale in (1.0, 1.0 - 1.0e-8, 1.0 + 1.0e-8, 1.3):
        for shift in (0.0, 1.0e-8, 0.1):
            for axis in (0.0, 0.83, 2.6):
                cases.append(dict({"class": "single"}, axis=axis, scale=scale, shift=shift))
    episodes = []
    kept = {}
    for i, case in enumerate(cases):
        for style in ("compress", "same", "mimic", "alternate"):
            for adaptive in (False, True):
                rec = run_one(case, adaptive, style)
                key = case["class"] + ("-feedback" if adaptive else "-fixed")
                if key not in kept or rec["shots"] > kept[key]["shots"]:
                    kept[key] = dict(
                        case=case,
                        style=style,
                        adaptive=adaptive,
                        **run_one(case, adaptive, style, True),
                    )
                rec.pop("steps")
                episodes.append(dict(index=i, style=style, adaptive=adaptive, **rec))
    assert all(r["verdict"] == cases[r["index"]]["class"] for r in episodes)
    # Keep the longest adaptive traces and replay those same worlds and
    # noise rules with a fixed plan. Never choose different worlds for comparison.
    for label in ("single", "pair"):
        target = kept[label + "-feedback"]
        case, style = target["case"], target["style"]
        kept[label + "-fixed"] = dict(
            case=case, style=style, adaptive=False, **run_one(case, False, style, True)
        )
    print("All", len(episodes), "episodes correct.", flush=True)
    for tag in ("pair", "single"):
        print(tag, Counter((r["adaptive"], r["shots"]) for r in episodes if r["verdict"] == tag))
    print("Chosen traces", [(k, v["shots"], v["switched"]) for k, v in kept.items()])
    return dict(
        settings=dict(
            radius=str(RADIUS),
            polarization=str(POL),
            eta=ETA,
            units="Raw electrical power loss",
            model="Disk reflections with rho=500 or conformal single-disk series",
            decision="Floating implementation with 0.999999 of the raw error radius applied",
        ),
        plan=PROTOCOL,
        blocks=mat,
        worlds=cases,
        episodes=episodes,
        traces=kept,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = run()
    if args.write:
        (BASE / "feedback.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
