"""Exact comparisons with the Euclidean optimum and a rounded direction file."""

import json
import sys
from pathlib import Path

import channels
import criterion
import equilibrium
import verify
from exact import RADIUS, SCALE, dot, need, solve

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent / "design"))
import certify


def old_witness():
    rec = json.loads((verify.CASES / "class-06.json").read_text())
    t, _ = verify.check_case(rec)
    x = equilibrium.contract([verify.BASES[k] for k in rec["blocks"]], rec["center"])[0]
    need(t.lo * 10**14 > 18452481556396 * SCALE, "old score")
    y = solve([x[i] for i in (0, 2, 3, 6)], [1] * 4)
    need(dot(y, y).lo * 9247805709367**2 > 10**28 * SCALE, "channel upper bound")
    for block in verify.BASES:
        for corner in criterion.CORNERS:
            z = solve([x[i] for i in block], corner)
            need(
                dot(z, z).hi * 9247805709366**2 < 10**28 * SCALE, "channel lower bound"
            )
    print(
        "Euclidean class 6 per-channel radius between 0.09247805709366 and 0.09247805709367."
    )


def rounded():
    rec = json.loads((BASE / "certificates" / "class-06.json").read_text())
    frame = json.loads((BASE / "unit-direction.json").read_text())
    print(certify.verify(frame))
    need(
        (frame["lo"], frame["hi"], frame["den"])
        == (17930755726566, 17930755726567, 10**14),
        "Euclidean bracket",
    )
    rows = frame["rows"]
    for r, ix in zip(rows, criterion.layout(len(rec["blocks"]))[0], strict=True):
        for value, i in zip(r, ix, strict=True):
            if i is None:
                need(value == 0, "triangular gauge")
            else:
                center = rec["center"][i]
                need(
                    2 * (abs(center * 10**14 - value * SCALE) + RADIUS * 10**14)
                    < SCALE,
                    "rounding",
                )
    for all_signs in [False, True]:
        v = channels.radius(rows, digits=15, all_signs=all_signs)
        need((v["lo"], v["hi"]) == (94862714353180, 94862714353181), "channel bracket")
        need(v["tested_corners"] == (280 if all_signs else 11), "corner count")
        print(v)


if __name__ == "__main__":
    old_witness()
    rounded()
