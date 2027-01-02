"""Active identification of a sound-soft wall from a single plane wave.

Load the proof's plan explicitly, e.g. ReceiverPlan.read("proofs/receiver-plan.json").
Each complex reading is a pair (real, imaginary) in *raw* far-field units.
All bookkeeping uses exact integer or rational arithmetic. The certified
disks let us exclude incompatible walls. A surviving wall may still be
excluded by a tighter numerical enclosure of the underlying forward map.
"""

import json
from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path


def _point(x):
    if type(x) not in (tuple, list) or len(x) != 2 or not all(type(y) is int for y in x):
        raise ValueError("expected two integer ticks")
    return tuple(x)


def _distance2(v, w):
    return (v[0] - w[0]) ** 2 + (v[1] - w[1]) ** 2


def _plus(v, w):
    return v[0] + w[0], v[1] + w[1]


@dataclass(frozen=True)
class Receiver:
    """One split after a 1-based wall index. Angle is measured in turns."""

    split: int
    angle: F
    reference: tuple[int, int]
    predictions: tuple[tuple[int, int], ...]
    common: tuple[tuple[int, int], ...]
    normal: tuple[int, int]
    twice_threshold: int


@dataclass(frozen=True)
class ReceiverPlan:
    """Proof outputs in integer ticks. Use read() to check the finite plan.

    The tests below verify the comparison margins conditional on the
    listed prediction radii. proofs/receivers.py verifies those radii
    from the walls and checks the all-angle lower bound.
    """

    wavenumber: int
    unit: int
    scale: int
    radius: int
    tests: tuple[Receiver, ...]

    @classmethod
    def read(cls, path):
        doc = json.loads(Path(path).read_text())
        n = doc["candidates"]
        k = doc["wavenumber"]
        count = doc["angles_per_turn"]
        unit, scale, r, margin = (
            doc[key] for key in ("unit", "scale", "radius", "min_projected_gap")
        )
        if (
            any(type(v) is not int or v <= 0 for v in (k, n, count, unit, scale, r, margin))
            or n < 2
            or n - 1 != len(doc["tests"])
            or 5 * margin <= 4 * unit
            or 4 * r >= unit
        ):
            raise ValueError("invalid dimensions or margin")
        tests = []
        used = set()
        for j, row in enumerate(doc["tests"], 1):
            h = row["slot"]
            threshold = row["twice_threshold"]
            if (
                type(h) is not int
                or h in used
                or not 0 <= h < count
                or type(threshold) is not int
                or type(row["split"]) is not int
                or row["split"] != j
            ):
                raise ValueError("invalid split or angle")
            used.add(h)
            t = Receiver(
                j,
                F(h, count),
                _point(row["reference"]),
                tuple(map(_point, row["predictions"])),
                tuple(map(_point, row["common"])),
                _point(row["normal"]),
                threshold,
            )
            norm2 = sum(v * v for v in t.normal)
            if not norm2 or len(t.predictions) != n or len(t.common) != 2:
                raise ValueError("missing predictions or decision direction")
            for i, z in enumerate(t.predictions):
                side = int(i >= j)
                dot = z[0] * t.normal[0] + z[1] * t.normal[1]
                gap = (2 * dot - threshold) * (2 * side - 1)
                if gap <= 0 or gap**2 < (margin + 2 * r) ** 2 * norm2:
                    raise ValueError("unverified projection")
                if 16 * _distance2(z, t.common[side]) >= (unit - 4 * r) ** 2:
                    raise ValueError("unverified common reply")
            tests.append(t)
        return cls(k, unit, scale, r, tuple(tests))

    @property
    def count(self):
        return len(self.tests) + 1

    @property
    def tick(self):
        return F(1, self.scale * self.unit)

    @property
    def error(self):
        """Maximum distance between a prediction center and the noiseless signal."""
        return self.radius * self.tick

    @property
    def interval(self):
        return F(1, 4 * self.scale), F(2, 5 * self.scale)

    def receiver(self, j):
        if type(j) is not int or not 1 <= j < self.count:
            raise ValueError("unknown split")
        return self.tests[j - 1]

    def _validate(self, label):
        if type(label) is not int or not 1 <= label <= self.count:
            raise ValueError("unknown wall")

    def _raw(self, t, z):
        return tuple(v * self.tick for v in _plus(t.reference, z))

    def predict(self, j, label):
        """Pair of raw coordinates. Allow the additional radius plan.error."""
        self._validate(label)
        t = self.receiver(j)
        return self._raw(t, t.predictions[label - 1])

    def witness(self, j, label):
        """An admissible noisy reply common to every wall on the given side."""
        self._validate(label)
        t = self.receiver(j)
        return self._raw(t, t.common[int(label > j)])

    def separator(self, a, b, costs=None):
        """Cheapest forced separator among the listed receivers at verified noise.

        A common reply defeats every other listed test. Ties use the lower split.
        """
        self._validate(a)
        self._validate(b)
        if a == b:
            return None
        cost = (F(1),) * len(self.tests) if costs is None else tuple(map(F, costs))
        if len(cost) != len(self.tests) or min(cost) < 0:
            raise ValueError("need one nonnegative cost per receiver")
        return self.receiver(min(range(min(a, b), max(a, b)), key=lambda j: cost[j - 1]))


class WallSearch:
    """Maintain conservative survivors, with the median as the next setting."""

    def __init__(self, plan, noise=None):
        self.plan = plan
        a, b = plan.interval
        self.noise = b if noise is None else F(noise)
        if not a <= self.noise <= b:
            raise ValueError("noise outside the certified interval")
        self.survivors = tuple(range(1, plan.count + 1))
        self.history = []

    @property
    def identified(self):
        return self.survivors[0] if len(self.survivors) == 1 else None

    def propose(self):
        """Return a receiver with all predicted centers, or None when done."""
        if self.identified is not None:
            return None
        return self.plan.receiver(self.survivors[len(self.survivors) // 2 - 1])

    def observe(self, j, reading):
        """Condition on any listed test, even if it was not proposed.

        An incompatible transcript raises ValueError without changing state.
        """
        t = self.plan.receiver(j)
        x, y = reading
        pair = F(x), F(y)
        z = pair[0] / self.plan.tick - t.reference[0], pair[1] / self.plan.tick - t.reference[1]
        radius = self.noise / self.plan.tick + self.plan.radius
        new = tuple(i for i in self.survivors if _distance2(t.predictions[i - 1], z) <= radius**2)
        if not new:
            raise ValueError("no candidate fits the noise and solver bounds")
        self.history.append((j, pair))
        self.survivors = new
        return self.identified
