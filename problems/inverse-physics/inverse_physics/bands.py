"""Two continuous bands of interior conductivity. No hidden state is passed to the policy.

The finite construction in paper/power-small.tex. Supply one raw power loss
relative to the known reference. Angles here are in turns, never radians.
Current weights multiply cos(m theta)/sqrt(2 pi), m starting at one.
The only non-rational operation in the controls is that common physical
normalization. See paper/power-implementation.tex for enclosure details.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache

RHO = F(3, 4)
ALPHA = F(1, 10**11)
GAMMA = ALPHA * RHO**6
K = F(9107320635, 2048)
DELTA = ALPHA * K / 2
# Scaled radius for the outer approximation to measurement strips.
STRIP_ERROR = F(706424, 10**6)
# Used only for synthetic noise. Slightly below .999/sqrt(2).
NOISE = F(7063996744, 10**10)
SCALE = 10**18
HALF_TURN = F(1, 2)
QUARTER = F(1, 4)
UNIT = F(999999999999, 10**12)
BALANCED = F(707106781186, 10**12)
COS_BUFFER = F(1, 10**13)
TICKS = 1 << 36


@lru_cache(maxsize=8192)
def unit_circle(turns):
    """Rational approximation to (cos,sin), coordinate error below 1e-15."""
    t = F(turns) % 1
    q = int(4 * t)
    t -= q * QUARTER
    r = (6283185307179586476 * t.numerator) // t.denominator
    c, s = SCALE, r
    even, odd = c, s
    for j in range(1, 12):
        even = even * r * r // (SCALE * SCALE * (2 * j - 1) * (2 * j))
        odd = odd * r * r // (SCALE * SCALE * (2 * j) * (2 * j + 1))
        c += (-1) ** j * even
        s += (-1) ** j * odd
    u, v = ((c, s), (-s, c), (-c, -s), (s, -c))[q]
    return F(u, SCALE), F(v, SCALE)


def _acos_lower(value):
    if value >= 1:
        return F(0)
    if value <= -1:
        return HALF_TURN
    lo, hi = 0, TICKS
    limit = value + COS_BUFFER
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if unit_circle(F(mid, 2 * TICKS))[0] > limit:
            lo = mid
        else:
            hi = mid
    return F(lo, 2 * TICKS)


def _segments(left, right):
    shift = left // 1
    a, b = left - shift, right - shift
    yield (a, min(b, F(1)))
    if b >= 1:
        yield (F(0), b - 1)
    if a == 0:
        yield (F(1), F(1))


def _union(parts):
    merged = []
    for l, r in sorted(parts):
        if l > r:
            continue
        if merged and l <= merged[-1][1]:
            l0, r0 = merged.pop()
            merged.append((l0, max(r0, r)))
        else:
            merged.append((l, r))
    return tuple(merged)


FULL = ((F(0), F(1)),)


def constrain(survivors, phase, amplitude, reply):
    """Outward strip intersection for one of the two orientation circles."""
    if phase is None:
        return survivors if abs(reply) <= STRIP_ERROR else ()
    low, high = (reply - STRIP_ERROR) / amplitude, (reply + STRIP_ERROR) / amplitude
    if low > 1 or high < -1:
        return ()
    a, b = _acos_lower(high), HALF_TURN - _acos_lower(-low)
    strips = tuple(_segments(phase + a, phase + b)) + tuple(_segments(phase - b, phase - a))
    return _union((max(l, u), min(r, v)) for l, r in survivors for u, v in strips)


def hull(parts):
    """Shortest closed containing arc. A seam-crossing right endpoint can exceed one."""
    if not parts:
        raise ValueError("empty orientation set")
    gaps = [
        (parts[(i + 1) % len(parts)][0] + int(i == len(parts) - 1) - v, i)
        for i, (_, v) in enumerate(parts)
    ]
    gap, j = max(gaps)
    start = parts[(j + 1) % len(parts)][0]
    return start, start + 1 - gap


@dataclass(frozen=True)
class BandDrive:
    stage: str
    phases: tuple[F | None, F | None]

    @property
    def amplitude(self):
        return UNIT if None in self.phases else BALANCED

    @property
    def weights(self):
        values = [F(1)]
        for phase in self.phases:
            if phase is None:
                values.extend((F(0), F(0)))
            else:
                values.extend(self.amplitude * x for x in unit_circle(phase))
        if sum(y * y for y in values) > 2:
            raise ArithmeticError("unit current limit")
        return tuple(values)


def _balanced(s, t, label):
    # Applying a minus sign to the second subspace is a half-turn.
    return BandDrive(label, (s % 1, (t + HALF_TURN) % 1))


def fixed_drive(i):
    if not 0 <= i < 1972:
        raise IndexError(i)
    # Rotate each circle by a constant so that the final comparison
    # addresses the two positive second coordinate directions exactly.
    row, col = divmod(i, 58)
    return _balanced(QUARTER + F(2 * col + row % 2 - 115, 116), QUARTER + F(row - 33, 68), "fixed")


def _pure(arm, angle, stage):
    return BandDrive(stage, (angle % 1, None) if arm == 0 else (None, angle % 1))


def _cell(arc, index):
    lo, hi = arc
    width = (hi - lo) / 18
    left = lo + index * width
    return left, left + width


class BandExperiment:
    """One guaranteed protocol for the finite instance, with a fixed-plan option.

    'low' means angular orders 1,2 in the material, 'high' means 3,4.
    One of these classes must be true, with the stated per-reading error.
    Empty pilot sets can also flag inconsistent observations.
    """

    def __init__(self, *, adaptive=True):
        if type(adaptive) is not bool:
            raise ValueError("adaptive must be boolean")
        self.adaptive = adaptive
        self.history = []
        self.survivors = [FULL, FULL]
        self.index = [0, 0]
        self.verdict = None

    @property
    def budget(self):
        return 45 if self.adaptive else 1972

    def cells(self):
        """Two current cell lists in turns, after the first ten adaptive readings."""
        if not self.adaptive or len(self.history) < 10 or not all(self.survivors):
            return None
        return tuple(
            tuple(_cell(hull(row), i) for i in range(k, 18))
            for k, row in zip(self.index, self.survivors, strict=True)
        )

    def next_drive(self):
        if self.verdict is not None:
            return None
        k = len(self.history)
        if not self.adaptive:
            return fixed_drive(k)
        if k < 8:
            return _pure(k // 4, F(k % 4, 8), "locate")
        if k < 10:
            j = k - 8
            return _pure(j, sum(hull(self.survivors[j])) / 2 + QUARTER, "narrow")
        x, y = [
            sum(_cell(hull(row), i)) / 2 for i, row in zip(self.index, self.survivors, strict=True)
        ]
        return _balanced(x, y, "compare")

    def observe(self, loss):
        drive = self.next_drive()
        if drive is None:
            raise RuntimeError("decision already reached")
        raw = F(loss)
        y = raw / GAMMA + DELTA
        self.history.append((drive, raw))
        if drive.stage == "compare":
            self.index[int(y > 0)] += 1
            if max(self.index) == 18:
                self.verdict = "low" if self.index[1] == 18 else "high"
        else:
            self.survivors = [
                constrain(row, phase, drive.amplitude, y)
                for row, phase in zip(self.survivors, drive.phases, strict=True)
            ]
            left, right = self.survivors
            if not left or not right:
                self.verdict = "low" if left else ("high" if right else "inconsistent")
        if self.verdict is None and len(self.history) >= self.budget:
            raise ArithmeticError("both families remain after the proved budget")
        return self.verdict
