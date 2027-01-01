"""Continuum EIT, one unrestricted round inclusion versus a centered pair.

The input to observe() is scalar power loss in the original units. Each
current lists the cosine and sine coefficients through harmonic three in
the real L2-orthonormal basis. See paper/feedback*.tex. This implementation
uses binary64 arithmetic, not directed enclosures of physical measurements.
"""

from dataclasses import dataclass
from math import (
    acos,
    asin,
    atan2,
    ceil,
    cos,
    floor,
    hypot,
    isfinite,
    pi,
    sin,
    sqrt,
    ulp,
)

C0 = sqrt(6 * sqrt(3))


@dataclass(frozen=True)
class Drive:
    label: str
    # Three pairs of cosine/sine coefficients, beginning at order 1.
    coefficients: tuple[tuple[float, float], ...]
    phase: float | None = None


def pilots():
    axes = [("C1", 0), ("S1", 1), ("C2", 2), ("C3", 4)]
    items = []
    for label, j in axes:
        v = [0.0] * 6
        v[j] = 1.0
        items.append(Drive(label, tuple(zip(v[::2], v[1::2], strict=True))))
    for a, b in ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3)):
        v = [0.0] * 6
        v[axes[a][1]] = v[axes[b][1]] = 1 / sqrt(2)
        items.append(Drive(axes[a][0] + "+" + axes[b][0], tuple(zip(v[::2], v[1::2], strict=True))))
    return tuple(items)


def angular(alpha, label="scan"):
    if not isfinite(alpha):
        raise ValueError("finite doubled angle required")
    alpha %= 2 * pi
    return Drive(
        label,
        (
            (sqrt(3) / 2 * cos(alpha / 2), sqrt(3) / 2 * sin(alpha / 2)),
            (0.0, 0.0),
            (0.5 * cos(1.5 * alpha), 0.5 * sin(1.5 * alpha)),
        ),
        alpha,
    )


def _check_power_scales(X, U, limit=1.0):
    # A float near 4X can lose the entire U-scale signal. This conservative
    # spacing check does not enclose all sources of numerical error.
    if not (isfinite(4 * X) and isfinite(U) and X > 0 and U > 0):
        raise ArithmeticError("raw power scale must be positive and finite in binary64")
    if 32 * (ulp(4 * X) / U + ulp(1.0)) > min(U / X, limit):
        raise ArithmeticError("raw power scale unresolved in binary64")


def setup(radius, polarization, eta):
    if not all(isfinite(v) for v in (radius, polarization, eta)) or not (
        radius > 0 and 0 < polarization < 1
    ):
        raise ValueError("positive radius and polarization in (0,1) required")
    w = C0 * radius * sqrt(polarization)
    tau = w / polarization
    if not (0 < tau <= 1.0e-4 and 120 * w < eta <= 0.05):
        raise ValueError("outside the proven finite regime")
    X = polarization * radius**2
    U = w * X
    delta = eta - 120 * w
    _check_power_scales(X, U, delta / 16)
    if U * (1 - eta) / 2 <= 0:
        raise ArithmeticError("raw power scale gives zero error allowance in binary64")
    if 1 - delta == 1 or 1 - eta - 160 * tau <= 0:
        raise ArithmeticError("unresolved angular margin at this precision")
    ell = 1 - eta - 160 * tau
    bound = -ell + sqrt(7 * ell**2 - 2 * ell - 1)
    steps = 0
    D = pi / 6
    while D > delta:
        D *= D
        steps += 1
    limit = pi / 3 + delta
    scan = floor(limit / (2 * acos(1 - delta))) + 1
    fixed = max(3, floor(pi / (2 * asin(sqrt(delta)))) + 1)
    fixed += 1 - fixed % 2
    if min(1 - delta, delta, 1 - bound) < 1e-13:
        raise ArithmeticError("angular margin below implementation tolerance")
    return dict(
        X=X,
        U=U,
        tau=tau,
        w=w,
        epsilon=U * (1 - eta) / 2,
        normalized_radius=(1 - delta) / 2,
        eta0=delta,
        refinements=steps,
        max_width=limit,
        scan=scan,
        adaptive_upper=12 + steps + scan,
        fixed_upper=9 + fixed,
        adaptive_lower=ceil(asin(ell / 2) / acos(ell)),
        fixed_lower=ceil(pi / acos(bound)),
    )


def opening(readings, X, U):
    """Test nine raw power losses with the X and U returned by setup()."""
    if len(readings) != 9 or not all(isfinite(y) for y in readings) or not (X > 0 and U > 0):
        raise ValueError("nine finite power losses and positive scales required")
    _check_power_scales(X, U)
    a, b, c, d, ab, ac, bc, ad, bd = readings
    cross = lambda z, x, y: z - 0.5 * (x + y)
    gap = hypot(a - b, 2 * cross(ab, a, b))
    offset = abs(0.5 * (a + b) - 4 * X) + gap / 2
    col2 = hypot(cross(ac, a, c), cross(bc, b, c))
    col3 = hypot(cross(ad, a, d), cross(bd, b, d))
    checks = (
        (gap, 3 * U, "pair"),
        (offset, 7.5 * U, "single"),
        (col2, 1.5 * U, "single"),
        (c, 0.025 * X, "single"),
        (col3, 1.5 * U, "pair"),
        (c, 5.2 * U, "single"),
    )
    for i, (value, cutoff, verdict) in enumerate(checks, 1):
        if value > cutoff:
            return verdict, i
    return None, 0


class SplitExperiment:
    """Stateful deterministic policy with no access to the hidden model.

    Call next_drive(), measure that current once, and pass the power loss
    to observe(). verdict is 'single' or 'pair' on completion. The guarantee
    presumes one of the classes, the stated bounded errors and real arithmetic.
    """

    def __init__(self, radius, polarization, eta, *, adaptive=True):
        if type(adaptive) is not bool:
            raise ValueError("adaptive must be a boolean")
        self.design = setup(radius, polarization, eta)
        self.adaptive = adaptive
        self.verdict = None
        self.pilot = pilots()
        self.history = []
        self.replies = []
        self.arc = None
        self.switch = False
        self.index = 0
        self.gate = 0
        self.steps = 0

    @property
    def budget(self):
        return self.design["adaptive_upper" if self.adaptive else "fixed_upper"]

    def next_drive(self):
        if self.verdict is not None:
            return None
        if len(self.history) < 9:
            return self.pilot[len(self.history)]
        if not self.adaptive:
            return angular(2 * pi * len(self.replies) / (self.budget - 9), "fixed")
        if len(self.replies) < 2:
            return angular(pi / 2 * len(self.replies), "locate")
        left, right = self.arc
        if right - left > self.design["max_width"]:
            return angular((left + right + pi) / 2, "narrow")
        angle = left + (self.index + 0.5) * (right - left) / self.design["scan"]
        return angular(angle + (pi if self.switch else 0), "reverse" if self.switch else "scan")

    def observe(self, power):
        drive = self.next_drive()
        if drive is None:
            raise RuntimeError("observation after decision")
        if not isfinite(power):
            raise ValueError("finite power required")
        if drive.phase is None:
            self.history.append((drive, power))
            if len(self.history) == 9:
                self.verdict, self.gate = opening(
                    [v for _, v in self.history], self.design["X"], self.design["U"]
                )
            return self.verdict
        y = (power - 3 * self.design["X"]) / self.design["U"]
        if not isfinite(y):
            raise ArithmeticError("unresolved normalized power")
        self.history.append((drive, power))
        self.replies.append(y)
        e = self.design["normalized_radius"]
        if not self.adaptive:
            if len(self.history) == self.budget:
                self.verdict = "pair" if max(self.replies) - min(self.replies) > 2 * e else "single"
        elif drive.label == "locate":
            if len(self.replies) == 2:
                x, y = self.replies
                if hypot(x, y) < 1 - sqrt(2) * e:
                    self.verdict = "single"
                else:
                    mid = atan2(y, x)
                    half = asin(sqrt(2) * e)
                    self.arc = mid - half, mid + half
        elif drive.label == "narrow":
            left, right = self.arc
            half = (right - left) / 2
            mid = left + half
            lo = 0 if y - e >= 0 else -asin(min(sin(half), e - y))
            hi = 0 if y + e <= 0 else asin(min(sin(half), e + y))
            self.arc = mid + lo, mid + hi
            self.steps += 1
            if self.steps > self.design["refinements"]:
                raise ArithmeticError("unexpected refinement length")
        elif not self.switch and y > e:
            self.switch = True
        elif self.switch and y < -e:
            self.verdict = "pair"
        else:
            self.index += 1
            if self.index >= self.design["scan"]:
                self.verdict = "single"
        if self.verdict is None and len(self.history) >= self.budget:
            raise ArithmeticError("budget exhausted without a decision")
        return self.verdict
