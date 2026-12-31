"""Exact minimax decisions on a finite library with rectangular bounded errors.

Numbers are rationals. A floating-point value is parsed via its decimal string.
The guarantee applies to the input boxes. Measure discretization and model errors
separately before assigning a physical meaning to any such guarantee.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import inf
from types import MappingProxyType


def number(x):
    if isinstance(x, bool):
        raise ValueError("a Boolean is not a measurement")
    return Fraction(str(x))


def vector(x):
    if isinstance(x, (str, int, float, Fraction)) or not hasattr(x, "__iter__"):
        x = (x,)
    values = tuple(number(z) for z in x)
    if not values:
        raise ValueError("empty reading")
    return values


@dataclass(frozen=True)
class Box:
    lo: tuple
    hi: tuple

    def __init__(self, lo, hi):
        a, b = vector(lo), vector(hi)
        if len(a) != len(b) or any(l > h for l, h in zip(a, b)):
            raise ValueError("invalid box bounds")
        object.__setattr__(self, "lo", a)
        object.__setattr__(self, "hi", b)

    @classmethod
    def around(cls, value, radius=0):
        c, r = vector(value), vector(radius)
        if len(r) == 1:
            r *= len(c)
        if len(c) != len(r) or min(r) < 0:
            raise ValueError("invalid error radius")
        return cls([x - e for x, e in zip(c, r)], [x + e for x, e in zip(c, r)])

    def contains(self, value):
        y = vector(value)
        if len(y) != len(self.lo):
            raise ValueError("measurement dimension mismatch")
        return all(l <= v <= h for l, v, h in zip(self.lo, y, self.hi))

    def signed_gap(self, other):
        """Positive iff boxes are disjoint. Zero includes a touching face."""
        if len(self.lo) != len(other.lo):
            raise ValueError("box dimension mismatch")
        return max(max(a - d, c - b) for a, b, c, d in zip(self.lo, self.hi, other.lo, other.hi))

    def encode(self):
        return [[str(x) for x in row] for row in (self.lo, self.hi)]


def _label(x):
    if not isinstance(x, str) or not x.strip():
        raise ValueError("identifiers must be non-empty strings")
    return x


@dataclass(frozen=True)
class Experiment:
    name: str
    cost: Fraction
    boxes: dict

    def __init__(self, name, cost, boxes):
        c = number(cost)
        if c <= 0 or not boxes or any(not isinstance(b, Box) for b in boxes.values()):
            raise ValueError("positive cost and nonempty table of boxes required")
        if len({len(b.lo) for b in boxes.values()}) != 1:
            raise ValueError("inconsistent dimensions")
        object.__setattr__(self, "name", _label(name))
        object.__setattr__(self, "cost", c)
        object.__setattr__(self, "boxes", MappingProxyType(dict(boxes)))

    @classmethod
    def simulate(cls, name, cost, worlds, predict, radius):
        """Evaluate a scalar or vector simulator before acquiring a response."""
        return cls(
            name,
            cost,
            {
                k: Box.around(predict(v), radius(v) if callable(radius) else radius)
                for k, v in worlds.items()
            },
        )


@dataclass(frozen=True)
class Plan:
    cost: Fraction | float
    tests: tuple = ()
    report: str | None = None

    def encode(self):
        return {
            "cost": None if self.cost == inf else str(self.cost),
            "tests": list(self.tests),
            "report": self.report,
            "possible": self.cost != inf,
        }


def scalar_reports(target, tolerance):
    """Finite complete list of reports for real estimates with absolute tolerance."""
    t = number(tolerance)
    if t < 0:
        raise ValueError("negative tolerance")
    y = {k: number(x) for k, x in target.items()}
    endpoints = {x - t for x in y.values()}
    return {k: {str(r) for r in endpoints if abs(r - x) <= t} for k, x in y.items()}


def _maximal(states):
    """Keep only inclusion-maximal masks, deterministically."""
    out = []
    for m in sorted(set(states), key=lambda s: (-s.bit_count(), s)):
        if m and not any((m & a) == m for a in out):
            out.append(m)
    return tuple(out)


class Instrument:
    """A finite family of worlds, their acceptable reports and calibrated experiments.

    World IDs encode fixed nuisance variables too. Remaining per-shot errors may
    vary adversarially in the supplied boxes. Plan costs are exact, worst-case,
    deterministic, and exponential-time in general. No Bayesian prior is used.
    """

    def __init__(self, reports, experiments):
        self.worlds = tuple(sorted(_label(w) for w in reports))
        if not self.worlds:
            raise ValueError("no hypotheses")
        allowed = {}
        for w in self.worlds:
            r = reports[w]
            allowed[w] = frozenset(_label(i) for i in ([r] if isinstance(r, str) else r))
            if not allowed[w]:
                raise ValueError("a world has no acceptable report")
        self.reports = MappingProxyType(allowed)
        menu = {}
        for a in experiments:
            if a.name in menu or set(a.boxes) != set(self.worlds):
                raise ValueError("duplicate name or incomplete table")
            menu[a.name] = a
        self.menu = MappingProxyType(dict(sorted(menu.items())))
        self.full = (1 << len(self.worlds)) - 1
        self._index = MappingProxyType({w: 1 << j for j, w in enumerate(self.worlds)})
        self._next = lru_cache(None)(self._branches)
        self._solve = lru_cache(None)(self._minimax)

    def _check(self, s):
        if s is None:
            return self.full
        if type(s) is not int or not 0 < s <= self.full:
            raise ValueError("empty or invalid evidence state")
        return s

    def names(self, state=None):
        s = self._check(state)
        return tuple(w for w in self.worlds if self._index[w] & s)

    def subset(self, names):
        m = 0
        for w in names:
            m |= self._index[w]
        return self._check(m)

    def accepted(self, state=None):
        return sorted(frozenset.intersection(*(self.reports[w] for w in self.names(state))))

    def predict(self, name, state=None):
        return {w: self.menu[name].boxes[w] for w in self.names(state)}

    def observe(self, name, value, state=None):
        y = vector(value)
        m = sum(self._index[w] for w, b in self.predict(name, state).items() if b.contains(y))
        if not m:
            raise ValueError("inconsistent evidence: all candidates excluded")
        return m

    def cheapest_pair(self, left, right):
        feasible = []
        for a in self.menu.values():
            gap = a.boxes[left].signed_gap(a.boxes[right])
            if gap > 0:
                feasible.append((a.cost, -gap, a.name))
        if not feasible:
            return None
        cost, neg_gap, name = min(feasible)
        return {
            "name": name,
            "cost": str(cost),
            "gap": str(-neg_gap),
            "predictions": {w: self.menu[name].boxes[w].encode() for w in (left, right)},
        }

    def common_reading(self, name, state=None):
        """Exhibit a single reply compatible with all selected worlds, if any."""
        boxes = tuple(self.predict(name, state).values())
        y = tuple(map(max, zip(*(b.lo for b in boxes))))
        return y if all(b.contains(y) for b in boxes) else None

    def _branches(self, name, state):
        preds = self.predict(name, state)
        masks = (state,)
        for d in range(len(next(iter(preds.values())).lo)):
            endpoints = {b.lo[d] for b in preds.values()}
            axis = _maximal(
                sum(self._index[w] for w, b in preds.items() if b.lo[d] <= y <= b.hi[d])
                for y in endpoints
            )
            masks = _maximal(s & t for s in masks for t in axis)
        return masks

    def branches(self, name, state=None):
        return self._next(name, self._check(state))

    def _minimax(self, s):
        choices = self.accepted(s)
        if choices:
            return Plan(Fraction(0), report=choices[0])
        best = Plan(inf)
        for a in self.menu.values():
            if a.cost >= best.cost:
                continue
            branches = self.branches(a.name, s)
            if s in branches:
                continue
            worst = Fraction(0)
            for t in branches:
                worst = max(worst, self._solve(t).cost)
                if a.cost + worst >= best.cost:
                    break
            if a.cost + worst < best.cost:
                best = Plan(a.cost + worst, (a.name,))
        return best

    def adaptive(self, state=None):
        """Return the next test and optimal worst remaining cost; replan after observe."""
        return self._solve(self._check(state))

    def obstructions(self, state=None):
        """All minimal groups that have no common acceptable report."""
        names = self.names(state)
        # To rule out every report one must hit the worlds rejecting it.
        # Minimal hitting sets avoid enumerating every superset of a failed group.
        reports = sorted({r for w in names for r in self.reports[w]})
        reject = sorted(
            {sum(self._index[w] for w in names if r not in self.reports[w]) for r in reports},
            key=lambda a: (a.bit_count(), a),
        )
        groups = [0]
        for mask in reject:
            if not mask:
                return ()
            bits = tuple(self._index[w] for w in names if mask & self._index[w])
            proposals = set()
            for current in groups:
                if current & mask:
                    proposals.add(current)
                else:
                    proposals.update(current | b for b in bits)
            groups = []
            for value in sorted(proposals, key=lambda a: (a.bit_count(), a)):
                if not any(a & value == a for a in groups):
                    groups.append(value)
        return tuple(groups)

    def obstruction_witness(self, state=None):
        """A common answer to every experiment for one incompatible group."""
        for mask in self.obstructions(state):
            replies = {}
            for name in self.menu:
                reply = self.common_reading(name, mask)
                if reply is None:
                    break
                replies[name] = [str(x) for x in reply]
            else:
                return {"worlds": self.names(mask), "common_replies": replies}
        return None

    def fixed(self, state=None):
        """Solve the weighted cover of incompatible groups using a subset recurrence."""
        s = self._check(state)
        ok = self.accepted(s)
        if ok:
            return Plan(Fraction(0), report=ok[0])
        groups = self.obstructions(s)
        cover = {
            name: sum(1 << j for j, g in enumerate(groups) if self.common_reading(name, g) is None)
            for name in self.menu
        }

        @lru_cache(None)
        def solve(uncovered):
            if not uncovered:
                return Plan(Fraction(0))
            key = uncovered & -uncovered
            best = Plan(inf)
            for name, hits in cover.items():
                if key & hits:
                    rest = solve(uncovered & ~hits)
                    total = self.menu[name].cost + rest.cost
                    if total < best.cost:
                        best = Plan(total, tuple(sorted((name,) + rest.tests)))
            return best

        return solve((1 << len(groups)) - 1)

    def greedy(self, state=None):
        """Maximize guaranteed eliminations per unit cost. A one-step heuristic."""
        s = self._check(state)
        if self.accepted(s):
            return None
        choices = []
        for name, a in self.menu.items():
            survivors = max(t.bit_count() for t in self.branches(name, s))
            if survivors < s.bit_count():
                choices.append((-(s.bit_count() - survivors) / a.cost, name))
        return min(choices)[1] if choices else None

    @classmethod
    def from_dict(cls, spec):
        return cls(
            spec["reports"],
            [
                Experiment(
                    a["name"], a["cost"], {w: Box(*bounds) for w, bounds in a["boxes"].items()}
                )
                for a in spec["experiments"]
            ],
        )

    def encode(self):
        return {
            "reports": {w: sorted(v) for w, v in self.reports.items()},
            "experiments": [
                {
                    "name": a.name,
                    "cost": str(a.cost),
                    "boxes": {w: b.encode() for w, b in a.boxes.items()},
                }
                for a in self.menu.values()
            ],
        }
