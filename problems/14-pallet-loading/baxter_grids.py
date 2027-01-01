"""Minimum rectangular arrays for an explicit family of pallet instances.

Plan(a,b,K,J=0,L=0,s=1,t=1) gives the increasing permutation without expanding it.
Plan.from_board(W,H,a,b) recognizes the family in these axis conventions.
Grid records have x, y, total width, total height, tile width, tile height.
Ordinary tile records have x, y, width, height. All indices start at zero.
An explicit Baxter permutation is accepted by realize(a,b,p,...).
"""

import argparse
import itertools
import json
from dataclasses import dataclass
from math import gcd
from typing import NamedTuple


def _need(ok, why):
    if not ok:
        raise ValueError(why)


def _check(t, n):
    if type(t) is not int or not 0 <= t < n:
        raise IndexError(t)


def _positive(*values):
    return all(type(x) is int and x > 0 for x in values)


def _zero_or_more(*values):
    return all(type(x) is int and x >= 0 for x in values)


def _sides(a, b, s, t):
    _need(_positive(a, b) and 3 <= a < b and gcd(a, b) == 1, "use coprime 3 <= a < b")
    _need(_positive(s, t) and s + t < a, "invalid gap dimensions")
    C = b * (-s * pow(b, -1, a) % a)
    D = a * (t * pow(a, -1, b) % b)
    return a * b, C, D


def _best(a, b, u, M):
    """Is floor(k u/b)/u maximal among denominators through M u?"""
    k = pow(a, -1, b)
    v = k * u // b
    g = gcd(v, u)
    h, r = v // g, u // g
    # Next fraction in the Farey sequence of order M*u.
    q = M * u if r == 1 else M * u - ((M * u + pow(h, -1, r)) % r)
    p = (h * q + 1) // r
    return p * b > k * q


class Grid(NamedTuple):
    x: int
    y: int
    width: int
    height: int
    w: int
    h: int

    @property
    def n(self):
        return (self.width // self.w) * (self.height // self.h)

    def tile(self, t):
        _check(t, self.n)
        row, column = divmod(t, self.width // self.w)
        return self.x + column * self.w, self.y + row * self.h, self.w, self.h


@dataclass(frozen=True)
class Plan:
    """Implicit optimum. All accessors use boundedly many integer operations."""

    a: int
    b: int
    K: int
    J: int = 0
    L: int = 0
    s: int = 1
    t: int = 1

    def __post_init__(self):
        s, t = self.s, self.t
        P, C, D = _sides(self.a, self.b, s, t)
        _need(
            _positive(self.K) and self.K * s + t < self.a and s + self.K * t < self.b,
            "require positive K with K*s+t < a and s+K*t < b",
        )
        _need(_zero_or_more(self.J, self.L), "negative or nonintegral period count")
        m = self.K + 1
        W = m * C + s + self.J * P
        H = m * D - t + self.L * P
        base = (C + s) * (D - t) // P + self.K * (C * D // P)
        first = base + self.J * (D - t) + self.L * W
        each = base + self.J * D
        fields = {
            "P": P,
            "C": C,
            "D": D,
            "m": m,
            "W": W,
            "H": H,
            "n": first + self.K * each,
            "count": 3 * self.K + 1,
            "first": first,
            "each": each,
        }
        for k, v in fields.items():
            object.__setattr__(self, k, v)

    @classmethod
    def from_board(cls, W, H, a, b):
        """Reject boards outside the family. This makes no feasibility claim on them."""
        _need(_positive(W, H, a, b), "positive integral walls and tile sides required")
        s, t = W % b, (-H) % a
        P, C, D = _sides(a, b, s, t)
        K, r = divmod(W * H % P, s * t)
        J, x = divmod(W - (K + 1) * C - s, P)
        L, y = divmod(H - (K + 1) * D + t, P)
        _need(not (x or y or r) and min(J, L) >= 0, "outside the stated board family")
        return cls(a, b, K, J, L, s, t)

    @property
    def sharp(self):
        """Whether the unrounded row and column profile bound is attained."""
        return (
            not self.J
            and not self.L
            and _best(self.a, self.b, self.s, 1)
            and _best(self.a, self.b, self.t, self.K)
        )

    @property
    def primitive(self):
        """Whether both price vectors are primitive."""
        a, b = self.a, self.b
        return (
            gcd(self.C // b, (self.C + self.s) // a) == 1
            and gcd(self.D // a, (self.D - self.t) // b) == 1
        )

    def grid(self, t):
        _check(t, self.count)
        i = (t + 1) // 3
        side = t - 3 * i
        C, D = self.C, self.D
        if side < 0:
            x, y, w, h = 0, i * D - self.t, i * C, D
        elif side > 0:
            x, y, w, h = (i + 1) * C + self.s, i * D, (self.K - i) * C, D
        else:
            x, y, w, h = i * C, i * D, C + self.s, D - self.t
        if x:
            x += self.J * self.P
        else:
            w += self.J * self.P
        if y:
            y += self.L * self.P
        else:
            h += self.L * self.P
        return (
            Grid(x, y, w, h, self.b, self.a)
            if side
            else Grid(x, y, w, h, self.a, self.b)
        )

    def tile(self, t):
        _check(t, self.n)
        i = 0
        if t >= self.first:
            i, t = divmod(t - self.first, self.each)
            i += 1
        for j in range(max(3 * i - 1, 0), min(3 * i + 2, self.count)):
            g = self.grid(j)
            if t < g.n:
                return g.tile(t)
            t -= g.n
        raise ArithmeticError("inconsistent tile index")

    def vacancy(self, t):
        _check(t, self.K)
        return (
            (t + 1) * self.C + self.J * self.P,
            (t + 1) * self.D - self.t + self.L * self.P,
            self.s,
            self.t,
        )

    def locate(self, x, y):
        """Return (grid number, tile number) for a unit cell, or None for a vacancy."""
        _check(x, self.W)
        _check(y, self.H)
        # A row's extent is inside its regular band with at most one
        # adjacent seam at either end. Only the neighboring index can help.
        i = max(0, (y - self.L * self.P) // self.D)
        for r in range(i, min(i + 2, self.m)):
            start = 0 if r == 0 else self.first + (r - 1) * self.each
            for j in range(max(0, 3 * r - 1), min(self.count, 3 * r + 2)):
                g = self.grid(j)
                if g.x <= x < g.x + g.width and g.y <= y < g.y + g.height:
                    k = (y - g.y) // g.h * (g.width // g.w) + (x - g.x) // g.w
                    return j, start + k
                start += g.n
        return None


class Staircase(NamedTuple):
    """One component, with its chosen disjoint strips listed by grid index."""

    reflect_x: int
    reflect_y: int
    first_row: int
    strips: tuple


class Layout(NamedTuple):
    plan: Plan
    arrays: tuple
    stairs: tuple


def _previous_smaller(x):
    s = []
    out = []
    for i, v in enumerate(x):
        while s and x[s[-1]] > v:
            s.pop()
        out.append(s[-1] if s else -1)
        s.append(i)
    return out


def _departures(p):
    """Yield disjoint zero-zero boxes as half-open slot-index rectangles.

    At a descent u to v the entries between v and u must be the later
    entries followed by the earlier entries. Monotone stacks give the
    two sides of the dividing line and the last row before the run.
    """
    m = len(p)
    pos = [0] * m
    for i, v in enumerate(p):
        pos[v] = i
    earlier_right = _previous_smaller(pos[::-1])
    later_left = _previous_smaller([-v for v in pos])
    before = _previous_smaller(p)
    for i, (u, v) in enumerate(itertools.pairwise(p)):
        if u > v:
            e = m - 1 - earlier_right[m - 1 - v]
            _need(
                e == 1 + later_left[u], "the permutation violates the Baxter condition"
            )
            yield v, e, 1 + before[i + 1], i + 1


def realize(a, b, permutation, extra_columns=None, extra_rows=None, s=1, t=1):
    """Return a minimum array list for a supplied Baxter permutation.

    Each optional sequence distributes nonnegative whole periods among
    the slots on its axis. The resulting board is layout.plan.W by
    layout.plan.H. layout.plan.grid and .tile independently describe
    the canonical increasing packing of that board. Use layout.arrays
    for the arrangement specified by the permutation.
    """
    P, C, D = _sides(a, b, s, t)
    p = tuple(permutation)
    m = len(p)
    _need(
        2 <= m < a
        and all(type(x) is int and 0 <= x < m for x in p)
        and len(set(p)) == m,
        "require a permutation of 0 through m-1, 2 <= m < a",
    )

    def cuts(extra, unit):
        vals = tuple(extra) if extra is not None else (0,) * m
        _need(len(vals) == m and _zero_or_more(*vals), "invalid period distribution")
        coords = [0]
        for v in vals:
            coords.append(coords[-1] + unit + v * P)
        return coords, sum(vals)

    X, J = cuts(extra_columns, C)
    Y, L = cuts(extra_rows, D)
    plan = Plan(a, b, m - 1, J, L, s, t)
    arrays = [
        Grid(X[j], Y[i], X[j + 1] - X[j] + s, Y[i + 1] - Y[i] - t, a, b)
        for i, j in enumerate(p)
    ]
    groups = {}
    for rx in (0, 1):
        for ry in (0, 1):
            q = p[::-1] if ry else p
            if rx:
                q = tuple(m - 1 - v for v in q)
            for left, right, bottom, top in _departures(q):
                groups.setdefault((rx, ry, bottom), []).append(len(arrays))
                if rx:
                    left, right = m - right, m - left
                if ry:
                    bottom, top = m - top, m - bottom
                arrays.append(
                    Grid(
                        X[left] + rx * s,
                        Y[bottom] - ry * t,
                        X[right] - X[left],
                        Y[top] - Y[bottom],
                        b,
                        a,
                    )
                )
    if len(arrays) != plan.count:
        raise ArithmeticError("inconsistent strip count")
    stairs = tuple(
        Staircase(rx, ry, row, tuple(ids)) for (rx, ry, row), ids in groups.items()
    )
    return Layout(plan, tuple(arrays), stairs)


def _integer(value):
    return int(value, 16 if value.lower().startswith("0x") else 10)


def _json(v):
    if type(v) is int and v.bit_length() > 2000:
        return hex(v)
    if isinstance(v, tuple):
        return [_json(x) for x in v]
    return v


def main():
    parser = argparse.ArgumentParser(
        description="Read an optimal pallet by index. Large integers may use hexadecimal 0x notation."
    )
    for name in ("W", "H", "a", "b"):
        parser.add_argument(name, type=_integer)
    q = parser.add_mutually_exclusive_group()
    for name in ("grid", "tile", "vacancy"):
        q.add_argument("--" + name, type=_integer)
    q.add_argument("--cell", nargs=2, type=_integer, metavar=("X", "Y"))
    args = parser.parse_args()
    try:
        S = Plan.from_board(args.W, args.H, args.a, args.b)
        out = {
            s: _json(getattr(S, s))
            for s in (
                "W",
                "H",
                "a",
                "b",
                "K",
                "J",
                "L",
                "s",
                "t",
                "count",
                "n",
                "sharp",
                "primitive",
            )
        }
        for name in ("grid", "tile", "vacancy"):
            t = getattr(args, name)
            if t is not None:
                out[name] = _json(getattr(S, name)(t))
        if args.cell is not None:
            out["covering_grid_and_tile"] = _json(S.locate(*args.cell))
    except (ValueError, IndexError) as exc:
        parser.error("index out of range" if isinstance(exc, IndexError) else str(exc))
    print(json.dumps(out))


if __name__ == "__main__":
    main()
