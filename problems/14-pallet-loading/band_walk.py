"""Two sizes of packets on a line of bands.

A forward operation moves k equal phases forward by one. A return
moves r equal phases backward by one. These tests give the same answer
with or without requiring the moving bands to be consecutive.
"""
from dataclasses import dataclass, fields
from math import gcd

from thin import floor_sum


def _allowed(k, m, n, steps):
    """Do the indicated rotation residues all lie in [0,n]?"""
    return floor_sum(steps+1, m, k, m-n-1) == floor_sum(steps+1, m, k, 0)


def _need(i, a, x):
    return i*x if i >= 0 else -i*(a-x)


@dataclass(frozen=True)
class Route:
    """A pair of extras, an optional closed walk and a path to the goal."""
    a: int
    bands: int
    k: int
    r: int
    forward: int
    backward: int
    goal: int
    u: int
    v: int
    cycle: int

    @property
    def unit(self):
        return gcd(self.k, self.r)

    @property
    def modulus(self):
        return (self.k+self.r)//self.unit

    @property
    def spare(self):
        return (self.forward-_need(self.u, self.a, self.goal)
                - self.cycle*(self.r//self.unit),
                self.backward-_need(self.v, self.a, self.goal)
                - self.cycle*(self.k//self.unit))

    @property
    def turns(self):
        return (sum(t != 0 for t in self.spare) +
                (self.modulus if self.cycle else 0) + abs(self.u)+abs(self.v))

    def turn(self, i):
        """Return (N, P, begin, extent, delta, cut, phase).

        N and P are forward and backward costs already consumed.
        Before this turn the first cut bands have the indicated phase.
        The remaining ones have phase zero. The consecutive packet
        starting at begin moves by the signed amount delta.
        """
        if type(i) is not int or not 0 <= i < self.turns:
            raise IndexError(i)
        s, t = self.spare
        if s:
            if i == 0:
                return 0, 0, 0, self.k, s, 0, 0
            i -= 1
        if t:
            if i == 0:
                return s, 0, 0, self.r, -t, 0, 0
            i -= 1
        m, d = self.modulus, self.unit

        def rotate(step, direction, phase, level):
            down = max(0, (i*step-level+m-1)//m) if level >= m-1 else i*step//m
            cut = i*step-down*m
            nxt = cut+step
            if nxt > level:
                nxt -= m
            if not 0 <= nxt <= level:
                raise ArithmeticError("a rotated endpoint is absent")
            up = i-down
            n, p = (up, down) if direction > 0 else (down, up)
            z = phase if nxt > cut else -phase
            return (s+n*abs(phase), t+p*abs(phase), min(nxt, cut)*d,
                    abs(nxt-cut)*d, z, cut*d, phase % self.a)

        if self.cycle:
            if i < m:
                return rotate(self.k//d, 1, self.cycle, m-1)
            s += self.cycle*(self.r//d)
            t += self.cycle*(self.k//d)
            i -= m
        K, R = self.k//d, self.r//d
        if self.u >= 0 and self.v >= 0:
            return rotate(K, 1, self.goal, self.bands//d)
        if self.u <= 0 and self.v <= 0:
            return rotate(R, -1, self.goal-self.a, self.bands//d)
        if not self.u > 0 > self.v:
            raise ArithmeticError("inconsistent path orientation")
        n, p = min(i, self.u), max(0, i-self.u)
        cut = n*self.k+p*self.r
        size, change = ((self.k, self.goal) if i < self.u
                        else (self.r, self.goal-self.a))
        return (s+n*self.goal, t+p*(self.a-self.goal), cut, size, change, cut, self.goal)


def route(a, bands, k, r, forward, backward, goal):
    """Decide the exact two budgets. None means no such sequence exists."""
    if (not all(type(j) is int for j in (a, bands, k, r, forward, backward, goal))
            or min(a, k, r) <= 0 or max(k, r) > bands or not 0 <= goal < a
            or min(forward, backward) < 0):
        raise ValueError("expected valid sizes, nonnegative budgets and a residue")
    d = gcd(k, r)
    K, R, n = k//d, r//d, bands//d
    m = K+R
    if goal and bands % d:
        return None

    def build(u, v, t):
        p = Route(a, bands, k, r, forward, backward, goal, u, v, t)
        return p if all(x >= 0 and x % a == 0 for x in p.spare) else None

    if n < m-1:
        if not goal:
            return build(0, 0, 0)
        length = n*pow(K, -1, m) % m
        v = length*K//m
        u = length-v
        if _allowed(K, m, n, length):
            return build(u, v, 0)
        if _allowed(R, m, n, m-length):
            return build(u-R, v-K, 0)
        return None

    # For a zero target the chosen path is empty.
    u = n*pow(K, -1, R) % R if goal else 0
    v = (K*u-n)//R if goal else 0
    # x*R + y*K = 1. A full rotation costs R forward and K backward.
    x = pow(R, -1, K)
    y = (1-x*R)//K
    t = (x*(forward-u*goal)+y*(backward-v*goal)) % a
    if not goal:
        return build(0, 0, t)

    def try_index(j):
        return build(u+j*R, v+j*K, (t-goal*j) % a)

    top = max(0, -(v//K))
    for j in (-1, top):
        result = try_index(j)
        if result is not None:
            return result
    if not top:
        return None
    # The forward requirement increases weakly on the middle interval,
    # the backward one decreases weakly there. Try the last eligible j.
    lo, hi = -1, top
    while hi-lo > 1:
        j = (lo+hi)//2
        if goal*(u+j*R)+((t-goal*j) % a)*R <= forward:
            lo = j
        else:
            hi = j
    return try_index(lo) if lo >= 0 else None


def verify_route(a, bands, k, r, forward, backward, goal, plan):
    """Check the canonical witness by arithmetic alone."""
    return (type(plan) is Route
            and all(type(getattr(plan, field.name)) is int for field in fields(Route))
            and plan == route(a, bands, k, r, forward, backward, goal))
