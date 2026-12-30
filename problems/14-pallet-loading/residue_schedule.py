"""A direct two-offset schedule at three levels, beyond R=2z-1.

Inputs are five original positive integers A, B, a, b, n. The response
is a Plan for a verified ordinary packing, False for an exclusion,
and None for an inconclusive test. With fractional=True all exclusions
also rule out the requested fractional weight.

Requires crossing_times.py and its companion arithmetic modules.
The two-bit positive certificate gives the wall and tile permutations.
Coordinates use a lower-left origin. Index the tiles from one.
"""

from fractions import Fraction
from math import gcd

import crossing_times as times


def bounds(z, h, d):
    """Lower and constructive thresholds on d*Lambda for D=z-h>2h."""
    if (any(type(n) is not int for n in (z,h,d)) or
            not (0 < 3*h < z and d > 0)):
        raise ValueError("Require 0 < 3h < z and positive d")
    q, r = divmod(2*(z-h)-1, 3)
    low = (d*z+1)//2
    return low, max(low, d*q+(d*r+1)//2)


class Table(times.BalancedTable):
    """Index the blocks of the new schedule using the old sparse cell rule."""

    def __init__(self, z, h, d):
        self.d, self.h, self.z = d, h, z
        self.budget = bounds(z,h,d)[1]
        if gcd(z,h) != 1:
            raise ValueError("Need coprime z,h")
        self.R = 2*z-h
        self.T = 3*self.R-z
        k = self.budget//d
        self.first = max(z-k, 2*h+1)
        self.last_single = min(k+h,z-h-1)

    def _sum(self, k):
        if type(k) is not int or not 0 <= k <= self.z:
            raise IndexError(k)
        if k == 0 or k == self.z:
            return 0
        lo = self.first-self.h
        return lo+(-k*self.h-lo)%self.z

    def state(self, k):
        """Pair just after k blocks. The entries may have denominator d."""
        s = self._sum(k)
        if s <= self.last_single:
            return 0,s
        d = self.d
        top = max(d*self.z-self.budget, (s*d+1)//2, d*s-self.budget)
        if top%d == 0:
            return s-top//d,top//d
        return Fraction(d*s-top,d), Fraction(top,d)

    def start(self, k):
        """Number of table columns before block k, including the last sentinel."""
        s = self._sum(k)
        finished = (k*self.R-s)//self.z
        levels = 0 if s == 0 else 1 if s <= self.last_single else 3
        return (finished*self.T + levels*self.R - s)//self.R

    def block(self, k):
        if type(k) is not int or not 0 <= k < self.z:
            raise IndexError(k)
        return super().block(k)


class _Layout(times._BlockPacking):
    def __init__(self, plan):
        # Reuse the band lengths, cut formulas and one-based tile search.
        super().__init__(plan)
        z = 3*plan.R-plan.T
        self.table = Table(z, 2*z-plan.R, plan.d)


class Plan(times.Certificate):
    __slots__ = ()

    def layout(self):
        """Use only for a plan accepted against the requested inputs."""
        return _Layout(self)


def decide(A, B, a, b, n, *, fractional=False):
    """Try the four choices of axis and tile orders, without a loop over the bands."""
    if not times._inputs(A,B,a,b,n) or type(fractional) is not bool:
        raise ValueError("Five positive integers and optional Boolean required")
    for p, strict in times._plans(A,B,a,b,n):
        if not 2*p.R < p.T < 3*p.R:
            continue
        z = 3*p.R - p.T
        h = 2*z - p.R
        if not 0 < 3*h < z:
            continue
        low, high = bounds(z,h,p.d)
        num = p.a*p.b-p.d*p.R*p.Z
        # d*Lambda equals num/Z. The two thresholds are integers.
        if num >= high*p.Z:
            return Plan(*p[:-1], "residues")
        if fractional and not strict:
            continue
        if num < low*p.Z:
            return False
        if times.increment_test(p.R,p.m0,p.n0,p.e,p.b):
            stronger = (p.d*(3*z-4*h)+4)//5
            if num < stronger*p.Z:
                return False
    return None


def verify(A, B, a, b, n, plan):
    if (not times._inputs(A,B,a,b,n) or type(plan) is not Plan or len(plan) != 14 or
            any(type(t) is not int for t in plan[:12]) or
            type(plan.transpose) is not bool or type(plan.method) is not str):
        return False
    return plan == decide(A,B,a,b,n)


def encode(A, B, a, b, n, plan):
    """Canonical pair of bits. First swap the walls, then swap the tile sides."""
    if not verify(A,B,a,b,n,plan):
        raise ValueError("This plan does not certify the request")
    return str(int(plan.transpose)) + str(int(plan.a*plan.scale != a))


def read(A, B, a, b, n, bits):
    """Decode and verify a positive record, or return None."""
    if (not times._inputs(A,B,a,b,n) or type(bits) is not str or
            len(bits) != 2 or set(bits)-{"0","1"}):
        return None
    p = decide(A,B,a,b,n)
    if not p or bits != encode(A,B,a,b,n,p):
        return None
    return p
