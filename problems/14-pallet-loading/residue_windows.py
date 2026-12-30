"""Residue windows for identical rectangles, with arithmetic and four-grid witnesses.

All public decisions take the original, positive integers A, B, a, b, n.
A None result leaves the question open. The two wall orders are both tested.
The proofs are in residue-windows.tex.
"""

from dataclasses import dataclass, fields
from itertools import combinations
from math import gcd

from central_hits import _minimum


def _positive(*numbers):
    if not all(type(x) is int and x > 0 for x in numbers):
        raise ValueError("positive integers required")


def _sites(E, k, q, L, tau, ell):
    """The six possible evaluations of the piecewise quadratic.

    Each triple contains u and a fraction giving v. Duplicates are harmless.
    """
    for v in (2, k + 1):
        stop = min(q, (E - tau*v)//L)
        if stop >= 0:
            yield 0, v, 1
            yield stop, v, 1
    last = min(q, (E - 2*tau)//L)
    bend = (E - (k + 1)*tau)//L
    if bend >= 0:
        vertex = (E - ell*k*tau + L)//(2*L)
        u = max(0, min(q, bend, vertex))
        yield u, E - L*u, tau
    u = max(0, bend + 1)
    if u <= last:
        yield u, E - L*u, tau


def _margin(c, E, k, q, L, tau, P, ell, u, t, r):
    """The left side minus the right side at v=t/r, multiplied by k*r*r."""
    return ((c*r - k*u*t)*((P - E + L*u)*r + tau*t)
            - ell*k*(q-u)*P*min(k*r, t-r)*r)


def capacity(c, E, k, q, L, tau, P, ell):
    """The window criterion with the two preliminary inequalities."""
    U = (E - 2*tau)//L
    if P <= E - 2*tau or c <= k*(q + U):
        return False
    return all(_margin(c, E, k, q, L, tau, P, ell, *p) > 0
               for p in _sites(E, k, q, L, tau, ell))


@dataclass(frozen=True)
class Plan:
    W: int
    H: int
    a: int
    b: int
    k: int
    z: int
    L: int
    tau: int
    beta: int
    q: int
    ell: int
    w: int
    s: int
    flip: bool

    @property
    def excess(self):
        return self.k*self.w*self.tau + self.s - 1

    @property
    def upper(self):
        D, F = -self.W % self.b, -self.H % self.b
        return (self.W*self.H - D*F - self.b*(self.excess+1))//(self.a*self.b)

    @property
    def corner(self):
        """Return (t, K, j) of the four-grid criterion or None."""
        k, q, a, b = self.k, self.q, self.a, self.b
        if self.beta != q*k:
            return None
        t, rem = divmod((self.z+2*q*k+1)*self.s - 1, q*self.L)
        if rem or t < 2*k:
            return None
        Q = (self.W + self.ell*a + self.w*self.L + self.s)//b
        j, rem = divmod(Q - 2*k*self.w - t, a)
        if rem or j < 0:
            return None
        return t, (k*b - self.L)//a, j

    @property
    def long(self):
        return self.b >= 4*self.a**3 and self.W >= 800*self.a**4*self.b

    @property
    def exact(self):
        return self.long or self.corner is not None


def _read(W, H, a, b, flip):
    if not 2 <= a < b <= min(W, H):
        return None
    D, F = -W % b, -H % b
    beta = H*pow(b, -1, a) % a
    m = (H+F)//b - beta
    ell, offset = divmod(D, a)
    if not (offset and F > 0 and 1 <= beta < m <= a):
        return None
    L, k = _minimum(b, a, beta)
    tau, z = _minimum(-b, a, m-1)
    if not (k <= beta < z and L > k*tau and a == z*L + k*tau):
        return None
    q, rem = divmod(m-z, k)
    if q < 1 or rem or F != q*L-tau:
        return None
    w, s = divmod(offset, L)
    if k*w < 2 or not 1 <= s <= tau:
        return None
    plan = Plan(W, H, a, b, k, z, L, tau, beta, q, ell, w, s, flip)
    E = plan.excess
    P = (a-k*offset)//k
    U = (E-2*tau)//L
    if b <= D+F+E or z < k*(2*q+U) or not capacity(z-beta, E, k, q, L, tau, P, ell):
        return None
    return plan


def bounds(A, B, a, b):
    """Return the stronger normalized upper bound, if either order matches."""
    _positive(A, B, a, b)
    g = gcd(a, b)
    u, v = sorted((a//g, b//g))
    W, H = A//g, B//g
    out = (_read(W,H,u,v,False), _read(H,W,u,v,True))
    return min((p for p in out if p is not None),
               key=lambda p: (p.upper, not p.exact, p.corner is None), default=None)


def decide(A, B, a, b, n):
    """Return True, False or None. Failure to match gives no decision."""
    _positive(n)
    plan = bounds(A, B, a, b)
    if plan is None:
        return None
    if n > plan.upper:
        return False
    return True if plan.exact else None


def verify(A, B, a, b, n, plan):
    """Check an affirmative arithmetic record against the five original inputs."""
    _positive(A, B, a, b, n)
    if type(plan) is not Plan or any(type(getattr(plan,f.name,None)) is not f.type
                                     for f in fields(Plan)):
        return False
    return plan == bounds(A, B, a, b) and plan.exact and n <= plan.upper


def verify_grids(A, B, a, b, n, grids):
    """Check physical six-field rectangles without expanding the tiles."""
    _positive(A, B, a, b, n)
    if type(grids) not in (tuple, list) or not 1 <= len(grids) <= 4:
        return False
    records = tuple(grids)
    boxes, total = [], 0
    for item in records:
        if (type(item) is not tuple or len(item) != 6
                or any(type(x) is not int for x in item)):
            return False
        x, y, u, v, columns, rows = item
        if min(x, y) < 0 or min(columns, rows) < 1 or (u,v) not in ((a,b),(b,a)):
            return False
        r, t = x + u*columns, y + v*rows
        if r > A or t > B:
            return False
        boxes.append((x,y,r,t))
        total += columns*rows
    for (x,y,r,t), (X,Y,R,T) in combinations(boxes,2):
        if not (r <= X or R <= x or t <= Y or T <= y):
            return False
    return n <= total


def grids(A, B, a, b):
    """Physical (x, y, tile width, tile height, columns, rows) on the four-grid branch."""
    plan = bounds(A, B, a, b)
    if plan is None or plan.corner is None:
        return None
    g = gcd(a,b)
    t, K, j = plan.corner
    k, q, w, z = plan.k, plan.q, plan.w, plan.z
    u, v = plan.a, plan.b
    r, m = (w+1)*K - plan.ell, k*(w-1) + t
    beta = plan.beta
    alpha = q*K + (z*v + plan.tau)//u
    W, H = plan.W - j*u*v, plan.H
    data = [(0,0,v,u,m,q*K),
            (W-r*u,0,u,v,r+j*v,beta),
            (W-m*v,beta*v,v,u,m+j*u,alpha),
            (0,H-(z+beta)*v,u,v,r,z+beta)]
    if plan.flip:
        data = [(y,x,t,w,l,c) for x,y,w,t,c,l in data]
    out = tuple((g*x,g*y,g*w,g*t,c,l) for x,y,w,t,c,l in data)
    if not verify_grids(A, B, a, b, plan.upper, out):
        raise ArithmeticError("failed to restore the four grids")
    return out
