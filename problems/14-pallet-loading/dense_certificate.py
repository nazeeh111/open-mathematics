"""Two-bit certificates for the theorems of dense-checkerboards.tex.

Call certify(A,B,a,b,n) on five positive original integers. A returned
two-character binary string is an affirmative certificate. None means
outside these sufficient conditions. verify(*args, code) checks it and
read(*args, code, index) gives one tile at a zero-based index. Separately,
refutes(*args) tests the area and necessary bound. Failed tests in both
directions leave the question open. No instance lists are generated.
"""
from math import gcd
from typing import NamedTuple


class _Data(NamedTuple):
    g: int
    W: int
    H: int
    N: int
    k: int
    ell: int
    h: int
    c: int
    d: int
    t: int
    p: int
    q: int
    eta: int
    theta: int
    s: int


_CODES = ("00", "01", "10", "11")


def _data(A, B, a, b, n, code):
    if type(code) is not str or code not in _CODES:
        return None
    if any(type(x) is not int or x <= 0 for x in (A, B, a, b, n)):
        return None
    if code[0] == "1":
        A, B = B, A
    if code[1] == "1":
        a, b = b, a
    g = gcd(a, b)
    W, H, a, b = A // g, B // g, a // g, b // g
    P = a * b
    N, t = divmod(W * H, P)
    if not (0 < n <= N and 1 <= t < min(a, b) - 1):
        return None
    eta = 1 if W % a == 1 else -1
    theta = 1 if H % b == b - 1 else -1
    if (W - eta) % a or (H + theta) % b:
        return None
    U = pow(b, -1, a)
    p = (W - b * (W * U % a)) // P
    q = (H - a * (H * pow(a, -1, b) % b)) // P
    if min(p, q) < 0:
        return None
    h, s = (U, 1) if 2*U < a else (a-U, -1)
    ell = (b*h - s) // a
    if not (0 < 2*ell < b and 0 < 2*h < a):
        return None
    k = (b+ell-1) // ell
    c, d = k*ell-b, k*h-a
    if not (k >= 3 and 0 < c < ell and 0 < d < h and t*c < b and t*d < a):
        return None
    return _Data(g, W, H, N, k, ell, h, c, d, t, p, q, eta, theta, s)


def _suffices(z):
    k, p, q = z.k, z.p, z.q
    r = k - 1
    m = z.t // k
    for x, y in ((p, q), (q, p)):
        if (x >= 4*k and y >= 33*k and
                2*r*r*m <= k*k*(x-4*k)*(y-33*k)):
            return True
    # Theorem 1.2, optionally followed by one sign cut per changed sign.
    e = (z.eta != z.s) + (z.theta != z.s)
    i, ix = divmod(p+3-e, 2*r)
    j, jx = divmod(q+3-e, 2*r)
    M, N = i-1, j-1
    return (ix == jx == 0 and min(M, N) >= 1 and
            z.t == k*(2*k*k*M*N-k*(M+N)+1)+2)


def verify(A, B, a, b, n, code):
    """Check the full hypotheses in exactly the orientation specified."""
    z = _data(A, B, a, b, n, code)
    return z is not None and _suffices(z)


def certify(A, B, a, b, n):
    """Return an affirmative certificate, or None if unsupported."""
    for code in _CODES:
        if verify(A, B, a, b, n, code):
            return code
    return None


def read(A, B, a, b, n, code, index):
    """Read an original-scale tile as (x,y,width,height)."""
    z = _data(A, B, a, b, n, code)
    if z is None or not _suffices(z):
        raise ValueError("Unverified certificate.")
    if type(index) is not int or not 0 <= index < n:
        raise IndexError(index)
    from dense_glue import construct
    R = construct(z.k, z.ell, z.h, z.c, z.d, z.t, z.p, z.q, z.eta, z.theta)
    if (R.W, R.H, R.n) != (z.W, z.H, z.N):
        raise ArithmeticError("Geometry mismatch.")
    x, y, w, h = R.tile(index)
    if code[0] == "1":
        x, y, w, h = y, x, h, w
    return tuple(z.g*v for v in (x, y, w, h))


def refutes(A, B, a, b, n):
    """True only for a proved negative instance. False is inconclusive."""
    if any(type(x) is not int or x <= 0 for x in (A, B, a, b, n)):
        raise ValueError("Five positive integers required.")
    g = gcd(a, b)
    N = (A//g)*(B//g) // ((a//g)*(b//g))
    if n != N:
        return n > N
    for code in _CODES:
        z = _data(A, B, a, b, n, code)
        if z is None:
            continue
        k, p, q = z.k, z.p, z.q
        r, m = k-1, z.t//k
        if 8*k*r*r*m >= k**3*(2*p+3)*(2*q+3)+16*r:
            return True
    return False
