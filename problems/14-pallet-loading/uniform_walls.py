"""Decision on the uniform large-wall promise, with arbitrary tile shape.

The five input values are the original integral board, tile and requested
count. The argument for YES uses a bounded-reserve construction. None is an
inconclusive result. No positive answer relies on incomplete search.
"""
from math import gcd


UNIFORM = 10**23


def _normalized(A, B, a, b, n):
    if not all(type(v) is int and v > 0 for v in (A, B, a, b, n)):
        raise ValueError("five positive integers required")
    g = gcd(a, b)
    return A//g, B//g, min(a, b)//g, max(a, b)//g


def _least(W, H, a, b):
    def product(m):
        x, y = W % m, H % m
        return min(x*y, (m-x)*(m-y))
    d = max(product(a), product(b))
    return d + (W*H-d) % (a*b)


def classify(A, B, a, b, n):
    """Return True, False or None for outside the proved decision ranges."""
    W, H, a, b = _normalized(A, B, a, b, n)
    p = a*b
    K = W*H - n*p
    if K < _least(W, H, a, b):
        return False
    if a == 1:
        if min(W,H) < b:
            return n <= max(W*(H//b), H*(W//b))
        return True
    if not K and min(W, H) >= p:
        return True
    size = UNIFORM*p
    demand = (p+K-1)//K if K else 1
    if min(W, H) >= size and W*H >= size*size*demand:
        return True
    return None


def interval(A, B, a, b):
    """Guaranteed lower and upper optimum counts on the two-large-wall promise."""
    W, H, a, b = _normalized(A, B, a, b, 1)
    p = a*b
    if min(W, H) < UNIFORM*p:
        raise ValueError("outside the two-large-wall promise")
    k = _least(W, H, a, b)
    upper = (W*H-k)//p
    if classify(W, H, a, b, upper):
        return upper, upper
    return upper-1, upper


if __name__ == "__main__":
    from argparse import ArgumentParser
    options = ArgumentParser(description=__doc__)
    for key in ("A", "B", "a", "b", "n"):
        options.add_argument(key, type=lambda t: int(t, 0))
    print({True: "YES", False: "NO", None: "UNKNOWN"}[classify(**vars(options.parse_args()))])
