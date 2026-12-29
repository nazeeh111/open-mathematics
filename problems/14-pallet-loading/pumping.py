"""An exact large-pallet promise independent of log(a).

Input order A,B,a,b,n uses the original five positive integers. None means
outside the proved decision range. The bound itself uses no tile expansion.
"""
from math import gcd

PANEL = 10**14
C = 10**17
MATCHES = 734


def dyadic(n):
    """Largest power of two not greater than n."""
    if n <= 0:
        raise ValueError("expected a positive integer")
    return 1 << (n.bit_length() - 1)


def balance(B, H, x):
    """Least power t of two with t*t*B >= x*H."""
    m = (x * H - 1) // B
    return 1 << ((m.bit_length() + 1) // 2)


def inverse(a, b):
    """Normalized coprime 2 <= a < b. Return inverse distance, local scale and cap."""
    if not 2 <= a < b or gcd(a, b) != 1:
        raise ValueError("expected coprime 2 <= a < b")
    A = pow(a, -1, b)
    J = min(A, b - A)
    p = a * b
    N = min(a * A, p + 1 - a * A)
    D = dyadic(p // (2 * N))
    return J, N, D


def residue_product(W, H, m):
    x, y = W % m, H % m
    return min(x * y, (m - x) * (m - y))


def rounded(W, H, a, b):
    d = max(residue_product(W, H, m) for m in (a, b))
    return d + (W * H - d) % (a * b)


def threshold(W, H, a, b):
    """Sufficient for every wall-residue choice on normalized lengths."""
    J, _, _ = inverse(a, b)
    base = C * a * b
    return min(W, H) >= base and W * H >= base * base * J


def classify(A, B, a, b, n):
    if not all(type(v) is int and v > 0 for v in (A, B, a, b, n)):
        raise ValueError("five positive binary integers required")
    g = gcd(a, b)
    a, b = min(a, b) // g, max(a, b) // g
    W, H = A // g, B // g
    k = rounded(W, H, a, b)
    if n * a * b + k > W * H:
        return False
    if a == 1:
        if min(W, H) >= b:
            return True
        return n <= max((W // b) * H, (H // b) * W)
    if threshold(W, H, a, b):
        return True
    return None


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    for arg in ("A", "B", "a", "b", "n"):
        parser.add_argument(arg, type=lambda value: int(value, 0))
    print({True: "YES", False: "NO", None: "UNKNOWN"}[classify(**vars(parser.parse_args()))])
