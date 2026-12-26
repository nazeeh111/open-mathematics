"""Sanity tests of the homogeneous-to-affine transfer on actual matrices.
Adapted from cubic/matrix.py.
"""

from itertools import product
from random import Random


def mv(a, x, p=5):
    return tuple(sum(u * v for u, v in zip(row, x, strict=True)) % p for row in a)


def invertible(a):
    b = [list(row) for row in a]
    for i in range(len(b)):
        j = next((k for k in range(i, len(b)) if b[k][i]), None)
        if j is None:
            return False
        b[j], b[i] = b[i], b[j]
        v = b[i]
        for k in range(i + 1, len(b)):
            w = b[k]
            if w[i]:
                b[k] = [(v[i] * x - w[i] * y) % 5 for x, y in zip(w, v, strict=True)]
    return True


def change(a, u, v, c):
    t = tuple((s - b) % 5 for s, b in zip(mv(a, u), v, strict=True))
    return tuple(((r[0] + c * d) % 5, *r[1:]) for r, d in zip(a, t, strict=True))


def check(a, u, v, c, z):
    d = pow(c * z[0], -1, 5)
    x = tuple((b + d * w) % 5 for b, w in zip(u, z, strict=True))
    return verify(a, u, v, x)


def verify(a, u, v, x):
    y = mv(a, x)
    if any(i == j for i, j in zip(x + y, u + v, strict=True)):
        raise ArithmeticError((a, u, v, x, y))
    return x


def small():
    pts = list(product(range(5), repeat=2))
    torus = [x for x in pts if min(x) > 0]
    good = {
        a: [z for z in torus if min(mv(a, z)) > 0]
        for a in product(pts, repeat=2)
        if invertible(a)
    }
    count = 0
    for a in good:
        for v in pts:
            u = (0, 0)  # all assignments reduce to these by translation
            cs = [(c, change(a, u, v, c)) for c in range(1, 5)]
            if sum(b in good for c, b in cs) < 3:
                raise ArithmeticError(cs)
            c, b = next((c, b) for c, b in cs if b in good)
            check(a, u, v, c, good[b][0])
            count += 1
    if (len(good), count) != (480, 12000):
        raise ArithmeticError(count)
    if any(min(mv(((1, 1), (1, 2)), x, 3)) > 0 for x in product((1, 2), repeat=2)):
        raise ArithmeticError("failed negative control")
    print(
        "Order two",
        len(good),
        "matrices,",
        count,
        "translated affine cases, ternary failure detected",
    )


def large():
    rng = Random(27052026)
    n = 27
    zero = (0,) * n

    def vector(a=0):
        return tuple(rng.randrange(a, 5) for _ in range(n))

    done = 0
    while done < 32:
        a = tuple(vector() for _ in range(n))
        if not invertible(a):
            continue
        for u, v in [(zero, zero), (vector(), vector())]:
            c, b = next(
                (c, b) for c in range(1, 5) if invertible(b := change(a, u, v, c))
            )
            z = next((z for _ in range(100000) if min(mv(b, z := vector(1))) > 0), None)
            if z is None:
                raise ArithmeticError("sample search exhausted")
            x = check(a, u, v, c, z)
            if u == zero and v == zero:
                # Test the original assertion also before rescaling.
                if 0 in z or 0 in mv(a, z):
                    raise ArithmeticError((a, z))
            wrong = (x[0], *u[1:])
            try:
                verify(a, wrong, v, x)
            except ArithmeticError:
                continue
            raise ArithmeticError("a forbidden first entry was accepted")
        done += 1
    print("Order 27", done, "matrices, original and affine witnesses verified")


if __name__ == "__main__":
    small()
    large()
