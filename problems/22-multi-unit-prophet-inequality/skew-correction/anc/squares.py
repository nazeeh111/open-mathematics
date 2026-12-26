"""Verify polynomial estimates for the normalized Gaussian derivatives."""

from fractions import Fraction as Q
from math import factorial
from pathlib import Path


class P:
    def __init__(self, a):
        if isinstance(a, P):
            a = a.a
        if not isinstance(a, list):
            a = [a]
        self.a = list(map(Q, a))
        while len(self.a) > 1 and not self.a[-1]:
            self.a.pop()

    def __add__(self, b):
        a = P(b).a
        return P(
            [
                (a[i] if i < len(a) else 0) + (self.a[i] if i < len(self.a) else 0)
                for i in range(max(len(a), len(self.a)))
            ]
        )

    __radd__ = __add__

    def __neg__(self):
        return P([-x for x in self.a])

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        a = P(b).a
        out = [0] * (len(a) + len(self.a) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(self.a):
                out[i + j] += x * y
        return P(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        return self * self ** (n - 1) if n else P(1)

    def __truediv__(self, b):
        return self * (Q(1) / b)


t = P([0, 1])
H = [P(1), -t]
for n in range(1, 5):
    H.append(-t * H[-1] - n * H[-2])


def bounds():
    for s in (1, -1):
        tag = "p" if s == 1 else "m"
        yield "third_" + tag, s * H[3], Q(56, 100)
        yield "upper_" + tag, H[2] + s * H[5] / 27, Q(22, 100)
        yield "lower_" + tag, -H[2] + s * H[5] / 27, Q(43, 100)
        yield "leading_" + tag, Q(1, 2) + (6 * t + s * H[3]) / 21, Q(26, 100)
        yield "low1_" + tag, (2 * t + s * H[3]) ** 2, 288 * Q(15, 1000)
        yield "low3_" + tag, (6 * t + s * H[3]) ** 2, 288 * Q(57, 1000)


def expoly(d):
    return sum(((t * t / 2) ** i / factorial(i) for i in range(d + 1)), P(0))


def decompose(home):
    rows = (home / "squares.txt").read_text(encoding="ascii").splitlines()
    assert len(rows) == 12
    for line, (tag, pol, bound) in zip(rows, bounds()):
        name, n, d, *raw = line.split()
        assert name == tag
        n, d = int(n), int(d)
        assert 3 <= n <= 5 and d > 0 and len(raw) == 2 * n + 1
        a = [Q(int(x), d) for x in raw]
        u, v = P(a[: n + 1]), P(a[n + 1 :])
        r = bound * expoly(n) - Q(2, 5) * pol - u**2 - t * v**2
        if min(r.a) < 0:
            raise ArithmeticError(name)
        assert (r + u**2 + t * v**2 + Q(2, 5) * pol - bound * expoly(n)).a == [0]
        yield name, n, u, v, r, bound


if __name__ == "__main__":
    for label, n, u, v, r, q in decompose(Path(__file__).resolve().parent):
        print(label, n, q, len(r.a), min(r.a))
