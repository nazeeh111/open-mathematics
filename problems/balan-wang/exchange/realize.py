"""Generate approximate real Fourier rows for the ideal weights.

Use the integer weight enclosures for the ideal design and re-certify
rounded rows separately. Float trigonometry is only for implementation.
"""

import argparse
from math import cos, pi, sin, sqrt
import sys

from weights import bracket, check


def realize(n, m, criterion):
    check(criterion in ("2", "infinity"), "unknown criterion")
    table = bracket(n, m, 20 + n)
    w = table["weights_" + criterion]
    total = sum(a + b for a, b in w)
    check(all(a > 0 for a, b in w) and w == w[::-1], "weight symmetry and positivity")
    root = [sqrt((a + b) / total) for a, b in w]
    check(min(root) > 0, "weight underflow")
    for i in range(n):
        row = [root[m // 2]] if m % 2 else []
        for j in range((m + 1) // 2, m):
            angle = 2 * pi * i * (j - (m - 1) / 2) / n
            row.extend((sqrt(2) * root[j] * cos(angle), sqrt(2) * root[j] * sin(angle)))
        yield row


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int)
    p.add_argument("m", type=int)
    p.add_argument("criterion", choices=("2", "infinity"))
    args = p.parse_args()
    for row in realize(**vars(args)):
        print(",".join(format(v, ".17g") for v in row), file=sys.stdout)
