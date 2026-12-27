"""Verify finite-field line certificates without importing the construction.

Certify the field by finding a cycle through all nonzero classes. For the small
cases, also compute the two losses directly on the integer conference matrix.
The --matrix-through limit can be raised at the cost of cubic elimination.
"""

import json
from argparse import ArgumentParser
from collections import Counter
from math import gcd, isqrt
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def distinct(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate key")
    return obj


def exact(a, b):
    return json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)


class Field:
    def __init__(self, p, f):
        self.p = p
        require(
            type(f) is list
            and len(f) > 2
            and f[-1] == 1
            and all(type(v) is int and 0 <= v < p for v in f),
            "polynomial",
        )
        self.r = len(f) - 1
        self.q = p**self.r
        self.poly = sum(f[i] * p**i for i in range(self.r))
        # A monic polynomial defines a ring of dimension r. If all nonzero
        # vectors occur in a cycle of powers then it is a field.
        for z in range(2, self.q):
            orbit = [1]
            y = z
            while y > 1 and len(orbit) < self.q - 1:
                orbit.append(y)
                y = self.mul(y, z)
            if y == 1 and len(orbit) == self.q - 1 and len(set(orbit)) == self.q - 1:
                self.chi = [0] * self.q
                for j, x in enumerate(orbit):
                    self.chi[x] = (-1) ** j
                break
        else:
            raise ArithmeticError("not a field")

    def add(self, x, y, t=1):
        v = 0
        k = 1
        while x or y:
            v += k * ((x + t * y) % self.p)
            k *= self.p
            x //= self.p
            y //= self.p
        return v

    def mul(self, x, y):
        a = 0
        while y:
            a = self.add(a, x, y % self.p)
            y //= self.p
            b, x = divmod(x * self.p, self.q)
            x = self.add(x, self.poly, -b)
        return a

    def frob_trace(self):
        # Sum Frobenius iterates on the basis vectors.
        v = []
        for i in range(self.r):
            x = self.p**i
            a = 0
            for _ in range(self.r):
                a = self.add(a, x)
                y = 1
                for _ in range(self.p):
                    y = self.mul(y, x)
                x = y
            require(a < self.p, "trace out of base field")
            v.append(a)
        require(any(v), "zero trace")
        return v


def rank(A):
    """Exact integer row elimination with content removal."""
    r = 0
    for k in range(len(A[0])):
        i = next((j for j in range(r, len(A)) if A[j][k]), None)
        if i is None:
            continue
        A[i], A[r] = A[r], A[i]
        t = A[r][k]
        for j in range(r + 1, len(A)):
            a = A[j][k]
            if a:
                row = [t * x - a * y for x, y in zip(A[j][k:], A[r][k:], strict=True)]
                g = gcd(*row)
                A[j][k:] = [x // g for x in row] if g else row
        r += 1
        if r == len(A):
            break
    return r


def losses(F, B):
    """Kernel dimensions of sqrt(q) I +/- C_B on the selected row set."""
    q = F.q
    t = isqrt(q)
    if t * t == q:
        return sorted(
            len(B)
            - rank(
                [[t if i == j else sign * F.chi[F.add(i, j, -1)] for j in B] for i in B]
            )
            for sign in (-1, 1)
        )
    # The opposite eigenvalues have the same multiplicity by conjugacy.
    # ker(q I-C_B^2) is ker(C_{B^c,B}), with infinity included.
    H = sorted(set(range(q)) - set(B))
    A = [[1] * len(B)] + [[F.chi[F.add(i, j, -1)] for j in B] for i in H]
    nullity = len(B) - rank(A)
    require(nullity % 2 == 0, "Galois pairing")
    return [nullity // 2] * 2


# Guaranteed and, when reported in the paper, exact rank losses.
TABLE = {
    9: ([0, 1], [0, 1]),
    25: ([0, 2], [0, 2]),
    81: ([2, 4], [4, 4]),
    125: ([6, 6], [6, 6]),
    625: ([24, 29], [24, 49]),
    729: ([28, 32], [41, 41]),
    2197: ([84, 84], None),
    3125: ([134, 134], None),
}


def verify(record, through=125, table=False):
    require(
        type(record) is dict
        and set(record)
        == {
            "p",
            "r",
            "modulus",
            "trace",
            "cosets",
            "defects",
            "counts",
            "base",
            "block",
        },
        "header",
    )
    p, r = record["p"], record["r"]
    require(
        type(p) is int and p >= 3 and all(p % k for k in range(2, isqrt(p) + 1)), "base"
    )
    F = Field(p, record["modulus"])
    q = F.q
    require(type(r) is int and r == F.r and q % 4 == 1, "exponent or congruence")
    w = F.frob_trace()
    require(exact(record["trace"], w), "trace")

    def trace(x):
        return sum(t * (x // p**i) for i, t in enumerate(w)) % p

    m = (q + 1) // 2
    k = p // 2 + int(r == 2)
    I = [i for i in range(q) if trace(i) < k]
    B = record["block"]
    require(
        exact(I, record["base"]) and exact(k, record["cosets"]) and len(I) * p == k * q,
        "cosets",
    )
    require(
        type(B) is list
        and len(B) == m
        and all(type(i) is int and 0 <= i < q for i in B)
        and sorted(set(B)) == B,
        "half",
    )
    require(set(B) <= set(I) if r == 2 else set(I) <= set(B), "containment")
    result = []
    counts = []
    for sign in [1, -1]:
        lengths = [
            sum(sign * F.chi[x] >= 0 for x in range(j, j + p)) for j in range(0, q, p)
        ]
        require(sum(lengths) == m, "spectral dimension")
        counts.append(sorted(Counter(lengths).items()))
        result.append(min(m, len(I)) - sum(min(k, n) for n in lengths))
    result.sort()
    require(
        exact(counts, record["counts"]) and exact(result, record["defects"]),
        "line counts",
    )
    require(
        result[-1] > 0
        and (r == 2 or result[0] > 0 and 10**6 * result[0] ** 2 * p >= q * q),
        "guarantee",
    )
    if r == 3:
        require(result[0] == result[1], "cubic symmetry")
        b = result[0]
        # Integer comparison with (p-1)(p^2-1)/(4(2 sqrt(p)+1)).
        diff = (p - 1) * (p * p - 1) - 4 * b
        require(diff <= isqrt(p * (8 * b) ** 2), "cubic lower estimate")
    if table:
        require(q in TABLE and TABLE[q][0] == result, "table prediction")
        canonical = sorted(sorted(range(q), key=lambda x: (trace(x) >= k, x))[:m])
        require(B == canonical, "noncanonical completion")
    message = f"q={q} predicted {result}"
    if q <= through:
        L = losses(F, I)
        D = losses(F, B)
        expected = [x + len(I) - min(m, len(I)) for x in result]
        require(L == expected, "direct rank before extension or trimming")
        require(
            all(a >= b for a, b in zip(D, result, strict=True)), "direct rank after"
        )
        if table and TABLE[q][1] is not None:
            require(D == TABLE[q][1], "direct table pair")
        message += f" direct on cosets {L}, on half {D}"
    return message


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("certificates", nargs="+", type=Path)
    parser.add_argument("--matrix-through", type=int, default=125)
    parser.add_argument(
        "--table",
        action="store_true",
        help="check canonical half sets and reported losses at the requested matrix cutoff",
    )
    args = parser.parse_args()
    for path in args.certificates:
        print(
            verify(
                json.loads(path.read_bytes(), object_pairs_hook=distinct),
                args.matrix_through,
                args.table,
            ),
            flush=True,
        )
