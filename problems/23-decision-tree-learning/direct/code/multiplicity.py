"""Check the line and homogeneous interpolation on an actual multiplicity code.

Use F8, two variables, multiplicity seven and degree 28. The proof uses
large fields. This small example verifies the particular ranks and choices
of directions directly. It is not an instance of all asymptotic margins.
Each row is three bit planes of coefficients on the 435 input monomials.
"""
from erasure import Field
from scales import multiplicity

FIELD = Field(3)
MUL = tuple(tuple(FIELD.mul(i, j) for j in range(8)) for i in range(8))
INV = (0,) + tuple(FIELD.inv(i) for i in range(1, 8))
ZERO = (0, 0, 0)


def power(x, n):
    out = 1
    for _ in range(n):
        out = MUL[x][out]
    return out


# Interpolation uses 35 columns. The final six coefficients must vanish.
POW = tuple(tuple(power(x, i) for i in range(35)) for x in range(8))


def plus(x, y):
    return x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2]


def times(a, x):
    if not a:
        return ZERO
    if a == 1:
        return x
    u, v, w = x
    # X^3=X+1 for the chosen basis.
    p = x if a & 1 else ZERO
    if a & 2:
        p = plus(p, (w, u ^ w, v))
    if a & 4:
        p = plus(p, (v, v ^ w, u ^ w))
    return p


def pack(coeffs):
    ans = [0, 0, 0]
    for i, value in enumerate(coeffs):
        for j in range(3):
            if value >> j & 1:
                ans[j] |= 1 << i
    return tuple(ans)


def entry(x, i):
    return sum(((v >> i) & 1) << k for k, v in enumerate(x))


def rank(rows):
    pivots = {}
    for row in rows:
        while any(row):
            pivot = max(row).bit_length()-1
            a = entry(row, pivot)
            if pivot not in pivots:
                pivots[pivot] = times(INV[a], row)
                break
            row = plus(row, times(a, pivots[pivot]))
    return len(pivots)


def solve(matrix, rhs):
    """Eliminate in a square scalar matrix with packed vector right sides."""
    n = len(rhs)
    work = [list(row) for row in matrix]
    ans = list(rhs)
    if len(work) != n or any(len(row) != n for row in work):
        raise ValueError("nonsquare")
    for k in range(n):
        i = next(i for i in range(k, n) if work[i][k])
        work[i], work[k] = work[k], work[i]
        ans[i], ans[k] = ans[k], ans[i]
        s = INV[work[k][k]]
        work[k] = [MUL[s][a] for a in work[k]]
        ans[k] = times(s, ans[k])
        for i, row in enumerate(work):
            if i != k and row[k]:
                s = row[k]
                work[i] = [a ^ MUL[s][b] for a, b in zip(row, work[k])]
                ans[i] = plus(ans[i], times(s, ans[k]))
    return ans


def powers(t):
    return [(i-j, j) for i in range(t) for j in range(i+1)]


def hasse(x, exponent, order):
    # Binomial coefficient modulo two by the binary submask rule.
    if order & ~exponent:
        return 0
    return POW[x][exponent-order]


def row(x, y, i, j):
    return pack(MUL[hasse(x, a, i)][hasse(y, b, j)] for a, b in powers(29))


def recover(z, data):
    # Directions (1,w), w=0,...,6. Five other points on each line.
    # All seven restricted derivatives are used at every such point.
    hermite = [[hasse(t, i, j) for i in range(35)]
               for t in range(1, 6) for j in range(7)]
    lines = []
    read = set()
    for w in range(7):
        rhs = []
        for t in range(1, 6):
            x, y = z[0] ^ t, z[1] ^ MUL[w][t]
            if (x, y) == z:
                raise ArithmeticError("read the erased point")
            read.add((x, y))
            for degree in range(7):
                v = ZERO
                for j in range(degree+1):
                    v = plus(v, times(POW[w][j], data[x, y, degree-j, j]))
                rhs.append(v)
        restriction = solve(hermite, rhs)
        if any(v != ZERO for v in restriction[29:]):
            raise ArithmeticError("unexpected line degree")
        lines.append(restriction)
    for order in range(7):
        matrix = [[POW[w][j] for j in range(order+1)] for w in range(order+1)]
        recovered = solve(matrix, [lines[i][order] for i in range(order+1)])
        for j, v in enumerate(recovered):
            if v != data[z[0], z[1], order-j, j]:
                raise ArithmeticError((z, order, j))
    if len(read) != 35:
        raise ArithmeticError("repeated read")


def main():
    if multiplicity(273)[:4] != (2, 3, 7, 28):
        raise ArithmeticError("wrong parameters")
    for a in range(8):
        for b in range(8):
            if entry(times(a, pack([b])), 0) != MUL[a][b]:
                raise ArithmeticError("field mismatch")
    data = {(x, y, i, j): row(x, y, i, j)
            for x in range(8) for y in range(8) for i, j in powers(7)}
    values = rank(v for (x, y, i, j), v in data.items() if i+j == 0)
    full = rank(data.values())
    punctured = rank(v for (x, y, i, j), v in data.items() if x or y)
    if (values, full, punctured) != (64, 435, 435):
        raise ArithmeticError((values, full, punctured))
    for x in range(8):
        for y in range(8):
            recover((x, y), data)
    print(f"Ranks {values}, {full}, {punctured}. Verified 64 x 28 x 435 coefficient identities.")
    # At the other parameter boundary it really matters that q dominates t.
    d, b, t, degree, _, large = multiplicity(86384640)
    if (d, b, t, degree, large) != (3, 5, 36, 768, False):
        raise ArithmeticError("unexpected boundary")
    field = Field(5)
    frobenius = list(range(32))
    for _ in range(5):
        frobenius = [field.mul(a, a) for a in frobenius]
    if frobenius != list(range(32)) or 33 >= t:
        raise ArithmeticError("negative control")
    print("Negative control verified. X^32 Y + X Y^32 vanishes on all F32 directions.")


if __name__ == "__main__":
    main()
