"""Print the 19 real measurement matrices with --json, or check them exactly."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import json
import sys

INDICES = range(3)
CYCLE = ((0, 1), (1, 2), (2, 0))


def measure(matrix, phase=1):
    """Formulas (1) and (2), with q = 1 + phase * i. Use phase=0 only as a control."""
    a, b, c, d = ([[0] * 3 for _ in INDICES] for _ in range(4))
    for j, k in product(INDICES, repeat=2):
        p, r = matrix[j][k], matrix[j + 3][k]
        u, s = matrix[j][k + 3], matrix[j + 3][k + 3]
        a[j][k], b[j][k] = p + s, r - u  # real and imaginary parts of A
        c[j][k], d[j][k] = p - s, r + u  # real and imaginary parts of B
    values = [sum(a[j][j] for j in INDICES), b[0][0] - b[2][2], b[1][1] - b[2][2]]
    for j, k in combinations(INDICES, 2):
        values.extend((a[j][k] - a[k][j], b[j][k] + b[k][j]))
    for j in (0, 1):
        values.extend((c[j][j] - c[2][2], d[j][j] - d[2][2]))
    for j, k in CYCLE:
        values.extend((c[k][j] - c[j][k] + phase * d[j][k],
                       d[k][j] - d[j][k] - phase * c[j][k]))
    return values


def unit_vectors(n):
    for k in range(n):
        yield [int(j == k) for j in range(n)]


def square(v):
    return [v[i:i + 6] for i in range(0, 36, 6)]


def measurements():
    """Return a list of matrices M. Each output is sum(M[j][k]*X[j][k])."""
    columns = [measure(square(e)) for e in unit_vectors(36)]
    return [square(list(row)) for row in zip(*columns)]


def kernel(v):
    """Independently build twice the real operator from the 17 parameters in (3)."""
    a, b, c, d = ([[0] * 3 for _ in INDICES] for _ in range(4))
    for j in INDICES:
        a[j][j], b[j][j] = (v[0], v[1], -v[0] - v[1])[j], v[2]
        c[j][j], d[j][j] = v[9], v[10]
    for l, (j, k) in enumerate(combinations(INDICES, 2)):
        a[j][k] = a[k][j] = v[3 + 2*l]
        b[j][k], b[k][j] = v[4 + 2*l], -v[4 + 2*l]
    for l, (j, k) in enumerate(CYCLE):
        u, w = v[11 + 2*l], v[12 + 2*l]
        c[j][k], d[j][k] = u, w
        c[k][j], d[k][j] = u - w, u + w
    rows = [[a[j][k] + c[j][k] for k in INDICES] +
            [d[j][k] - b[j][k] for k in INDICES] for j in INDICES]
    rows += [[b[j][k] + d[j][k] for k in INDICES] +
             [a[j][k] - c[j][k] for k in INDICES] for j in INDICES]
    return rows


def rank(rows):
    basis = {}
    for row in rows:
        r = list(map(Fraction, row))
        for j in range(len(r)):
            x = r[j]
            if x and j not in basis:
                basis[j] = [y / x for y in r]
                break
            if x:
                r = [y - x * z for y, z in zip(r, basis[j])]
    return len(basis)


def verify(mats):
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are active.")
    assert prod(Fraction(comb(6+j, 2), comb(2+j, 2)) for j in range(4)) == 1764
    rows = [sum(m, []) for m in mats]
    assert len(rows) == rank(rows) == 19
    assert {x for row in rows for x in row} == {-1, 0, 1}
    assert sum(abs(x) for row in rows for x in row) == 90
    assert json.loads(Path(__file__).with_suffix(".json").read_text()) == mats
    basis = [sum(kernel(e), []) for e in unit_vectors(17)]
    assert len(basis) == rank(basis) == 17
    assert all(sum(x*y for x, y in zip(a, b)) == 0 for a in rows for b in basis)

    # The minimum rank three is attained. Indices here start at zero.
    example = [[0] * 6 for _ in range(6)]
    example[0][1] = example[1][0] = 2
    example[1][3] = example[4][0] = 1
    assert not any(measure(example)) and rank(example) == 3

    # Replacing q by 1 puts w -> (sum of conjugate entries of w) * (1,1,1)
    # in the kernel. Its real matrix is diag(J,-J), J the all-ones matrix.
    control = [[1]*3 + [0]*3 for _ in INDICES] + [[0]*3 + [-1]*3 for _ in INDICES]
    assert rank(control) == 2 and not any(measure(control, phase=0))
    assert any(measure(control))
    print("degree 1764, measurement rank 19, kernel dimension 17, coefficients -1, 0, 1")
    print("323 zero pairings, rank-three example, rank-two control detected at q=1+i and missed at q=1")


def check_ternary(mats):
    """Finite regression check, separate from the proof over all real matrices."""
    vectors = list(product((-1, 0, 1), repeat=6))
    outputs = {(0,) * 19}
    for u in vectors:
        if next((x for x in u if x), 0) != 1:
            continue  # choose one sign and skip zero
        rows = [[sum(u[i] * m[i][j] for i in range(6)) for j in range(6)] for m in mats]
        for v in vectors:
            if any(v):
                outputs.add(tuple(a*v[0] + b*v[1] + c*v[2] + d*v[3] + e*v[4] + f*v[5]
                                  for a, b, c, d, e, f in rows))
    assert len(outputs) == 1 + (3**6 - 1)**2 // 2 == 264993
    print("264993 distinct outputs on all ternary matrices of rank at most one")


if __name__ == "__main__":
    matrices = measurements()
    if sys.argv[1:] == ["--json"]:
        print("[\n" + ",\n".join("  " + json.dumps(m) for m in matrices) + "\n]")
    elif sys.argv[1:] in ([], ["--ternary"]):
        verify(matrices)
        if sys.argv[1:]:
            check_ternary(matrices)
    else:
        raise SystemExit("usage: python3 measurements.py [--json | --ternary]")
