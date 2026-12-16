"""Independent integer check of the two claims in the rank-fifteen extra-label proof. Run without -O."""
from hashlib import sha256
from itertools import product
from json import loads
from math import prod
from pathlib import Path


ROOT = Path(__file__).resolve().parent
DEN = 10**32
SIZE = 5**15
PINS = {
    "two": "2095b3187950681e7610b7fb9f9936f23646bf3c5ebe6caef9c43e0aa6b28452",
    "three": "86959487f1cce626fd9079b4f07e436175576857c4954b007c6661db0f72ef69",
}


def check_ranks():
    # x = number outside Z selected, a = rank there, b = rank after adjoining Z.
    for x, a, b in product(range(27), range(16), range(4, 16)):
        if a > x or not a <= b <= a + 4:
            continue
        if b < 15 and x + 5 > 2 * b - 3:
            continue
        d = 9
        min_support = 0
        for _ in range(15 - a):
            min_support += d
            d = (d + 4) // 5
        if b == 15 and 31 - x < min_support:
            continue
        assert x <= a + b - 4, (x, a, b)


def polynomial(n, a):
    # Multiply n one-coordinate character sums. Index is the selected weight.
    coefficients = [1]
    for t in range(n):
        f = -1 if t < a else 4
        coefficients = [v + f * u for u, v in zip([0] + coefficients, coefficients + [0])]
    return coefficients


def transform(n):
    m = [polynomial(n, a) for a in range(n + 1)]
    assert sum(m[0]) == 5**n
    for a, row in enumerate(m):
        for b, col in enumerate(zip(*m)):
            assert sum(x*y for x, y in zip(row, col)) == (a == b) * 5**n
    return m


def certificate(key, blocks, relation_weights):
    data = (ROOT / (key + ".json")).read_bytes()
    assert sha256(data).hexdigest() == PINS[key]
    left, right, price = loads(data)
    assert all(type(y) is int for vector in (left, right, price) for y in vector)
    grids = [range(n + 1) for n in blocks]
    tail = list(product(*grids[1:]))
    cells = list(product(*grids))
    assert [len(left), len(right), len(price)] == [16, len(tail), len(cells)]
    matrices = [transform(n) for n in blocks]
    row = matrices[0][0]
    shell = [prod(m[0][i] for m, i in zip(matrices[1:], w)) for w in tail]
    assert sum(row) == SIZE and sum(shell) == 5*SIZE
    # For fixed W_a the coefficient after subtraction of the priced equations
    # is +sum_i price_i K_i(a) minus the two primal margin prices.
    d = dict(zip(cells, price))
    for axis, mat in enumerate(matrices):
        d = {a: sum(t * d[a[:axis] + (j,) + a[axis+1:]]
                    for j, t in enumerate(mat[a[axis]])) for a in cells}
    # For V_i it is the weight-five indicator times DEN, minus SIZE*price_i.
    wmin, vmin = 0, 0
    fixed_v = {}
    for a, y in zip(cells, price):
        i = a[0]
        t = tail.index(a[1:])
        k = a[-1]
        wt = sum(a)
        rw = d[a] - left[i] - right[t]
        rv = DEN * (wt == 5) - SIZE * y
        if wt == 0:
            wmin += rw
            vmin += rv
            continue
        if i == 0:
            if sum(a[1:-1]) == 0:
                fixed_v[k] = 4*rv
            continue
        if wt == i:
            continue
        if 9 <= wt < 31 and (key == "two" or k != 1):
            wmin += min(0, rw * min(row[i], shell[t]))
        if wt >= 5 and (key == "two" or (wt - k >= 2 and (wt > 6 or k <= 1))):
            vmin += min(0, rv * min(5*row[i], shell[t]))
    bounds = {}
    for rho in relation_weights:
        columns = []
        for w in tail:
            unrestricted = prod(m[0][j] for m, j in zip(matrices[1:-1], w[:-1]))
            k = w[-1]
            numerator = matrices[-1][0][k] + 4*matrices[-1][rho][k]
            assert numerator % 5 == 0 and numerator >= 0
            columns.append(unrestricted * (numerator // 5))
        assert sum(columns) == SIZE
        rhs = sum(y*x for y, x in zip(left + right, row + columns))
        bounds[rho] = rhs + wmin + vmin + fixed_v[rho]
        print(key, rho, bounds[rho])
    return bounds


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check_ranks()
    first = certificate("two", (15, 16), range(6, 17))
    assert min(first.values()) == first[6] == 1342498256701784781611981319441408
    second = certificate("three", (15, 11, 5), [5])[5]
    assert second == 17852229896632186901413514315570688
    lower = -(-second // (4*DEN))
    upper = 31*(30//4)//5
    assert lower == 45 and upper == 43
    print(f"Five-circuit lower bound {lower} exceeds upper bound {upper}.")
