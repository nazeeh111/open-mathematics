"""Generate group tables and independently verify any returned coloring."""

from itertools import permutations, product
from math import gcd
from subprocess import run
import sys


def table(elements, multiply):
    indices = {element: index for index, element in enumerate(elements)}
    return [[indices[multiply(x, y)] for y in elements] for x in elements]


def cyclic_extension(n, m, action, carry=0):
    elements = list(product(range(m), range(n)))

    def multiply(x, y):
        i, a = x
        j, b = y
        return ((i + j) % m, (a + pow(action, i, n) * b + carry * ((i + j) // m)) % n)

    return table(elements, multiply)


def direct(*tables):
    elements = list(product(*(range(len(g)) for g in tables)))
    return table(elements, lambda x, y: tuple(g[i][j] for g, i, j in zip(tables, x, y)))


def symmetric(n, even_only=False):
    def even(p):
        return sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n)) % 2 == 0

    elements = [p for p in permutations(range(n)) if even(p) or not even_only]
    return table(elements, lambda x, y: tuple(x[j] for j in y))


def quaternion_semidirect():
    q8 = cyclic_extension(4, 2, -1, 2)
    action = [0, 4, 2, 6, 5, 1, 7, 3]
    elements = list(product(range(3), range(8)))

    def multiply(x, y):
        i, a = x
        j, b = y
        for _ in range(i):
            b = action[b]
        return ((i+j) % 3, q8[a][b])

    return table(elements, multiply)


def groups():
    cyclic = {n: cyclic_extension(n, 1, 1) for n in range(2, 27)}
    for n, group in cyclic.items():
        yield f"C{n}", group

    for n in range(2, 27):
        for m in range(2, 27 // n + 1):
            for action in range(1, n):
                if gcd(action, n) != 1 or pow(action, m, n) != 1:
                    continue
                for carry in range(n):
                    if (action - 1) * carry % n == 0:
                        yield f"C{n}.C{m}({action},{carry})", cyclic_extension(n, m, action, carry)

    extras = {
        "A4": symmetric(4, True),
        "S4": symmetric(4),
        "Q8:C3": quaternion_semidirect(),
    }
    extras.update({
        "C2^3": direct(*[cyclic[2]] * 3),
        "C2^4": direct(*[cyclic[2]] * 4),
        "C4*C2^2": direct(cyclic[4], cyclic[2], cyclic[2]),
        "C3*C2^3": direct(cyclic[3], cyclic[2], cyclic[2], cyclic[2]),
        "A4*C2": direct(extras["A4"], cyclic[2]),
        "S3*C2^2": direct(symmetric(3), cyclic[2], cyclic[2]),
        "D8*C2": direct(cyclic_extension(4, 2, -1), cyclic[2]),
        "Q8*C2": direct(cyclic_extension(4, 2, -1, 2), cyclic[2]),
    })
    yield from extras.items()


def validate_table(group):
    n = len(group)
    universe = set(range(n))
    assert group[0] == list(range(n))
    for i in universe:
        assert group[i][0] == i
        assert set(group[i]) == universe
        assert {group[j][i] for j in universe} == universe
    for a, b, c in product(universe, repeat=3):
        assert group[group[a][b]][c] == group[a][group[b][c]]


def verify(group, colors):
    n = len(group)
    assert len(colors) == n - 1
    assert set(colors) == {1, 2, 3}
    colors = [0] + colors
    matrix = [[colors[group[row.index(0)][j]] for j in range(n)] for row in group]
    for i, j in product(range(n), repeat=2):
        assert matrix[i][j] == matrix[j][i]
        for a, b in product(range(4), repeat=2):
            c = matrix[i][j]
            observed = any(matrix[i][k] == a and matrix[k][j] == b for k in range(n))
            if 0 in (a, b, c):
                expected = sorted((a, b, c))[1] == max(a, b, c)
            else:
                expected = sorted((a, b, c)) != [1, 1, 3]
            assert observed == expected, (i, j, a, b, c, observed)
    return matrix


def main():
    candidates = dict(sorted(groups(), key=lambda pair: len(pair[1])))
    for group in candidates.values():
        validate_table(group)
    data = "".join(
        f"{name} {len(group)}\n" + "\n".join(" ".join(map(str, row)) for row in group) + "\n"
        for name, group in candidates.items()
    )
    result = run([sys.argv[1]], input=data, text=True, capture_output=True, check=True)
    print(result.stdout, end="")
    for line in result.stdout.splitlines():
        name, *values = line.split()
        if name in candidates:
            group_name = name
        elif name == "colors":
            matrix = verify(candidates[group_name], list(map(int, values)))
            print(f"Verified every ordered composition on {group_name}")
            for row in matrix:
                print("".join(map(str, row)))


if __name__ == "__main__":
    main()
