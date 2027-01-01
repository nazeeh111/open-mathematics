"""Two failed sufficient strategies for tournament reversal. See joins.md."""
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def small():
    # Two forward chains of sizes 2 and 11, then a vertex beating the first.
    def edge(i, j):
        return (i < j) != (min(i, j) < 2 and max(i, j) == 13)
    n = 14
    V = range(n)
    mat = [[0]*n for _ in V]
    for i, j, k in permutations(V, 3):
        if edge(i, j) and edge(j, k):
            if edge(k, i):
                mat[i][i] += 1
            else:
                mat[i][k] -= 1
    # Signed permutation expansion. Columns are used in row order.
    @cache
    def det(used):
        i = used.bit_count()
        if i == n:
            return 1
        return sum((-1)**(used >> j).bit_count()*v*det(used | (1 << j))
                   for j, v in enumerate(mat[i]) if v and not used >> j & 1)
    assert det(0) == -16192
    print("14 vertices, coefficient of degree 42", det(0))


def extended():
    # 0,...,4 are the exterior, 5,...,23 the increasing block.
    rows = (2, 28, 1, 21, 5)
    def edge(i, j):
        if i < 5 and j < 5:
            return rows[i] >> j & 1
        if i >= 5 and j >= 5:
            return i < j
        return min(i, j) % 2 == (i >= 5)

    V, W = range(24), range(5)
    assert all(edge(i, j) != edge(j, i) for i, j in permutations(V, 2))

    @cache
    def fill(x, y, optional, required):
        # A block endpoint is fixed to x or y. Fill each internal gap
        # that lacks a legal direct join at least once. Other available
        # gaps can stay empty. Unused vertices have one extra choice.
        ways = [1]+[0]*required
        for a in range(5, 24):
            if a == x or a == y:
                continue
            choices = 1+optional+(5 <= x < a)+(a < y)
            ways = [c*(choices+j)+(ways[j-1]*(required+1-j) if j else 0)
                    for j, c in enumerate(ways)]
        return ways[-1]

    paths = [[int(i == j) for j in V] for i in V]
    for i in range(5, 24):
        for j in range(i+1, 24):
            paths[i][j] = 2**(j-i-1)
    for k in range(1, 6):
        for word in permutations(W, k):
            optional = required = 0
            for i, j in zip(word, word[1:]):
                if edge(i, 5) and edge(5, j):
                    if edge(i, j):
                        optional += 1
                    else:
                        required += 1
                elif not edge(i, j):
                    break
            else:
                starts = [word[0]]+[i for i in range(5, 24) if edge(i, word[0])]
                ends = [word[-1]]+[j for j in range(5, 24) if edge(word[-1], j)]
                for x in starts:
                    for y in ends:
                        if x != y:
                            paths[x][y] += fill(x, y, optional, required)

    z = [F(sum(paths[i]), sum(row[i] for row in paths)) for i in V]
    def row(i):
        d = sum(paths[j][i] for j in V if edge(i, j))
        assert d == sum(paths[i][j] for j in V if edge(j, i)) and d > 0
        gz = sum((paths[i][j]-1)*z[j] for j in V if edge(i, j))
        return gz/(d*z[i])
    ratios = [row(i) for i in V]
    assert max(ratios) == ratios[2] and 1002926180 < 10**9*ratios[2] < 1002926181
    print("24 vertices, row 2, ratio times 10^9 rounded down", int(10**9*ratios[2]))


def basins():
    lines = Path(__file__).with_name("loads-counts.txt").read_text().splitlines()
    for name, entries, slack in (
            ("B18", [25, 533, 267, 84, 24, 7], 558802434),
            ("B27", [422, 35073, 46765, 10922, 3215, 883, 222, 34, 21], 1918870557284718)):
        i = next(j for j, line in enumerate(lines) if line.startswith(name+" "))
        n = int(lines[i].split()[1])
        z = [t for t in entries for _ in range(3)]
        assert n == len(z)
        diff = [0]*n
        for line in lines[i+3:i+3+n*(n-1)//2]:
            x, y, _, _, lost, made, _ = map(int, line.split())
            diff[x] += lost*z[x]-made*z[y]
        assert min(diff) == slack > 0
        print(name, "minimum slack", slack)


if __name__ == "__main__":
    small()
    extended()
    basins()
