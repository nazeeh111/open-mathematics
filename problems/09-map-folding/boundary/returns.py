"""Check the signed counts, successive lists and group shortcuts in the paper.

All numbers in a trace are original zero-based step numbers. In particular
the charge test always includes every intervening straight step, even one
that has already disappeared from the list. Assertions are part of the test.
"""
from chain_example import wind
from counterexamples import interior, support
from excursions import children
from shortcuts import Path
from wide_example import insert_copy
from windows import ORDER, check_charge


def read(order, sign=1):
    n = len(order) // 2
    assert sorted(order) == list(range(-n, 0)) + list(range(1, n+1))
    rows = [[order.index(i*s) for i in range(1, n+1)] for s in (1, -1)]
    path = Path(rows, sign)
    path.check_core()
    assert len(path.bits) == 3*n-2
    return path


def probes(path, i, j):
    """The open counting formula on an odd number of steps."""
    x, y = path.rows
    assert i < j < path.n - 1 and i % 2 == j % 2

    def phase(k):
        return path.direction[k] * (1 if x[k] > y[k] else -1)

    def count(row):
        return sum(phase(k) * ((row[k] < row[i]) + (row[k] < row[j+1]))
                   for k in range(i+1, j+1))

    charge = sum(e for k, e in path.charge.items() if i <= k <= j)
    rise = path.height[j+1] - path.height[i]
    for row, total in ((x, charge-rise), (y, charge+rise)):
        closing = phase(i) * (1 if row[i] < row[j+1] else -1)
        assert total == closing + 2*count(row)
    return count(x), count(y)


def trace(path):
    """Use the first available restart, and record the selected matching."""
    steps = tuple(path.charge)
    cuts = {x: {k: wind(path, k, x) for k in steps}
            for x in {0} | set(steps) | {i+1 for i in steps}}
    rows = []

    def walk(v, start):
        if not any(path.direction[i] > 0 for i in v):
            return []
        assert len(set(v)) == len(v)
        assert list(v) == sorted(v, key=lambda i: (i < start, i))

        def flat(x):
            return len({cuts[x][k] - (k < x) for k in v}) == 1

        assert flat(start)
        previous = start
        parts, stack = [], []
        left = 0
        for pos, i in enumerate(v):
            assert all(cuts[previous][k] == cuts[i][k] for k in v)
            delta = tuple(cuts[i+1][k] - cuts[i][k] for k in v)
            if any(delta):
                if stack and all(a == -b for a, b in zip(stack[-1], delta)):
                    stack.pop()
                else:
                    stack.append(delta)
            if not stack:
                parts.append(v[left:pos+1])
                left = pos+1
            previous = i+1
        assert not stack and all(cuts[previous][k] == cuts[start][k] for k in v)
        if len(parts) > 1:
            rows.append((v, parts))
            return [pair for part in parts for pair in walk(part, start)]

        p, q = v[0], v[-1]
        assert p != q and path.direction[p]+path.direction[q] <= 0
        assert all(cuts[p+1][k] == cuts[q][k] for k in v)
        selected = []
        if path.direction[p] != path.direction[q]:
            i, j = sorted((p, q))
            assert path.height[j] == path.height[i]+1
            assert probes(path, i, j) == (0, 0)
            assert path.charge[i] == -path.charge[j] and not interior(path, i, j)
            selected.append((i, j))
        if len(v) == 2:
            rows.append((v, None))
            return selected
        # Test all current coordinates before discarding either endpoint.
        options = [k for k in range(1, len(v)) if flat(v[k])]
        assert options
        k = options[0]
        rows.append((v, v[k]))
        return selected + walk(v[k:-1] + v[1:k], v[k])

    answer = sorted(walk(steps, 0))
    support(path, answer)
    return answer, rows


def band_shortcut(path, p=141):
    """The second shortcut in the 278-column example starts at a nonleaf."""
    leaves = [i for i in path.charge if not path.desc[i]]
    central = [i for i in path.charge
               if path.direction[i] > 0 and leaves[0] < i < leaves[-1]]
    contact = children(path, p)
    group = {p} | {i for i in contact if path.direction[i] < 0}
    subtree = {p} | path.desc[p]
    i, j = min(subtree), max(subtree)
    assert (i, j) == (min(group), max(group)) == (141, 271)
    assert len(subtree) == 44 and contact == {205, 207, 271}
    assert leaves[0] <= i and j <= leaves[-1]
    assert all(wind(path, k, x) == 0 for x in (i, j+1) for k in central)
    assert all(wind(path, k, x) == 0 for x in (i, j+1)
               for k in path.charge if i <= k <= j)
    block = Path([r[i:j+2] for r in path.rows], path.direction[i])
    new = Path([r[:i+1] + r[j+1:] for r in path.rows], path.direction[0])
    block.check_active()
    new.check_core()
    assert i not in new.charge and new.n == 148
    assert new.height[i+1] - new.height[i] == block.height[-1] - block.height[0] == 1
    assert sum(block.charge.values()) == 0


# Two orders supplied in an independent computational review.
ORDER_54 = (
    -19, -18, -1, -54, 54, -21, -24, 24, 29, -29, -32, 32, 21, 1,
    18, 17, 10, 11, 16, 39, -39, -38, 38, 35, -35, -16, -11, -4,
    -7, -8, -3, -52, 52, 51, -51, -48, 48, 3, 8, 13, 14, 41,
    -41, -42, 42, 45, -45, -14, -13, -46, 46, 7, 4, 5, 6, 47,
    -47, -12, -15, -36, 36, 37, -37, -44, 44, 43, -43, -40, 40, 15,
    12, 9, 2, 22, 31, -31, -30, 30, 23, -23, -22, 49, -49, -50,
    50, 53, -53, -2, -9, -6, -5, -10, -17, -26, 26, 27, -27, -34,
    34, 19, 20, 33, -33, -28, 28, 25, -25, -20,
)
ORDER_56 = (
    -19, -14, -9, -38, 38, 43, -43, -4, -5, -42, 42, 39, -39, -8,
    -15, -18, -1, -56, 56, -21, -24, 24, 29, -29, -32, 32, 21, 1,
    18, 49, -49, -52, 52, 15, 8, 5, 6, 7, 16, 51, -51, -50,
    50, 17, 2, 22, 31, -31, -30, 30, 23, -23, -22, 11, 12, 55,
    -55, -46, 46, 35, -35, -12, -11, -36, 36, 45, -45, -2, -17, -16,
    -7, -40, 40, 41, -41, -6, -3, -44, 44, 37, -37, -10, -13, -26,
    26, 27, -27, -34, 34, 47, -47, -54, 54, 13, 10, 3, 4, 9,
    14, 53, -53, -48, 48, 19, 20, 33, -33, -28, 28, 25, -25, -20,
)


def first_last():
    a = read(ORDER_54)
    b = read(ORDER_56)
    for path in (a, b):
        assert all(len(children(path, i)) >= 2 for i in path.charge if path.direction[i] > 0)
        assert len(path.charge) == 44
        pairs, _ = trace(path)
        assert len(pairs) == 8
    group = {5} | {i for i in children(a, 5) if a.direction[i] < 0}
    assert group == {5, 7, 11, 45}
    assert all(wind(a, k, 5) == wind(a, k, 46) for k in a.charge)
    assert all(wind(a, k, 6) == wind(a, k, 45) for k in a.charge)
    assert (a.height[5], a.height[45], interior(a, 5, 45)) == (-2, 1, 2)
    assert (5, 7) in trace(a)[0]
    # The second group gives a shortest return to the full upper cut.
    assert all(wind(b, k, 1) == wind(b, k, 10) for k in b.charge)
    assert all(any(wind(b, k, x) != wind(b, k, 1) for k in b.charge)
               for x in b.charge if 1 < x <= 9)
    assert any(wind(b, k, 1) != 0 for k in b.charge if 1 <= k <= 9)
    assert (1, 9) in trace(b)[0]


def replay():
    a = read(ORDER)
    b = check_charge()
    assert probes(a, 4, 18) == (0, -2)
    assert probes(b, 9, 31) == (1, 1)
    selected, rows = trace(a)
    assert selected == [(0, 22), (2, 4), (7, 15), (8, 14), (10, 12)]
    assert [z for _, z in rows[:3]] == [12, 14, 2]
    assert rows[3][1] == [(2, 4), (7, 15), (16,), (17,), (18, 19, 20), (21,)]
    for v, action in rows:
        print(v, "->", action if action is not None else "pair")
    assert trace(b)[0] == [(0, 34), (1, 33), (7, 9)]
    first_last()
    c = read(insert_copy())
    band_shortcut(c)
    print("Verified the return traces at widths 24, 36, 54 and 56.")
    print("Verified the 148-column core and its 132-column replacement block.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    replay()
