"""Verify the 30 attainers and the four order-109 repair certificates.

Use Python 3.10 or later. This checker uses exact integers throughout.
The search programs and their floating-point choices are unnecessary.
"""
from collections import Counter
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
DATA = HERE / "near109"


def require(condition, *why):
    if not condition:
        raise ValueError(why)


def shifts(p):
    """Half the distance for one shift of each sign pair, evaluated by cuts."""
    n = len(p)
    mask = (1 << n) - 1
    sums = [0] * (n//2)
    prefix = 0
    for x in sorted(range(n), key=p.__getitem__)[:-1]:
        prefix |= 1 << x
        for i in range(n//2):
            shift = i+1
            rotate = ((prefix << shift) & mask) | (prefix >> (n-shift))
            sums[i] += (prefix & ~rotate).bit_count()
    return sums


def check_square(p):
    n = len(p)
    require(n % 3 == 1 and sorted(p) == list(range(n)))
    # Construct the actual square, check both Latin conditions, then recover
    # the column of each symbol independently of the shift calculation.
    inv = [p.index(i) for i in range(n)]
    L = [[(inv[j]-i) % n for j in range(n)] for i in range(n)]
    for row in L + list(zip(*L)):
        require(sorted(row) == list(range(n)), n)
    pos = [[row.index(c) for c in range(n)] for row in L]
    halves = shifts(p)
    a = (n*(n+1)-2)//3
    counts = Counter()
    for i, row in enumerate(pos):
        total = 0
        for j, other in enumerate(pos):
            if i == j:
                continue
            h = abs(i-j)
            D = sum(abs(x-y) for x, y in zip(row, other))
            require(D == 2*halves[min(h, n-h)-1], n, i, j)
            total += D
            if i < j:
                counts[D] += 1
        require(3*total == n**3-n, n, i)
    k = (n-1)//3
    z = [d-a//2 for d in halves]
    three_I = sum(v*abs(3*d-n*(n+1)) for d, v in counts.items())
    if n != 109:
        require(set(z) <= {0, 1} and counts[a+2] == n*k//2, n, z)
        require(3*three_I == 4*n*(n-1), n, three_I)
    else:
        require(counts == {3994: 218, 3996: 3488, 3998: 2180}, counts)
        require(three_I == 17440, three_I)
    return z


def witnesses():
    src = (HERE.parents[1]/"lean"/"Witnesses.lean").read_text()
    rows = re.findall(r"theorem order(\d+) : Attains (\d+) := by\s+"
                      r"apply Cyclic.sound \(by decide\) \(unpack (0x[\da-f]+)\)", src)
    expect = list(range(1, 86, 3)) + [97]
    require([int(x) for x, _, _ in rows] == expect)
    for x, y, data in rows:
        require(x == y)
        n = int(x)
        p = list(int(data, 16).to_bytes(n, "little"))
        z = check_square(p)
        if n == 7:
            require(p == [3, 1, 0, 5, 2, 4, 6])
        if n in (82, 85, 97):
            print(n, "high shifts up to sign", [i+1 for i, v in enumerate(z) if v])
    print(len(rows), "attaining squares checked, including order 1")


def system(p, z):
    """Construct A x <= r. Column numbers are the lower ranks of the swaps."""
    n = len(p)
    base = shifts(p)
    moves = {}
    for t in range(n-1):
        trial = [(t+1 if y == t else t if y == t+1 else y) for y in p]
        delta = [u-v for u, v in zip(shifts(trial), base)]
        if any(delta):
            moves[t] = delta
    rows = []
    for i, v in enumerate(z):
        a = {t: col[i] for t, col in moves.items() if col[i]}
        rows.append((a, 1-v))
        rows.append(({t: -m for t, m in a.items()}, v))
    for t in moves:
        rows.append(({j: 1 for j in (t, t+1) if j in moves}, 1))
    return rows, set(moves)


def certify(idx, bad, expected_leaves):
    p = list(map(int, (DATA/f"ranks{idx}.txt").read_text().split()))
    require(len(p) == 109)
    z = check_square(p)
    require([(i+1, v) for i, v in enumerate(z) if v not in (0, 1)] ==
            [(h, -1) for h in bad])
    rows, active = system(p, z)
    stream = iter((DATA/f"proof{idx}.txt").read_text().splitlines())

    def subtree(available):
        head, *fields = next(stream).split()
        if head == "B":
            t, = map(int, fields)
            require(t in available, t)
            leaves = 0
            for bit in (0, 1):
                rows.append(({t: 1-2*bit}, -bit))
                leaves += subtree(available - {t})
                rows.pop()
            return leaves
        require(head == "L" and len(fields) % 2 == 0)
        weights = list(map(int, fields))
        totals = Counter()
        rhs = 0
        for r, multiple in zip(weights[::2], weights[1::2]):
            require(0 <= r < len(rows) and multiple > 0)
            coeffs, bound = rows[r]
            rhs += multiple*bound
            for t, c in coeffs.items():
                totals[t] += multiple*c
        require(rhs < sum(min(0, c) for c in totals.values()), idx)
        return 1

    leaves = subtree(active)
    require(next(stream, None) is None and leaves == expected_leaves, idx, leaves)
    print("Order 109, table", idx, "bad shifts up to sign", bad, "leaves", leaves)


if __name__ == "__main__":
    witnesses()
    for i, (bad, size) in enumerate([((7, 13), 170), ((12, 40), 202),
                                     ((21, 39), 268), ((41, 45), 307)], 1):
        certify(i, bad, size)
