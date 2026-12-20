"""Check four-phase instruction probabilities before acceptance.

Only the local data are read. There is no call to a search program,
a numerical linear algebra library or an entropy evaluator.
"""

import gzip
import json
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
ROOT = Path(__file__).resolve().parents[1]
plan = json.loads((ROOT / "matching/mixture-plan.json").read_bytes())
source = ROOT / "marks/ingredients.json"
db = json.loads(
    source.read_bytes()
    if source.is_file()
    else gzip.decompress(source.with_suffix(".json.gz").read_bytes())
)
rules = json.loads((ROOT / "matching/slots.json").read_bytes())
edits = {(s, x): y for s, x, y in rules}
grouped = {i for row in plan["couplings"] for i in row["rows"]}
assert len(edits) == 46 and len(grouped) == 184
assert [0, 0] in db["scheme"]["rows"]
den = 10**15
weights = [Q(n, den) for n, row in plan["phases"]]
assert sum(weights) == 1 and len(weights) == 4 and min(weights) > 0
menus = plan["policies"]
conditional = []
for _, rows in plan["phases"]:
    it = iter(rows)
    data = []
    for menu in menus:
        counts = next(it) if len(menu) > 1 else [10**42]
        assert len(counts) == len(menu) and sum(counts) == 10**42 and min(counts) >= 0
        data.append([Q(n, 10**42) for n in counts])
    assert not list(it)
    conditional.append(data)
assert [sum(v > 0 for row in table for v in row) for table in conditional] == [
    132,
    132,
    147,
    138,
]


def marks(k):
    name, *args = db["grammar"][k]
    if name in ("markP", "markQ"):
        return [name]
    if name not in ("+", "x"):
        return []
    assert all(0 <= arg < k for arg in args)
    a, *rest = map(marks, args)
    assert not any(rest) and (name == "x" or not a)
    return a


def addresses(side, r):
    _, raw, _ = db["blocks"][0][r]
    if side == "tags":
        assert r not in grouped
    roots = [edits.get((i, k), k) for i, k in enumerate(raw)]
    slots = [(i, t) for i, k in enumerate(roots) for t in marks(k)]
    return [(i, g, t) for (i, t), g in zip(slots, plan[side][r], strict=True)]


assert addresses("left", 970) == [(0, 3, "markP"), (2, 12, "markQ")]
assert addresses("tags", 768) == [(0, 87, "markQ"), (1, 92, "markP")]
assert plan["order"][970] == [0]
left = [(0, 4), (1, 4), (1, 3), (1, 5)]
right = [(0, 0), (2, 1), (1, 3), (1, 5)]


def probability(x, y):
    return sum(
        w * a[3][x[0]] * a[12][x[1]] * a[87][y[0]] * a[92][y[1]]
        for w, a in zip(weights, conditional, strict=True)
    )


matrix = [[probability(x, y) for y in right] for x in left]
assert all(
    (v > 0) == (i <= j <= i + 1)
    for i, row in enumerate(matrix)
    for j, v in enumerate(row)
)


def display(v):
    return (10**6 * v) // 1


minor = [[display(v) for v in row] for row in matrix]
print("Floor of one million times the joint minor", minor)
diagonal = prod(matrix[i][i] for i in range(4))
assert diagonal > 0


def determinant(a):
    n = len(a)

    def term(p):
        inv = sum(i > j for u, i in enumerate(p) for j in p[u + 1 :])
        return (-1) ** inv * prod(a[i][j] for i, j in enumerate(p))

    return sum(map(term, permutations(range(n))))


assert determinant(matrix) == diagonal


def entry(i, j):
    a = [[matrix[h][k] for k in range(4) if k != i] for h in range(4) if h != j]
    return (-1) ** (i + j) * determinant(a) / diagonal


inverse = [[entry(i, j) for j in range(4)] for i in range(4)]
assert all(
    sum(inverse[i][k] * matrix[k][j] for k in range(4)) == int(i == j)
    for i, j in product(range(4), repeat=2)
)
peak = max(abs(x) for row in inverse for x in row)
assert peak == inverse[2][2] and 11 < peak < 12
print("PASS two actual rows, all four diagonal cells and inverse-entry bound")

# Use one address per policy on each side, as shown in Section 16.
gamma = Q(1, 10**9)
a = [Q(3, 5), Q(1, 5), Q(1, 100), Q(1, 100)]
b = [gamma / x for x in a]
assert sum(a) < 1 and sum(b) < 1
for side, tests, target in [
    ("left", [(3, 5), (21, 50), (46, 282), (55, 324), (71, 795)], a),
    (
        "tags",
        [(91, 323), (92, 324), (93, 326), (94, 327), (95, 328), (96, 330), (113, 684)],
        b,
    ),
]:
    keys = [g for g, r in tests]
    assert len(set(keys)) == len(keys)
    for g, r in tests:
        assert sum(t == g for s, t, m in addresses(side, r)) == 1

    def overlap(i, j, keys=keys):
        return prod(
            sum(
                s
                for s, t in zip(conditional[i][g], conditional[j][g], strict=True)
                if t
            )
            for g in keys
        )

    for i in range(4):
        assert all(overlap(i, j) == 0 for j in range(4) if i // 2 != j // 2)
        miss = overlap(i, i ^ 1)
        print(side, i, "ambiguity times 10^18, floor", (miss * 10**18) // 1)
        assert miss <= target[i] < 1
        # Apply extra erasure only upon unique identification.
        extra = (target[i] - miss) / (1 - miss)
        assert 0 <= extra <= 1 and miss + (1 - miss) * extra == target[i]
print("PASS both independent erasure channels and all row and column sums")


def log_interval(x, n=48):
    assert x >= 1
    t = (x - 1) / (x + 1)
    y = sum(2 * t**j / j for j in range(1, 2 * n, 2))
    return y, y + 2 * t ** (2 * n + 1) / ((2 * n + 1) * (1 - t * t))


lo, hi = log_interval(Q(2))
z = [log_interval(1 / p) for p in weights]
lower = (1 - gamma) * sum(w * pair[0] for w, pair in zip(weights, z, strict=True)) / hi
upper = sum(w * pair[1] for w, pair in zip(weights, z, strict=True)) / lo
assert Q("1.954491835") < lower < upper < Q("1.954491838")
print("PASS entropy interval in bits, width below 3/10^9")
