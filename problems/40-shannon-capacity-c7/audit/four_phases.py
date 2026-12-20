"""Independent audit of the four-phase schedule in Sections 15 and 16.

Run python3 -IB audit/four_phases.py from the problem root or the
ancillary directory, optionally with --rows PATH to compare the full
retained table to one from either direct or polynomial enumeration.
No project modules are imported. The input consists of the local
ingredients, slot changes, plans, cuts and target totals.
"""

import argparse
import gzip
import hashlib
import itertools
import json
import math
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, product
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--rows", type=Path, help="compare existing retained table")
args = parser.parse_args()
PROJECT = Path(__file__).resolve().parents[1]


def read(name):
    path = PROJECT / name
    if name == "marks/ingredients.json" and not path.is_file():
        return json.loads(gzip.decompress(path.with_suffix(".json.gz").read_bytes()))
    return json.loads(path.read_bytes())


p = read("matching/mixture-plan.json")
prev = read("matching/biased-plan.json")
assert p.keys() == prev.keys() and {k for k in p if p[k] != prev[k]} == {
    "phases",
    "x",
    "u",
    "numerator",
}
T = p["numerator"]
D = 10**30
K = 10**42
scale = 10**15
G = 10**45
assert T == 3258852129545237 * scale and T - prev["numerator"] == 324 * scale
assert 100 * 3**99 * (T - prev["numerator"]) > D
assert len(p["policies"]) == 114 and len(p["couplings"]) == 46
eta = [n for n, x in p["phases"]]
assert eta == [331730466397045, 178625356372334, 200669880905659, 288974296324962]
assert sum(eta) == scale
phases = range(4)
laws = []
for n, vectors in p["phases"]:
    vectors = iter(vectors)
    law = []
    for menu in p["policies"]:
        v = next(vectors) if len(menu) > 1 else [K]
        assert len(v) == len(menu) and all(isinstance(i, int) and i >= 0 for i in v)
        assert sum(v) == K
        law.append(v)
    assert next(vectors, None) is None
    laws.append(law)
assert sum(len(m) > 1 for m in p["policies"]) == 48
counts = [sum(a > 0 for v in law for a in v) for law in laws]
assert counts == [132, 132, 147, 138]
print("Changed fields, thresholds, conditioning and menus OK. Positive counts", counts)


def side(gn, ij):
    return [prod(law[g][j] for g, j in zip(gn, ij, strict=True)) for law in laws]


left = [side((3, 12), ij) for ij in [(0, 4), (1, 4), (1, 3), (1, 5)]]
right = [side((87, 92), ij) for ij in [(0, 0), (2, 1), (1, 3), (1, 5)]]
supports = lambda a: [[b for b, v in enumerate(row) if v] for row in a]
assert supports(left) == [[0, 1], [0, 3], [2, 3], [2]]
assert supports(right) == [[1], [0], [3], [2]]
A = [
    [Fr(sum(eta[b] * l[b] * r[b] for b in phases), scale * K**4) for r in right]
    for l in left
]
floors = [[int(v * 10**6) for v in row] for row in A]
assert floors == [
    [101437, 133240, 0, 0],
    [0, 115698, 41520, 0],
    [0, 0, 84529, 16],
    [0, 0, 0, 105973],
]
assert all((A[i][j] == 0) == (floors[i][j] == 0) for i, j in product(phases, repeat=2))
inv = [row + [Fr(i == j) for j in phases] for i, row in enumerate(A)]
for i in phases:
    inv[i] = [v / inv[i][i] for v in inv[i]]
    for k in phases:
        if k != i:
            inv[k] = [u - w * inv[k][i] for u, w in zip(inv[k], inv[i])]
assert all(inv[i][j] == int(i == j) for i, j in product(phases, repeat=2))
maxabs, ii, jj = max((abs(inv[i][j + 4]), i, j) for i, j in product(phases, repeat=2))
assert (ii, jj) == (2, 2) and maxabs == 1 / A[2][2] < 12
print(
    "A (floor millionths)",
    floors,
    "max inverse entry at",
    ii,
    jj,
    "floor scaled by 1e12",
    int(maxabs * 10**12),
)


def decode(gn):
    counts = [0] * 4
    known = [0] * 4
    event_count = 0
    for obs in product(*(range(len(p["policies"][g])) for g in gn)):
        nums = side(gn, obs)
        support = [b for b in phases if nums[b]]
        if not support:
            continue
        event_count += 1
        if len(support) > 1:
            assert support in [[0, 1], [2, 3]]
        for b in support:
            counts[b] += nums[b]
            if len(support) == 1:
                known[b] += nums[b]
    assert counts == [K ** len(gn)] * 4
    print("reachable outcomes", event_count)
    return [1 - Fr(a, b) for a, b in zip(known, counts)]


for g in (55, 94):
    assert all(
        not (any(laws[b][g][k] for b in (0, 1)) and any(laws[b][g][k] for b in (2, 3)))
        for k in range(len(p["policies"][g]))
    )
E1 = decode([3, 21, 46, 55, 71])
E2 = decode([91, 92, 93, 94, 95, 96, 113])
gamma = Fr(1, 10**9)
u = [Fr(3, 5), Fr(1, 5), Fr(1, 100), Fr(1, 100)]
v = [gamma / z for z in u]
W = {(-1, -1): gamma}
for b in phases:
    assert 0 <= E1[b] < Fr([536000, 164000, 14, 24][b], 10**6) < u[b] < 1
    assert 0 <= E2[b] < Fr([40, 60, 1, 8000][b], 10**11) < v[b] < 1
    for er, target in [(E1[b], u[b]), (E2[b], v[b])]:
        extra = (target - er) / (1 - er)
        assert 0 <= extra <= 1 and er + (1 - er) * extra == target
    assert u[b] * v[b] == gamma
    W[b, -1] = (1 - u[b]) * v[b]
    W[-1, b] = u[b] * (1 - v[b])
    W[b, b] = (1 - u[b]) * (1 - v[b])
    assert sum(W[z] for z in product((b, -1), repeat=2)) == 1
print(
    "erasure floors scaled by 1e18", *[[int(x * 10**18) for x in E] for E in (E1, E2)]
)
families = [tuple(x - 1 for x in range(5) if m >> x & 1) for m in range(1, 32)]
rects = []
for rows, cols in product(families, repeat=2):
    cells = set(product(rows, cols))
    if cells <= set(W):
        mass = sum(W[z] for z in cells)
        assert mass <= 1
        rects.append((mass, rows, cols))
assert sum(z[0] == 1 for z in rects) == 4
print(
    "support rectangles checked",
    len(rects),
    "maximal mass below one",
    max(m for m, r, c in rects if m < 1),
)


# Rational bounds, first reduce ratios to [1,2] by powers of two then use 23 terms.
def interval(x):
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    low = 2 * sum(z**j / j for j in range(1, 46, 2))
    return low, low + 2 * z**47 / (47 * (1 - z * z))


ll, lh = interval(Fr(2))
lo = hi = Fr(0)
for n in eta:
    a = Fr(n, scale)
    x = 1 / a
    e = 0
    while x > 2:
        x /= 2
        e += 1
    il, ih = interval(x)
    lo += a * (e + il / lh)
    hi += a * (e + ih / ll)
assert Fr("1.954491835") < (1 - gamma) * lo < hi < Fr("1.954491838")
print(
    "entropy floors scaled 1e18",
    int(lo * 10**18),
    int(hi * 10**18),
    "rate lower floor",
    int((1 - gamma) * lo * 10**18),
)

# Geometric checks. Each bit indexes a five-letter word. Dilate a whole set on the cyclic grid.
db = read("marks/ingredients.json")
rules = read("matching/slots.json")
factors = db["factors"]
a_grid = 7**5
universe = (1 << a_grid) - 1
masks = []
for i in range(5):
    step = 7**i
    leading = universe // ((1 << (7 * step)) - 1) * ((1 << step) - 1)
    masks.append((step, leading, leading << (6 * step)))


def neighborhood(mask, check_code=True):
    shape = mask
    for step, lo, hi in masks:
        shape |= ((shape & ~hi) << step) | ((shape & hi) >> (6 * step))
    if check_code:
        assert shape.bit_count() == 32 * mask.bit_count()
    for step, lo, hi in masks:
        shape |= ((shape & ~lo) >> step) | ((shape & lo) << (6 * step))
    return shape


def mask_of(xs):
    m = 0
    for x in xs:
        assert 0 <= x < a_grid and not m >> x & 1
        m |= 1 << x
    return m


def digits(x):
    return tuple((x // (7**i)) % 7 for i in range(5))


def transform(x):
    a, b, c, d, e = digits(x)
    return sum((z % 7) * 7**i for i, z in enumerate([a, 2 - c, e, b, 2 - d]))


seed = [mask_of(xs) for xs in factors[:7]]
hood = [neighborhood(m) for m in seed]
even = hood[1]
odd = hood[2] | hood[3]
assert not (seed[1] & odd or seed[2] & hood[3])
assert list(map(int.bit_count, seed)) == [359, 322, 19, 26, 8, 8, 8]
# Polynomial in number of concrete digits, radix larger than all coefficient bounds.
rb = 1056
assert 6329 * 7**350 < 1 << rb
X = 1 << rb


# Values (all, number with unique parity, positive minus negative unique parity)
def atom(xs):
    m = mask_of(map(transform, xs))
    n = m.bit_count()
    assert (even | odd) & m == m
    a = (m & even & ~odd).bit_count()
    b = (m & odd & ~even).bit_count()
    return m, neighborhood(m), (n * X, (a + b) * X, (a - b) * X)


def polyprod(vals):
    shift = 0
    v = 1
    for x in vals:
        if not x:
            return 0
        d = (x & -x).bit_length() - 1
        v *= x >> d
        shift += d
    return v << shift


def tensor(vals):
    return tuple(polyprod(line) for line in zip(*vals, strict=True))


def join(vals):
    return tuple(sum(line) for line in zip(*vals, strict=True))


free = (1, 0, 0)


def split(p):
    total, sing, signed = p
    assert (sing - signed) % 2 == 0
    oq = (sing - signed) // 2
    return {r: w for r, w in enumerate((total - oq, oq)) if w}


side9 = db["side"]["9"]
assert len(side9) == 9786
sf = {k: atom(factors[k]) for k in set(itertools.chain(*side9)) - {217}}
sf[217] = (universe, universe, free)
# Every other side row has to separate in at least one position.
exclusion = [0] * len(side9)
for col in zip(*side9, strict=True):
    members = defaultdict(int)
    for i, x in enumerate(col):
        members[x] |= 1 << i
    separated = {
        x: sum(m for y, m in members.items() if not sf[x][0] & sf[y][1])
        for x in members
    }
    for i, x in enumerate(col):
        exclusion[i] |= separated[x]
assert all(
    m.bit_count() == len(side9) - 1 and not m >> i & 1 for i, m in enumerate(exclusion)
)
del exclusion
nines = split(join(tensor(sf[x][2] for x in row) for row in side9))
print("Width nine checked all", math.comb(len(side9), 2), "pairs")
# Build products as node pairs. For a nonleaf, carry its terms separately from its triple.
nodes = {-k: (k, free, None, None) for k in range(1, 16)}


@lru_cache(None)
def sep(i, j):
    u, v = nodes[i], nodes[j]
    assert u[0] == v[0]
    if i == j or i < 0 or j < 0:
        return False
    if u[0] == 1:
        return not (u[2] & v[3])
    if nodes[u[2][0][0]][0] != nodes[v[2][0][0]][0]:
        return False
    for x, y in u[2]:
        for w, z in v[2]:
            if not sep(x, w) and not sep(y, z):
                return False
    return True


def glue(key, terms):
    widths = {(nodes[a][0], nodes[b][0]) for a, b in terms}
    assert key not in nodes and len(widths) == 1
    for (a, b), (c, d) in combinations(terms, 2):
        assert sep(a, c) or sep(b, d)
    nodes[key] = (
        sum(next(iter(widths))),
        join(tensor((nodes[a][1], nodes[b][1])) for a, b in terms),
        terms,
        None,
    )


ref = p["refinement"]
atoms = p["atoms"] | ref["additional"]
tests = 0
for key, rule in enumerate(ref["nodes"]):
    if isinstance(rule, str):
        m, h, series = atom(atoms[rule])
        nodes[key] = (1, series, m, h)
    else:
        assert all(-9 <= n < key for term in rule for n in term)
        glue(key, rule)
        tests += math.comb(len(rule), 2)
assert len(ref["nodes"]) == 223 and tests == 1120
checks = [
    "AD",
    "AF",
    "AH",
    "AN",
    "AW",
    "AX",
    "AZ",
    "BH",
    "BV",
    "DF",
    "DN",
    "DV",
    "DW",
    "DY",
    "DZ",
    "HN",
    "HY",
    "HZ",
    "NV",
    "VW",
    "VX",
    "FH",
    "HW",
]
books = {k: root for k, root in enumerate(ref["roots"], 1)}
assert set(books) == set(range(1, 10))
for k, root in books.items():
    assert set(root) == set(p["atoms"])
    assert all(nodes[i][0] == k for i in root.values())
    for a, b in checks:
        assert sep(root[a], root[b])
assert all(ref["nodes"][i] == a for a, i in books[1].items())
aux = db["auxiliary"]
opposite = {a: books[1][b] for a, b in aux["flip"].items()}


def private(expr):
    stack = []
    for tok in expr:
        if tok in "ab":
            stack.append((1, books[1] if tok == "a" else opposite))
        elif tok == "(":
            stack.append(tok)
        else:
            assert tok == ")"
            r, right = stack.pop()
            l, left = stack.pop()
            assert stack.pop() == "("
            root = {}
            for a, pairs in aux["binary"].items():
                v = len(nodes) + 1000
                glue(v, [(left[x] if x != "*" else -l, right[y]) for x, y in pairs])
                root[a] = v
            stack.append((l + r, root))
    assert len(stack) == 1
    return stack[0]


for i, expr in enumerate(p["private"], 19):
    k, root = private(expr)
    assert 1 <= k <= 15 and all(nodes[v][0] == k for v in root.values())
    books[i] = root
print(
    "Graph",
    tests,
    "internal comparisons;",
    len(checks) * 9,
    "output comparisons;",
    len(p["private"]),
    "private trees",
)
q = 18 + len(p["split"])
assert q == 44


def width(k):
    if k < 0:
        assert -q <= k <= -19
        k = p["split"][-k - 19]
    assert 1 <= k <= 18
    return (k - 1) % 9 + 1


def physical(seq):
    return (
        tuple(width(k) if k <= 18 else k for k in seq) if len(seq) > 1 else tuple(seq)
    )


@lru_cache(None)
def localbook(key):
    if len(key) == 1:
        (k,) = key
        if -9 <= k < 0:
            return {(0,): 1}
        if k == 9:
            return {(r,): w for r, w in nines.items()}
        assert k == 1 or 11 <= k <= 18
        n = width(k)
        return {(r,): ((367**n + (-1) ** r * 277**n) // 2) * X**n for r in (0, 1)}
    strings = list(aux["rowsets"][str(len(key))])
    if len(key) == 4:
        edits = {"NVAB": "ZVAB", "VVNV": "HVFV"}
        if key[-1] > 18:
            edits.update(HADH="VAD*", VADB="")
        else:
            edits.update(NVNA="NVFA", ZVVV="NVHV")
        strings = [edits.get(s, s) for s in strings if edits.get(s, s)]
        assert len(strings) == (28 if key[-1] > 18 else 29)

    def get(i, a):
        if a == "*":
            assert i > 18
            return -nodes[books[i]["A"]][0]
        return books[i][a]

    words = [tuple(get(i, a) for i, a in zip(key, s, strict=True)) for s in strings]
    for s, t in combinations(words, 2):
        assert any(sep(a, b) for a, b in zip(s, t, strict=True))
    result = Counter()
    for s in words:
        factors = [
            split(nodes[g][1]) if i <= 18 else {None: nodes[g][1][0]}
            for g, i in zip(s, key, strict=True)
        ]
        for out in product(*(f.items() for f in factors)):
            result[tuple(r for r, w in out)] += polyprod(w for r, w in out)
    return dict(result)


lists = set()
for m in p["policies"]:
    for n, j, *seq in m:
        if j >= 0:
            lists.add(physical(seq))
for rec in p["couplings"]:
    lists.add(physical(rec["query"][2:]))
closed = {}
for j, *seq in p["closed"]:
    assert all(k > 18 for i, k in enumerate(seq) if i != j)
    lists.add(physical(seq))
    for role, w in localbook(physical(seq)).items():
        closed[seq[j], role[j]] = w
assert set(closed) == set(product([2, 3], [0, 1]))
assert len(lists) == 103 and sum(len(localbook(k)) for k in lists) == 429
print("Physical lists and classes", len(lists), sum(len(localbook(k)) for k in lists))

# Rebuild edited rows, checking prefix constraints and private placements.
edits = {(j, s): t for j, s, t in rules}
assert len(edits) == len(rules) == 46
ids = []
rows = []
changed = 0
for i, block in enumerate(db["blocks"]):
    for _, rawrow, _ in block:
        changed += sum((j, k) in edits for j, k in enumerate(rawrow))
        ids.append(i)
        rows.append(tuple(edits.get((j, k), k) for j, k in enumerate(rawrow)))
grammar = db["grammar"]
assert len(rows) == 6329 and changed == 3498


@lru_cache(None)
def describe(i):
    op, *args = grammar[i]
    # width, pure parity, first terminal, possible internal (offset,width), polynomial.
    if op in ("+", "x"):
        assert all(0 <= j < i for j in args)
        data = [describe(x) for x in args]
        if op == "+":
            assert all(
                d[0] == data[0][0] and d[2][0] not in ("markP", "markQ") for d in data
            )
            pure = {d[1] for d in data}
            return (
                data[0][0],
                next(iter(pure)) if len(pure) == 1 else None,
                (None, None),
                set().union(*(d[3] for d in data)),
                sum(d[4] for d in data),
            )
        a, b = data
        assert b[2][0] not in ("markP", "markQ") and not (a[3] and b[3])
        par = a[1] ^ b[1] if a[1] != None and b[1] != None else None
        return (
            a[0] + b[0],
            par,
            a[2],
            a[3] | {(off + a[0], w) for off, w in b[3]},
            polyprod([a[4], b[4]]),
        )
    (k,) = args
    if op == "seed":
        return 1, {1: 0, 2: 1, 3: 1}.get(k), (op, k), set(), len(factors[k]) * X
    if op in ("P", "Q"):
        return k, None, (op, k), {(0, k)}, closed[k, int(op == "Q")]
    assert op in ("markP", "markQ", "*")
    return k, None, (op, k), set(), 1


@lru_cache(None)
def proof(i, j):
    if i == j:
        return False
    a, b = describe(i), describe(j)
    assert a[0] == b[0]
    u, *xx = grammar[i]
    v, *yy = grammar[j]
    if u == v == "seed":
        return not (hood[xx[0]] & seed[yy[0]])
    if (a[1], b[1]) in [(1, 0), (0, 1)]:
        return True
    if {u, v} == {"P", "Q"}:
        return True
    if (u in ["markQ", "Q"] and b[1] == 0) or (v in ["markQ", "Q"] and a[1] == 0):
        return True
    if u == "+":
        return all(proof(k, j) for k in xx)
    if v == "+":
        return all(proof(i, k) for k in yy)
    if u == v == "x" and describe(xx[0])[0] == describe(yy[0])[0]:
        return any(proof(s, t) for s, t in zip(xx, yy, strict=True))
    return False


seen = set()


def inspect(i):
    if i in seen:
        return
    seen.add(i)
    kind, *children = grammar[i]
    if kind in ("+", "x"):
        for c in children:
            inspect(c)
        if kind == "+":
            assert all(proof(a, b) for a, b in combinations(children, 2))


for row in rows:
    for i in row:
        inspect(i)
print(
    "Edited active nodes and union comparisons",
    len(seen),
    sum(math.comb(len(grammar[i]) - 1, 2) for i in seen if grammar[i][0] == "+"),
)
types = []
for menu in p["policies"]:
    specs = set()
    assert sum(n for n, *_ in menu) == K and len(
        {tuple(tag) for n, *tag in menu}
    ) == len(menu)
    for n, j, *seq in menu:
        assert n > 0
        if j == -1:
            assert len(seq) == 1
            specs.add((True, width(seq[0])))
        else:
            assert 0 <= j < len(seq) <= 4
            if len(seq) == 1:
                w = width(abs(seq[j]))
            else:
                w = seq[j]
                assert 1 <= w <= 9
            specs.add((False, w))
    assert len(specs) == 1
    types.append(next(iter(specs)))
groups = {}
for g, rec in enumerate(p["couplings"], 114):
    first, second = rec["slots"]
    i, j, *seq = rec["query"]
    assert (
        i != j
        and 0 <= i < len(seq) <= 4
        and 0 <= j < len(seq)
        and first != second
        and 1 <= seq[i] <= 9
        and 1 <= seq[j] <= 9
    )
    assert len(rec["rows"]) == 4
    for row in rec["rows"]:
        assert row not in groups
        groups[row] = g, first, second, seq[i], seq[j]
Ltab = [Counter() for i in range(5)]
Rtab = [Counter() for i in range(5)]
Ltags = []
Rtags = []
groupcheck = defaultdict(list)
inter = 0
for ix, row in enumerate(rows):
    d = [describe(t) for t in row]
    assert [x[0] for x in d] == [7, 13, 10]
    assert not d[0][3] and not d[2][3] and d[1][3] <= {(9, 2), (9, 3)}
    inter += bool(d[1][3])
    w = polyprod(x[4] for x in d)
    assert w > 0 and w.bit_length() <= 71 * rb
    marks = {
        j: (r[1], int(r[0] == "markQ"))
        for j, (_, _, r, _, _) in enumerate(d)
        if r[0] in ("markP", "markQ")
    }
    offers = p["order"][ix]
    assert (
        len(marks) <= 2
        and set(offers) <= marks.keys()
        and len(set(offers)) == len(offers)
    )

    def tag(side, order, marks=marks, ix=ix):
        out = {}
        for j, g in zip(marks, p[side][ix], strict=True):
            assert 0 <= g < 114 and types[g] == (j in order, marks[j][0])
            out[j] = (g, marks[j][1])
        return out

    lt = tag("left", offers)
    sq = tuple((j, *lt[j]) for j in offers)
    aq = {j: v for j, v in lt.items() if j not in offers}
    Ltags.append((sq, aq))
    Ltab[ids[ix]][tuple(lt[j] for j in offers), tuple(aq.values())] += w
    if ix in groups:
        g, s, t, k, l = groups[ix]
        assert set(marks) in [{s}, {s, t}] and marks[s][0] == k
        if marks[s][1]:
            assert marks[t][0] == l
            code = 1 + marks[t][1]
        else:
            assert t not in marks and d[t][2] == ("*", l)
            code = 0
        groupcheck[g].append((code, ids[ix]))
        rt = {j: (g, r) for j, (_, r) in marks.items()}
        rt_key = ((g, code),)
    else:
        rt = tag("tags", [])
        rt_key = tuple(rt.values())
    Rtags.append(((), rt))
    Rtab[ids[ix]][(), rt_key] += w
assert inter == 6055 and len(groupcheck) == 46
assert all(
    sorted(tags) == [(0, 0), (1, 0), (2, 1), (2, 3)] for tags in groupcheck.values()
)
print("Group first row order", Counter(t[0][0] for t in groupcheck.values()))


def specials(side, row):
    sq, aq = side[row]
    assert ids[row] == 0
    return sorted([(j, g) for j, g, _ in sq] + [(j, g) for j, (g, _) in aq.items()])


assert specials(Ltags, 970) == [(0, 3), (2, 12)] and specials(Rtags, 768) == [
    (0, 87),
    (1, 92),
]
for side, where in [
    (Ltags, [(5, 3), (50, 21), (282, 46), (324, 55), (795, 71)]),
    (
        Rtags,
        [(323, 91), (324, 92), (326, 93), (327, 94), (328, 95), (330, 96), (684, 113)],
    ),
]:
    print(
        "Decoder addresses",
        [(r, j, g) for r, g in where for j, z in specials(side, r) if z == g],
    )
    assert all(len([j for j, z in specials(side, r) if z == g]) == 1 for r, g in where)
pairs = [(0, 0), (1, 2), (2, 3), (3, 4), (4, 1)]
edges = {(0, 1), (0, 3), (1, 4), (2, 3), (2, 4)}
assert all(
    (a, c) in edges or tuple(sorted((b, d))) in edges
    for (a, b), (c, d) in combinations(pairs, 2)
)
# Test all necessary pairs, eliminating comparisons with fixed separators in bulk.
to_cover = [
    sum(1 << j for j, b in enumerate(ids) if b == i or (i, b) in edges)
    for i in range(5)
]
fixed = []
for column in zip(*rows, strict=True):
    code = defaultdict(int)
    for ix, sym in enumerate(column):
        code[sym] |= 1 << ix
    fixed.append({x: sum(m for y, m in code.items() if proof(x, y)) for x in code})
compared = 0
kinds = Counter()
gc = Counter()
rare = Counter()
for i, row in enumerate(rows):
    need = to_cover[ids[i]] & ~((1 << (i + 1)) - 1)
    compared += need.bit_count()
    for j, x in enumerate(row):
        need &= ~fixed[j][x]
    while need:
        z = need.bit_length() - 1
        need ^= 1 << z
        for side, name in [(Ltags, "left"), (Rtags, "right")]:
            a, r = side[i]
            b, s = side[z]
            witness = None
            for slot, (g, role) in r.items():
                if s.get(slot) == (g, role ^ 1):
                    witness = "request"
                    if g >= 114:
                        assert groups[i] == groups[z]
                        gc[g] += 1
                    break
            if not witness:
                assert name == "left" and a != b
                where = next(
                    k for k, pair in enumerate(zip(a, b)) if pair[0] != pair[1]
                )
                sl, g, role = a[where]
                assert b[where] == (sl, g, role ^ 1)
                witness = "supply" + str(where + 1)
                for index, (_, _, label) in enumerate(p["policies"][g]):
                    if abs(label) == 34:
                        rare[g, where] += 1
                        assert any(law[g][index] for law in laws)
            kinds[name, witness] += 1
assert compared == 12875466 and kinds == {
    ("left", "request"): 3648,
    ("right", "request"): 11766,
    ("left", "supply1"): 6210,
    ("left", "supply2"): 1908,
}
assert len(gc) == 46 and set(gc.values()) == {5}
print(
    "Required per side",
    compared,
    "all witnesses",
    dict(kinds),
    "group requests",
    sum(gc.values()),
    "rare pool",
    dict(rare),
)
print(
    "Rare supply policy 54",
    p["policies"][54],
    "conditional weights",
    [law[54] for law in laws],
)
print("Table lengths", list(map(len, Ltab)), list(map(len, Rtab)))

# Build integer alternatives on each side. No Cartesian enumeration or supplied numeric code.
cuts = read("matching/mixture-cuts.json")
assert len(cuts) == 90 and all(ask == sorted(ask) and m > 0 for sig, ask, m in cuts)
take = {(tuple(sig), tuple(ask)): m for sig, ask, m in cuts}
assert len(take) == 90
assert Counter((len(s), len(a)) for s, a in take) == {
    (1, 0): 77,
    (2, 0): 7,
    (0, 2): 1,
    (0, 1): 1,
    (1, 2): 4,
}
assert {(s, a) for s, a in take if a} == {
    ((), (27, 42)),
    ((), (35,)),
    ((6,), (6, 28)),
    ((6,), (6, 29)),
    ((29,), (6, 29)),
    ((33,), (33, 85)),
}
assert all(len(a) == len(set(a)) for s, a in take)
h = [10**350]
for i in range(70):
    h.append(h[-1] * D**5 // T**5)
assert len(p["x"]) == len(p["u"]) == 88 and min(p["x"] + p["u"]) > 0


@lru_cache(None)
def price(poly):
    w = 0
    for f in h:
        poly, n = divmod(poly, X)
        w += n * f
        if not poly:
            break
    assert not poly
    result = w * G // h[0]
    assert result > 0
    return result


def actions(b):
    res = defaultdict(list)

    def ask(g, prob, local, seq):
        for vector, W in localbook(physical(seq)).items():
            role = vector[local[0]]
            if len(local) == 2 and role:
                role += vector[local[1]]
            requests = tuple(
                2 * (abs(k) - 1) + vector[i]
                for i, k in enumerate(seq)
                if i not in local and k <= 18
            )
            amt = (
                price(W)
                * prob
                * prod(p["x"][i] for i in requests)
                // (K * D ** len(requests))
            )
            assert amt > 0
            res[g, role].append((amt, requests))

    for g, menu in enumerate(p["policies"]):
        for prob, (_, j, *seq) in zip(laws[b][g], menu, strict=True):
            if not prob:
                continue
            if j == -1:
                for role in (0, 1):
                    res[g, role].append((prob * (G // K), 2 * (abs(seq[0]) - 1) + role))
            else:
                ask(g, prob, (j,), seq)
    for g, rec in enumerate(p["couplings"], 114):
        i, j, *seq = rec["query"]
        ask(g, K, (i, j), seq)
    return res


def generate(table, choices, b, right):
    for (sup, req), poly in table.items():
        x = price(poly)
        if right:
            x = x * eta[b] // scale
        assert x > 0
        x *= G ** (2 - len(sup) - len(req))
        for selections in product(*(choices[key] for key in sup + req)):
            s = tuple(item for w, item in selections[: len(sup)])
            r = tuple(
                sorted(
                    itertools.chain.from_iterable(
                        item for w, item in selections[len(sup) :]
                    )
                )
            )
            yield s, r, x * prod(w for w, item in selections)


def subsets(tup):
    for size in range(1 + len(tup)):
        yield from combinations(tup, size)


def collect(rows):
    total = Counter()
    occurrence = defaultdict(Counter)
    distinct = defaultdict(Counter)
    budget = Counter()
    for s, a, w in rows:
        total[s] += w
        if len(a) <= 2:
            budget[s, a] += w
        for i in a:
            occurrence[s][i] += w
        for i in set(a):
            distinct[s][i] += w
    return total, occurrence, distinct, budget


rawmass = Counter()
parent = defaultdict(Counter)
available = Counter()
missed = set()
alt = reps = 0
sizes = []
for b in phases:
    choices = actions(b)
    sigs = set()
    for i, j in pairs:
        lr = list(generate(Ltab[i], choices, b, False))
        rr = list(generate(Rtab[j], choices, b, True))
        sizes.append((len(lr), len(rr)))
        alt += len(lr) * len(rr)
        sigs.update(s for s, a, w in lr)
        # Count distinct-occurrence combinations by exclusion of forbidden subsets on the right.
        contains = Counter()
        for s, a, w in rr:
            assert s == ()
            if len(set(a)) == len(a):
                contains.update(subsets(a))
        for s, a, w in lr:
            good = 0
            if len(set(a)) == len(a):
                good = sum((-1) ** len(u) * contains[u] for u in subsets(a))
            assert 0 <= good <= len(rr)
            reps += len(rr) - good
        lv, lc, ld, lbudget = collect(lr)
        rv, rc, rd, rbudget = collect(rr)
        right = rv[()]
        for s, left in lv.items():
            rawmass[s] += left * right
            for k in lc[s].keys() | rc[()].keys():
                v = lc[s][k] * right + rc[()][k] * left
                parent[s][k] += v
                if v > left * right - (left - ld[s][k]) * (right - rd[()][k]):
                    missed.add(k)
        for s, r in take:
            available[s, r] += lbudget[s, r] * rbudget[(), ()]
            if r:
                available[s, r] += lbudget[s, ()] * rbudget[(), r]
    print("Phase", b, "signatures", len(sigs), "sizes", sizes[-5:])
    assert len(sigs) == [526, 527, 634, 567][b]
print("Alternatives", alt, "repetitions", reps, "types affected", len(missed))
assert alt == 39837111 and reps == 1918092 and len(missed) == 24 and len(rawmass) == 800
pre = {s: prod(p["u"][k] for k in s) * D ** (2 - len(s)) for s in rawmass}
div = math.gcd(*pre.values())
C = {s: w // div for s, w in pre.items()}
Y = math.lcm(*C.values())
V = {s: w * C[s] for s, w in rawmass.items()}
U = {s: [parent[s][i] * C[s] for i in range(88)] for s in rawmass}


def inventories():
    supply = [sum(v * s.count(i) for s, v in V.items()) for i in range(88)]
    demand = [sum(col) for col in zip(*U.values(), strict=True)]
    return supply, demand


left, right = inventories()
assert all(l != r for l, r in zip(left, right))
assert [k for k, (l, r) in enumerate(zip(left, right)) if r > l] == [27, 29, 35, 85]
ratios = {}
for (s, a), m in take.items():
    ratios[s, a] = available[s, a] * C[s] // m
    assert ratios[s, a] >= 1
    V[s] -= m
    for i in a:
        U[s][i] -= m
B, A = inventories()
assert (
    B == A
    and min(B) > 0
    and min(V.values()) > 0
    and min(min(r) for r in U.values()) >= 0
)
Z0 = sum(V.values())
Z = Z0 * Y
print("Pre-imbalance negative at", [i for i in range(88) if left[i] < right[i]])
print(
    "Cut margin minimum",
    min((v, k) for k, v in ratios.items()),
    "removed floor ×1e24",
    sum(take.values()) * 10**24 // Z0,
)
assert min((v, k) for k, v in ratios.items()) == (1832612318748, ((29,), (6, 29)))
for i, f in ((66, 583), (67, 264)):
    print(
        "Rare offer",
        i,
        "floor ×1e15",
        B[i] * scale // Z0,
        "singleton budget floor / cut",
        ratios[(i,), ()],
    )
    assert B[i] * scale // Z0 == f
assert sum(take.values()) * scale < Z0
assert tuple(k.bit_length() for k in [Z0, Y, Z]) == (1009, 4429, 5438)
digest = hashlib.sha256(hex(Z).encode()).hexdigest()
assert digest == "27caa3cc409fb9ced0c554da09562fc08282a6c9207b78221e653d3791e97cab"
print("Z digest", digest)
scores = {}
for s, c in C.items():
    top = Z0 * prod(B[i] * D for i in s)
    bot = c * G**6 * prod((B[i] + B[i ^ 1]) * p["x"][i] for i in s)
    assert top * 10**12 > bot * (10**12 + 1)
    scores[s] = (top - bot) * 10**35 // bot
floors = sorted((v, s) for s, v in scores.items())
assert floors[0] == (116749991390117148889256, (3, 6)) and floors[1][0] > floors[0][0]
print("Two smallest gain floors", floors[:2])
table = [[list(s), C[s], V[s], U[s]] for s in sorted(V)]
canonical = (json.dumps(table, separators=(",", ":")) + "\n").encode()
row_digest = hashlib.sha256(canonical).hexdigest()
assert row_digest == "215bdb2802822f27422eeed4b717ba7a159d56d3f641ba763b5be1c52cca7548"
print("SHA-256 of all retained rows", row_digest)
if args.rows:
    assert canonical == args.rows.read_bytes()
    print("All 800 entries and 70,400 demand cells agree with", args.rows)
del table, canonical
saved = read("matching/mixture-totals.json")
assert saved == {
    "threshold": T,
    "choices": alt,
    "signatures": len(V),
    "reductions": len(take),
    "removed": sum(take.values()),
    "remaining": Z0,
    "multiple": hex(Y),
    "scaled_bits": Z.bit_length(),
    "supply": B,
    "minimum": floors[0][0],
    "at": list(floors[0][1]),
}
print("Retained table and totals verified against independent reconstruction.")

# Factorial cancellation for the actual smallest counts after division by L.
L = R = 10**40
F = L * R
N = 10**500 * Z
H = 10**24
U0 = N // L
assert (
    N % (L * Z0) == 0
    and U0 // Z0 == 10**460 * Y
    and all(Y % c == 0 for c in C.values())
)
count = {s: U0 // Z0 * v for s, v in V.items()}
assert sum(count.values()) == U0
byfirst = Counter()
bygroup = Counter()
byrole = Counter()
for s, n in count.items():
    for idx in range(2):
        g = s[0] if idx else -1
        if idx == len(s):
            bygroup[g, 0] += n
            break
        k, r = divmod(s[idx], 2)
        bygroup[g, k + 1] += n
        byrole[g, k + 1, r] += n
        if idx == 0:
            byfirst[s[0]] += n
assert [
    sum(byrole[g, i // 2 + 1, i % 2] for g in range(-1, 88)) for i in range(88)
] == [U0 // Z0 * b for b in B]
formal = Counter()
for g in range(-1, 88):
    size = U0 if g == -1 else byfirst[g]
    assert sum(bygroup[g, k] for k in range(q + 1)) == size
    formal[size] += 1
    for k in range(q + 1):
        bucket = bygroup[g, k]
        formal[bucket] -= 1
        if k:
            assert byrole[g, k, 0] + byrole[g, k, 1] == bucket
            formal[bucket] += 1
            for r in (0, 1):
                formal[byrole[g, k, r]] -= 1
formal[U0] -= 1
for n in count.values():
    formal[n] += 1
assert not any(c for n, c in formal.items() if n > 1)
# Spare test with noncontiguous ranks consumed, after releasing unused reservations of three.
ranklist = list(range(8))
used = {}
for local in [{1: 1}, {0: 0, 2: 1}, {0: 0, 2: 1}]:
    places = ranklist[:3]
    for j, r in local.items():
        used[places[j]] = r
        ranklist.remove(places[j])
assert set(used) == {0, 1, 2, 3, 5}
passed = 0
for perm in itertools.permutations(range(8)):
    linked = {perm[k]: r for k, r in used.items()}
    if (
        set(linked) == set(range(5))
        and linked[0] + linked[1] == linked[2] == linked[3] + linked[4] == 1
    ):
        passed += 1
assert Fr(passed, math.factorial(8)) == Fr(
    math.comb(2, 1) ** 2, math.comb(8, 3) * math.comb(5, 2)
)
print(
    "Factorial cancellation at N/L. Exhaustive sparse-rank case",
    passed,
    "/",
    math.factorial(8),
)


# Sufficient logarithmic estimates entirely by fractions.
def e_lower(x):
    return sum(x**j / math.factorial(j) for j in range(13))


assert e_lower(Fr("0.7")) > 2 and e_lower(Fr("2.5")) > 10
assert 123 > 41 * Fr("2.5") and 1 + 2 * R < 10**41 and 64 < 2**7
assert 3 * D < T < 4 * D and 800 < 2**10 and 6 * 192 * 3 < 4096
assert len(types) + len(p["couplings"]) == 160
assert (
    q <= 63
    and 8192 * 63 == 516096
    and 1 + Fr(1, L) + Fr(516096, R) < 2
    and 2 + Fr(516096, F) < 3
)
loss = Fr(5, L) + 2100 * (Fr(2, L) + Fr(516096, R)) * Fr("1.4") + 124 * Fr(516096, R)
assert loss < Fr(1, 10**30) and Z < 2**30000 and alt + len(C) + 1 < 10**30
assert 2 * 10**30 * L * (2 * N.bit_length() + 200 * H) < N
lower = (H - 1) * (Fr(1, 10**12 + 1) - loss) - 10 - 4 * 2100 * Fr("1.4") - 1
assert (
    lower > 10**10
    and 2100 * (3 + 2 * H) < 10**28
    and 10**40 * lower > 10**28 * Fr("1.4")
)
print("Weight lower bound integer part", int(lower), "loss scaled 1e40", loss * 10**40)
# Independently solve C_i/n_i affine recursion by its fixed point (positive depths).
beta = Fr(sum(B), Z0)
delta = Fr(sum(v for s, v in V.items() if len(s) == 2), Z0)
assert 0 < beta < 2 and 0 < delta < 1
g = Fr(4096 * q, R)
fixed = (1 + delta / L) / (1 - g)
for prime, expect in [(10**9 + 7, 350343799), (10**9 + 9, 741739541)]:

    def residue(x, prime=prime):
        return x.numerator * pow(x.denominator, -1, prime) % prime

    y1 = (residue(fixed) + residue(1 - fixed) * pow(residue(g), H - 1, prime)) % prime
    root = (residue(beta) + residue(g / L) * y1) % prime
    desc = (
        H * residue(fixed)
        + residue((1 - fixed) / (1 - g)) * (1 - pow(residue(g), H, prime))
    ) % prime
    result = 10**40 * 2100 * N * pow(F, H, prime) * (root + desc) % prime
    assert result == expect
    print("Length residue", prime, result)
print("PASS independent reconstruction of the four-phase certificate")
