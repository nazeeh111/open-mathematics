"""Table-only verification of the two certificates with private entries.

From a separate fresh-context Codex review. Run from the problem directory.
"""

# Independent review using table data only. All calculations integral unless explicitly Fraction.
from pathlib import Path
import argparse
import json, gzip, hashlib, math
from fractions import Fraction as F
from itertools import product, combinations
from functools import cache, reduce
from collections import Counter, defaultdict

if not __debug__:
    raise RuntimeError("assertions required")


def load(p):
    return json.loads(Path(p).read_bytes())


doc = json.loads(gzip.decompress(Path("marks/ingredients.json.gz").read_bytes()))
rules = load("matching/slots.json")
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--tuned", action="store_true")
second_case = args.parse_args().tuned
prefix = "tuned" if second_case else "both"
plan = load("matching/" + prefix + "-plan.json")
claim = load("matching/" + prefix + "-totals.json")
X = load("data/bpz_seed.json")
rates = load("marks/comparisons.json")
rates["liu"] = load("data/liu.json")
t = F("3.258851323302" if second_case else "3.258851288707")
D = 10**30
G = 10**45
P = 10**42
assert t * D == plan["numerator"] == claim["threshold"]
assert len(rates) == 19
for n, l in [(367, 5), (134753, 10)] + [(int(r["M"]), r["dimension"]) for r in rates.values()]:
    assert t**l > n
for tp in (F("3.258850451860"), F("3.258849407268533348890148094957")):
    assert t > tp > 3 and 100 * 3**99 * (t - tp) > 1 and t**100 > tp**100 + 1
x = F("3.317667207394095392733208298072381372")
assert x**3 + 7 * x * x - 49 * x + 49 > 0
if second_case:
    ref = F("3.258851288707")
    assert 100 * 3**99 * (t - ref) > 1 and t**100 > ref**100 + 1
    assert x - t == F("0.058815884092095392733208298072381372")
    assert t - F("3.258849407268533348890148094957") == F("0.000001916033466651109851905043")
else:
    assert x - t == F("0.058815918687095392733208298072381372")
    assert t - F("3.258850451860") == F("0.000000836847") and t - F(
        "3.258849407268533348890148094957"
    ) == F("0.000001881438466651109851905043")
print("Threshold, cubic sign, increments, 21 exact powers, e>=100 comparisons pass")


def w(k):
    return (abs(k) - 1) % 9 + 1


def typ(pool, role):
    assert 1 <= pool <= 18 and role in (0, 1)
    return 2 * (pool - 1) + role


action = plan["policies"]
assert 1 <= len(action) <= 192 and all(1 <= len(z) <= 512 for z in action)
kind = []
lists = set()
checks = Counter()
for h, dist in enumerate(action):
    assert sum(x[0] for x in dist) == P and all(type(k) == int for x in dist for k in x)
    assert len(set(tuple(x[1:]) for x in dist)) == len(dist)
    choices = set()
    for n, j, *b in dist:
        assert n > 0
        if j == -1:
            assert len(b) == 1 and b[0] in range(1, 19)
            checks[0] += 1
        else:
            assert 0 <= j < len(b) <= 4
            if len(b) > 1:
                assert 1 <= b[j] <= 9 and min(b) > 0 and max(b) <= 18 + len(plan["private"])
            else:
                assert -9 <= b[0] <= -1 or 1 <= b[0] <= 9 or 11 <= b[0] <= 18
            checks[len(b)] += 1
            lists.add(tuple(b))
        choices.add((j == -1, w(b[j])))
    (z,) = choices
    kind.append(z)
print(
    "Instruction counts incl supply 0",
    checks,
    "nominal list count",
    len(lists),
    "physical",
    len({tuple(w(k) if len(b) > 1 and k <= 18 else k for k in b) for b in lists}),
)
assert checks == ({0: 20, 1: 15, 3: 26, 4: 28} if second_case else {0: 26, 1: 15, 3: 26, 4: 26})
assert sum(a for a, k in kind) == (19 if second_case else 22)
assert len(kind) == (71 if second_case else 75)
assert second_case or action[4] == [
    [int(F("0.083670028955589") * P), -1, 5],
    [int(F("0.916329971044411") * P), -1, 14],
]
# Construct 5-letter binary-cube translations with masks defined by geometric sums.
LEN = 7**5
ALL = (1 << LEN) - 1
AX = []
for i in range(5):
    d = 7**i
    lo = (ALL // ((1 << (7 * d)) - 1)) * ((1 << d) - 1)
    AX.append((d, lo))


def step(S, d, lo):
    return ((S << (d)) & ALL & ~lo) | ((S >> (6 * d)) & lo)


def cube(points):
    m = sum(1 << i for i in points)
    assert all(0 <= i < LEN for i in points) and m.bit_count() == len(points) > 0
    for d, j in AX:
        m |= step(m, d, j)
    assert m.bit_count() == 32 * len(points)
    return m


def halo(points):
    m = cube(points)
    for d, lo in AX:
        m |= ((m >> d) & ~(lo << (6 * d))) | ((m & lo) << (6 * d))
    return m


fun = doc["factors"]
assert len(fun) == 217 and [len(a) for a in fun[:7]] == [359, 322, 19, 26, 8, 8, 8]
C = list(map(cube, fun)) + [ALL]
B, N, A, D0, O, H, V = map(set, fun[:7])
assert (
    set(X["PH"]) == H
    and set(X["PV"]) == V
    and {p[0] for p in X["private_pairs"]} == O
    and set(X["I0"]) - O == B
)
assert (N | A | D0) == set(X["X"]) and len(N | A | D0) == 367
cube(N | A | D0)
hh, vv = halo(H), halo(V)
for i in X["X"]:
    assert ((hh >> i) & 1) == (i in D0) and ((vv >> i) & 1) == (i in A)
even = halo(N)
odd = halo(A | D0)


def par(i):
    return frozenset(q for q, h in enumerate((even, odd)) if (h >> i) & 1)


def digits(i):
    return [(i // d) % 7 for d, lo in AX]


def emit(*a):
    return sum((i % 7) * d for (d, lo), i in zip(AX, a, strict=True))


@cache
def rot(i):
    a, b, c, d, e = digits(i)
    return emit(a, 2 - c, e, b, 2 - d)


def second(i):
    a, b, c, d, e = digits(i)
    return emit(2 - b, d, a, 2 - c, e)


seeds2 = {tag: list(map(second, v)) for tag, v in zip("BNADOHV", fun[:7])}
ten = set()
for a, b in ["BB", "HD", "VA", "DV", "AH", "ON", "NO"]:
    ten.update(product(seeds2[a], seeds2[b]))
assert len(ten) == 134753
cnt = Counter()
for line in Path("data/exchanges.txt").read_text().splitlines():
    if not line.strip() or line.startswith("#"):
        continue
    t0, i, j = line.split()
    pt = int(i), int(j)
    assert (pt in ten) == (t0 == "-")
    if t0 == "-":
        ten.remove(pt)
    else:
        ten.add(pt)
    cnt[t0] += 1
assert cnt == {"+": 272, "-": 272}
fib = defaultdict(list)
qcount = 0


@cache
def pc(i):
    return par(i)


for i, j in ten:
    fib[i].append(j)
    qcount += int(pc(i).isdisjoint(pc(j)))
assert len(ten) == 134753 and qcount == 27512
Cx = {x: cube([x]) for x in fib}
Cy = {x: cube(y) for x, y in fib.items()}
for x, y in combinations(Cx, 2):
    assert not ((Cx[x] & Cx[y]) and (Cy[x] & Cy[y]))
print("Seed, all 5-letter factors, length 10 and parity split pass")


# Use sparse polynomial of (number of specified groups, set of parities).
def mul(A, B):
    z = Counter()
    for (d, p), v in A.items():
        for (e, q), u in B.items():
            s = frozenset(i ^ j for i in p for j in q)
            z[(d + e, s)] += v * u
    return z


UNIT = {(0, frozenset({0})): 1}
FREE = {(0, frozenset({0, 1})): 1}


def addall(L):
    z = Counter()
    for a in L:
        z.update(a)
    return z


def classify(A, priv=False):
    out = defaultdict(Counter)
    for (d, p), v in A.items():
        out[None if priv else int(0 not in p)][d] += v
    return out


def poly(A, B):
    z = Counter()
    for d, u in A.items():
        for e, v in B.items():
            z[d + e] += u * v
    return z


def prodpoly(A):
    return reduce(poly, A, {0: 1})


FT = [Counter((1, pc(rot(i))) for i in r) for r in fun] + [FREE]
assert all(all(k[1] for k in h) for h in FT)
side = {1: {0: {1: 322}, 1: {1: 45}}, 2: {0: {2: len(ten) - qcount}, 1: {2: qcount}}}


def compatible_pairs(rows, compat):
    # Intersect suffix rows which remain confusable with the current prefix.
    open_rows = [(1 << i) - 1 for i in range(len(rows))]
    for col in zip(*rows, strict=True):
        groups = defaultdict(int)
        for i, u in enumerate(col):
            groups[u] |= 1 << i
        neighbors = {u: sum(b for v, b in groups.items() if compat(u, v)) for u in groups}
        for i, u in enumerate(col):
            open_rows[i] &= neighbors[u]
    return open_rows


pairs = 0
for k, rows in doc["side"].items():
    k = int(k)
    assert 3 <= k <= 9 and all(len(r) == k and min(r) >= 0 and max(r) <= 217 for r in rows)
    assert not any(compatible_pairs(rows, lambda i, j: C[i] & C[j]))
    pairs += math.comb(len(rows), 2)
    side[k] = classify(addall(reduce(mul, [FT[x] for x in r], UNIT) for r in rows))
assert pairs == 63369790 and set(side) == set(range(1, 10))
print("Side rows", pairs, "pairs pass")

grammar = doc["grammar"]
assert len(grammar) == 1444
width = []
mark = []
pure = []
count = []


@cache
def sep(i, j):
    if width[i] != width[j]:
        return False
    if {pure[i], pure[j]} == {0, 1}:
        return True
    a, *x = grammar[i]
    b, *y = grammar[j]
    if (a in ("Q", "markQ") and pure[j] == 0) or (b in ("Q", "markQ") and pure[i] == 0):
        return True
    if {a, b} == {"P", "Q"}:
        return True
    if a == b == "seed":
        return not C[x[0]] & C[y[0]]
    if a == "+":
        return all(sep(p, j) for p in x)
    if b == "+":
        return all(sep(i, q) for q in y)
    if a == b == "x" and width[x[0]] == width[y[0]]:
        return sep(x[0], y[0]) or sep(x[1], y[1])
    return False


unions = 0
for i, r in enumerate(grammar):
    op, *args = r
    a = m = None
    if op in ("x", "+"):
        assert all(0 <= j < i for j in args)
        if op == "x":
            p, q = args
            k = width[p] + width[q]
            m = mark[p]
            assert mark[q] is None
            W = poly(count[p], count[q])
            if pure[p] != None and pure[q] != None:
                a = pure[p] ^ pure[q]
        else:
            (k,) = {width[j] for j in args}
            assert all(mark[j] is None for j in args)
            for p, q in combinations(args, 2):
                assert sep(p, q)
                unions += 1
            W = addall(count[j] for j in args)
            if len({pure[j] for j in args}) == 1:
                a = pure[args[0]]
    elif op == "seed":
        (j,) = args
        assert 0 <= j <= 6
        k, W, a = 1, {1: len(fun[j])}, {1: 0, 2: 1, 3: 1}.get(j)
    else:
        (k,) = args
        assert k >= 1
        if op in ("P", "Q"):
            W = side[k][int(op == "Q")]
        elif op in ("markP", "markQ", "*"):
            W = {0: 1}
            if op != "*":
                assert k <= 9
                m = (k, int(op == "markQ"))
        else:
            raise Exception(op)
    assert W and max(W) + (m[0] if m else 0) <= k
    width.append(k)
    mark.append(m)
    pure.append(a)
    count.append(W)
assert unions == 695
assert len(rules) == 46
replace = {(p, x): y for p, x, y in rules}
assert len(replace) == len(rules) and all(
    width[x] == width[y] and p in range(3) for p, x, y in rules
)
out = [(0, 0), (1, 2), (2, 3), (3, 4), (4, 1)]
graph = {frozenset(map(int, x)) for x in ["01", "03", "14", "23", "24"]}
assert list(map(tuple, doc["scheme"]["rows"])) == out
assert all(any(frozenset(pair) in graph for pair in zip(x, y)) for x, y in combinations(out, 2))
assert len(plan["left"]) == len(plan["tags"]) == 6329
structure = []
groups = [[], []]
witness_counts = [Counter(), Counter()]
row_counts = [Counter(), Counter()]
changed = 0
for b, block in enumerate(doc["blocks"]):
    for g in groups:
        g.append(defaultdict(Counter))
    for _, states, offer in block:
        idx = len(structure)
        assert sorted(offer) == [i for i, s in enumerate(states) if mark[s]]
        row = [replace.get((i, s), s) for i, s in enumerate(states)]
        assert [width[x] for x in row] == [7, 13, 10]
        changed += sum(x != y for x, y in zip(row, states))
        slots = [i for i, s in enumerate(row) if mark[s]]
        assert len(slots) <= 2 and set(offer) <= set(slots)
        loc = []
        for lr, sidekey in enumerate(["left", "tags"]):
            supply = offer if not lr else []
            request = [i for i in slots if i not in supply]
            tags = {}
            for s, h in zip(slots, plan[sidekey][idx], strict=True):
                k, a = mark[row[s]]
                assert 0 <= h < len(kind) and kind[h] == (s in supply, k)
                tags[s] = (h, a)
            sig = tuple(tags[i] for i in supply)
            req = tuple(tags[i] for i in request)
            L = prodpoly(count[x] for x in row)
            assert max(L) + sum(mark[row[s]][0] for s in slots) <= 30
            groups[lr][b][sig, req].update(L)
            row_counts[lr][len(sig), len(req)] += 1
            loc.append(([(i, *tags[i]) for i in supply], {i: tags[i] for i in request}))
        structure.append((b, row, loc))
assert changed == 3498 and len(structure) == 6329
tables = (
    [[396, 369, 276, 369, 253], [398, 357, 291, 357, 287]]
    if second_case
    else [[414, 386, 295, 386, 276], [389, 343, 291, 343, 287]]
)
assert [list(map(len, side_rows)) for side_rows in groups] == tables
# First exclude geometrically separated row pairs only. All remaining checks by slot.
hits = compatible_pairs([r for b, r, x in structure], lambda a, b: not sep(a, b))
blocks = [0] * 5
for i, (bi, ri, xi) in enumerate(structure):
    blocks[bi] |= 1 << i
obligations = [
    sum(m for j, m in enumerate(blocks) if b == j or frozenset([b, j]) in graph) for b in range(5)
]
details = Counter()
for i, (bi, ri, xi) in enumerate(structure):
    relevant = obligations[bi] & ((1 << i) - 1)
    pending = hits[i] & relevant
    for c in witness_counts:
        c["fixed"] += relevant.bit_count() - pending.bit_count()
    while pending:
        j = pending.bit_length() - 1
        pending ^= 1 << j
        bj, rj, xj = structure[j]
        for lr in (0, 1):
            si, qi = xi[lr]
            sj, qj = xj[lr]
            opposite = [s for s, (h, a) in qi.items() if qj.get(s) == (h, 1 - a)]
            if opposite:
                slot = min(opposite)
                witness_counts[lr]["req", slot] += 1
                if si != sj:
                    details["request with different supplies"] += 1
                if list(qi).index(slot) != list(qj).index(slot):
                    details["request different ordinals"] += 1
                continue
            assert lr == 0
            for d, (a, b) in enumerate(zip(si, sj)):
                if a != b:
                    assert a[:2] == b[:2] and a[2] != b[2]
                    witness_counts[lr]["sup", d + 1] += 1
                    if qi != qj:
                        details["supply with different requests"] += 1
                    if d == 0 and si[1:] != sj[1:]:
                        details["first with different seconds"] += 1
                    break
            else:
                raise Exception(("failed pair", i, j, si, sj))
print(
    "Unions",
    unions,
    "row counts",
    row_counts,
    "witnesses",
    witness_counts,
    "special cases",
    details,
)
assert all(sum(c.values()) == 12875466 for c in witness_counts)
assert witness_counts[0] == {
    "fixed": 12863700,
    ("req", 1): 348,
    ("req", 2): 3426,
    ("sup", 1): 6084,
    ("sup", 2): 1908,
}
assert witness_counts[1] == {
    "fixed": 12863700,
    ("req", 0): 5490,
    ("req", 1): 919,
    ("req", 2): 5357,
}
print("Examples", structure[233], structure[234], action[31 if second_case else 33])

aux = doc["auxiliary"]
atoms = dict(B=[0], N=[1], A=[2], D=[3], H=[5], V=[6], Z=[7], W=[1], F=[7], X=[1, 3], Y=[7, 2])
flip = {i: i for i in atoms}
for i, j in ("AD", "HV", "ZW", "XY"):
    flip[i] = j
    flip[j] = i
assert flip == aux["flip"]
assert {k: sorted(v) for k, v in aux["atoms"].items()} == {k: sorted(v) for k, v in atoms.items()}
for s in atoms.values():
    for u, v in combinations(s, 2):
        assert not (C[u] & C[v])


def first(book):
    vals = {k: addall(FT[i] for i in s) for k, s in book.items()}
    conflicts = {
        (k, j)
        for k, s in book.items()
        for j, r in book.items()
        if any(C[x] & C[y] for x, y in product(s, r))
    }
    return 1, vals, conflicts


binary = aux["binary"]
assert set(binary) == set(atoms)


def combine(X, Y):
    k, v, c = X
    m, u, r = Y

    def conflict(a, b):
        return (a[1], b[1]) in r and ("*" in [a[0], b[0]] or (a[0], b[0]) in c)

    for seq in binary.values():
        assert all(len(x) == 2 and (x[0] in v or x[0] == "*") and x[1] in u for x in seq)
        assert all(not conflict(a, b) for a, b in combinations(seq, 2))
    joins = {
        (i, j)
        for i, A in binary.items()
        for j, B in binary.items()
        if any(conflict(a, b) for a, b in product(A, B))
    }
    value = {
        i: addall(mul(v[a] if a != "*" else FREE, u[b]) for a, b in A) for i, A in binary.items()
    }
    return k + m, value, joins


a, b = first(atoms), first({i: atoms[j] for i, j in flip.items()})
T = {1: a}
for k in range(2, 8):
    T[k] = combine(T[k - 1], b)
T[8] = combine(T[6], combine(b, a))
T[9] = combine(T[6], combine(combine(b, a), a))
for k in range(1, 10):
    assert T[k][0] == k


@cache
def tree(s):
    if s == "a":
        return a
    if s == "b":
        return b
    assert len(s) >= 4 and s[:1] == "(" and s[-1:] == ")"
    level = 0
    for j, c in enumerate(s[1:-1], 2):
        assert c in "()ab"
        level += (c == "(") - (c == ")")
        assert level >= 0
        if level == 0:
            r = combine(tree(s[1:j]), tree(s[j:-1]))
            assert r[0] == s.count("a") + s.count("b") <= 15
            return r
    raise Exception(s)


for k, s in enumerate(plan["private"], 19):
    T[k] = tree(s)


def tab(k):
    return T[k if k >= 19 else w(k)]


def joint(b):
    if len(b) == 1:
        (k,) = b
        if k < 0:
            return {(0,): {0: 1}}
        if k <= 9:
            return {(z,): c for z, c in side[k].items()}
        return {(z,): {k - 9: (367 ** (k - 9) + (-1) ** z * 277 ** (k - 9)) // 2} for z in (0, 1)}
    rows = aux["rowsets"][str(len(b))]
    rows = ["ZVAB" if row == "NVAB" else row for row in rows]
    total = sum(tab(k)[0] for k in b)
    assert total <= 60
    for x, y in combinations(rows, 2):
        assert any((u, v) not in tab(k)[2] for k, u, v in zip(b, x, y, strict=True))
    vals = defaultdict(Counter)
    for row in rows:
        per = [classify(tab(k)[1][u], k > 18) for k, u in zip(b, row, strict=True)]
        for roles in product(*per):
            q = prodpoly(m[z] for z, m in zip(roles, per))
            assert 0 <= min(q) <= max(q) <= total
            vals[roles].update(q)
    return vals


J = {b: joint(b) for b in lists}


def layout(h, s, j, B):
    private = []
    parents = []
    for z, k in enumerate(B):
        if z == j:
            continue
        if k >= 19:
            d = tab(k)[0] * 5
            begin = 300 + 75 * (3 * s + len(private))
            assert d <= 75 and begin + d <= 1650
            private.append((begin, begin + d))
        else:
            rank = 3 * (len(action) * s + h) + sum(q == k for q, z in parents)
            assert rank < 4096
            parents.append((k, rank))
    assert len(set(parents)) == len(parents)
    return private, parents


ranks = defaultdict(set)
for s in range(6):
    for h, params in enumerate(action):
        for n, j, *B in params:
            if j >= 0:
                priv, parlist = layout(h, s, j, B)
                for xy in parlist:
                    ranks[xy].add((s, h))
assert all(len(v) == 1 for v in ranks.values())
print(
    "Private lengths",
    Counter(tab(k)[0] for k in range(19, 19 + len(plan["private"]))),
    "nominal role classes",
    sum(map(len, J.values())),
    "distinct addressable ranks",
    len(ranks),
)
if not second_case:
    print("Private example", layout(33, 2, 3, [25, 34, 24, 9]), "roles", list(J[(25, 34, 24, 9)]))

assert (len(J), sum(map(len, J.values()))) == ((61, 259) if second_case else (55, 263))


def mass(p):
    return evalmass(tuple(sorted(p.items())))


A5 = t.numerator**5
B5 = t.denominator**5
hh = [10**350]
for _ in range(60):
    hh.append(hh[-1] * B5 // A5)


@cache
def evalmass(p):
    top = p[-1][0]
    assert 0 <= top <= 60 and p[0][0] >= 0 and all(n > 0 for j, n in p)
    m = G * sum(n * (B5**j) * (A5 ** (top - j)) for j, n in p) // (A5**top)
    assert m == sum(hh[j] * n for j, n in p) // 10**305 and m > 0
    return m


def calcC(sig):
    return (
        (basis[0] + sum(basis[k + 1] for k in sig))
        * math.prod(u[k] for k in sig)
        * D ** (2 - len(sig))
    )


basis = [int(v, 16) for v in claim["basis"]]
u = plan["u"]
price = plan["x"]
assert len(basis) == 37 and len(u) == len(price) == 36
assert min(u + price) > 0 and max(u + price) < 2 * D and math.gcd(*basis) == 1
supply = defaultdict(list)
ask = defaultdict(list)
for h, options in enumerate(action):
    for n, j, *Bset in options:
        if j == -1:
            for a in range(2):
                supply[h, a].append((typ(Bset[0], a), n * G // P))
        else:
            for roles, polynomial in J[tuple(Bset)].items():
                assert all((r is None) == (k > 18) for r, k in zip(roles, Bset))
                places = [typ(k, roles[i]) for i, k in enumerate(Bset) if i != j and k <= 18]
                cost = (
                    mass(polynomial)
                    * n
                    * math.prod(price[r] for r in places)
                    // (P * D ** len(places))
                )
                assert cost > 0
                ask[h, roles[j]].append((tuple(places), cost))


def expand(block):
    z = Counter()
    coarse = full = multi = 0
    for (ss, rr), p in block.items():
        value = mass(p) * G ** (2 - len(ss) - len(rr))
        if not all(ask[r] for r in rr):
            continue
        for pro in product(*(supply[s] for s in ss)):
            sig = tuple(k for k, m in pro)
            assert len(sig) <= 2
            num = math.prod(m for k, m in pro) * value
            coarse += 1
            for use in product(*(ask[r] for r in rr)):
                ent = tuple(k for a, m in use for k in a)
                key = sig, tuple(sorted(ent))
                v = num * math.prod(m for a, m in use)
                assert v > 0
                z[key] += v
                full += 1
                multi += len(ent) > len(set(ent))
    return z, coarse, full, multi


# Sum individual contributions in the two blocks. Multiply through the opposite block
# only after grouping parent multiplicities, including repeated types.
V = Counter()
Bneed = Counter()
coarse = full = multi = 0
for i, j in out:
    L, a1, b1, c1 = expand(groups[0][i])
    R, a2, b2, c2 = expand(groups[1][j])
    assert all(s == () for s, ent in R)
    coarse += a1 * a2
    full += b1 * b2
    multi += b1 * b2 - (b1 - c1) * (b2 - c2)
    rv = sum(R.values())
    ly = 0
    for (sig, ent), v in L.items():
        V[sig] += v * rv
        cur = calcC(sig) * v
        ly += cur
        for k in ent:
            Bneed[k] += cur * rv
    rterms = Counter()
    for (sig, ent), v in R.items():
        for k in ent:
            rterms[k] += v
    for k, m in rterms.items():
        Bneed[k] += m * ly
print("Terms", coarse, full, multi, "signatures", len(V), "mass checks", evalmass.cache_info())
assert (coarse, full, multi) == (
    (553156, 9923726, 1354688) if second_case else (574062, 9858440, 4189168)
)
assert len(V) == (299 if second_case else 333) and () in V and min(V.values()) > 0
Cmass = {s: calcC(s) * m for s, m in V.items()}
assert min(Cmass.values()) > 0
Z = sum(Cmass.values())
B = Counter()
for sig, m in Cmass.items():
    for k in sig:
        B[k] += m
assert B == Bneed and [B[k] for k in range(36)] == [int(q, 16) for q in claim["demand"]]
assert min(B.values()) > 0 and len(B) == 36 and 0 < sum(B.values()) < 2 * Z
assert hex(Z) == claim["total"] and Z.bit_length() == (27888 if second_case else 29210)
print("36 balance equations pass. Total hash", hashlib.sha256(hex(Z).encode()).hexdigest())


def margin(sig):
    x, y = Z, G**6 * calcC(sig)
    for k in sig:
        x *= B[k] * D
        y *= (B[k] + B[k ^ 1]) * price[k]
    assert x * 10**12 > (10**12 + 1) * y
    return ((x - y) * 10**35) // y


gains = {s: margin(s) for s in sorted(V)}
assert list(gains.values()) == claim["gains"]
assert min(gains.values()) == (
    34145986978478214110012666 if second_case else 33551350466739013097355521
)
assert [s for s, v in gains.items() if v == min(gains.values())] == (
    [()] if second_case else [(19, 18)]
)
print("Unique minimizing tuple, floor", min(gains, key=gains.get), min(gains.values()))
# Explicit counts, denominators and cost bounds
first = Counter()
second = Counter()
for s, c in Cmass.items():
    if s:
        first[s[0]] += c
    if len(s) == 2:
        second[s[1]] += c
assert first + second == B
assert sum(first.values()) + Cmass[()] == Z
assert sum(second.values()) == sum(m for s, m in Cmass.items() if len(s) == 2)
for k in range(36):
    assert (
        first[k] == Cmass[k,] + sum(Cmass.get((k, j), 0) for j in range(36))
        if (k,) in Cmass
        else first[k] == sum(Cmass.get((k, j), 0) for j in range(36))
    )


# Use only rational inequalities for logarithmic bounds. Exp(x)>=1+x+...+x^d/d!.
def exp_lower(x, d):
    return sum(F(x) ** u / math.factorial(u) for u in range(d + 1))


assert exp_lower(3, 7) > 19 and exp_lower(2, 5) > 4 and exp_lower(F(12, 5), 9) > 10
assert exp_lower(6, 10) > 333
L = R = 10**40
N = 10**500 * Z
h = 10**24
cost = F(3, L) + 2 * 1650 * (F(2, L) + F(147456, R)) + F(147456, R) * (1 + 41 * 3)
assert cost < F(1, 10**31)
Jmax = 5 * 6329**2 * (512 * 16) ** 4 + 333 + 1
assert Jmax < 10**30
assert F(2 * Jmax * L * (2 * N.bit_length() + 200 * h), N) < 1
lower = (h - 1) * (F(1, 10**13) - cost) - 6 - 4 * 1650 * 2 - 1
nlim = 1650 * (3 + 2 * h)
assert nlim < 10**28 and lower > 10**10 and lower * 10**40 > 2 * nlim
print("Rational bounds for end costs and conversion pass", float(cost), float(lower), nlim)
