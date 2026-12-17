"""Check the alignment examples and the invariant for all private table shapes.

The adverse row comparisons and the confusable projections were supplied by
an independent Codex review. This checks the underlying data directly.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from pathlib import Path
import gzip
import json

if not __debug__:
    raise RuntimeError("enable assertions")

root = Path(__file__).resolve().parents[1]


def read(path):
    return json.loads((root / "matching" / path).read_bytes())


f = root / "marks" / "ingredients.json"
doc = json.loads(f.read_bytes() if f.exists() else gzip.decompress(f.with_suffix(".json.gz").read_bytes()))
aux = doc["auxiliary"]
factors = doc["factors"]
grammar = doc["grammar"]
inner, select = read("inner-plan.json"), read("select-plan.json")
edits = {(s, x): y for s, x, y in read("slots.json")}
rows = [(b, [edits.get((s, x), x) for s, x in enumerate(raw)])
        for b, cells in enumerate(doc["blocks"]) for _, raw, _ in cells]
assert len(rows) == 6329


def digits(i):
    return tuple(i // 7**j % 7 for j in range(5))


def image(i):
    a, b, c, d, e = digits(i)
    return sum((x % 7) * 7**j for j, x in enumerate((a, 2-c, e, b, 2-d)))


def near(a, b):
    return all((x-y) % 7 in (0, 1, 6) for x, y in zip(digits(a), digits(b)))


def ball(code):
    return {sum((a % 7) * 7**j for j, a in enumerate(t))
            for w in code for t in product(*(range(x-1, x+2) for x in digits(w)))}


around = [ball(s) for s in factors[:8]]
apart = [[around[i].isdisjoint(q) for q in factors[:8]] for i in range(8)]


def relation():
    pairs = "AD AF AH AN AW AX AZ BH BV DF DN DV DW DY DZ HN HY HZ NV VW VX".split()
    allowed = {a+b for t in pairs for a, b in (t, t[::-1])}
    flip = aux["flip"]
    atoms = aux["atoms"]
    rule = aux["binary"]

    def gap(x, y):
        return any(i+j in allowed for i, j in zip(x, y, strict=True))

    for x, y in allowed:
        assert flip[x]+flip[y] in allowed
        assert all(apart[a][b] for a, b in product(atoms[x], atoms[y]))
    for code in atoms.values():
        assert all(apart[a][b] for a, b in combinations(code, 2))
    for code in rule.values():
        assert all(gap(x, y) for x, y in combinations(code, 2))
    assert allowed == {x+y for x in rule for y in rule
                       if all(gap(p, q) for p, q in product(rule[x], rule[y]))}
    count = 0
    for collection in aux["rowsets"].values():
        corrected = [p.replace("NVAB", "ZVAB") for p in collection]
        for x, y in combinations(corrected, 2):
            assert gap(x, y)
            count += 1
    print(len(pairs), "invariant pairs,", count, "joint comparisons")


width = []
pure = []
tag = []
uses = []
for index, (op, *q) in enumerate(grammar):
    special = parity = None
    located = set()
    if op == "+":
        w, = {width[i] for i in q}
        located = set.union(*(uses[i] for i in q))
        if len({pure[i] for i in q}) == 1:
            parity = pure[q[0]]
    elif op == "x":
        a, b = q
        w = width[a] + width[b]
        if None not in (pure[a], pure[b]):
            parity = pure[a] ^ pure[b]
        special = tag[a]
        located = uses[a] | {(p + width[a], k) for p, k in uses[b]}
    else:
        w, = q
        if op == "seed":
            parity = {1: 0, 2: 1, 3: 1}.get(w)
            w = 1
        if op in ("P", "Q"):
            located.add((0, w))
        if op in ("markP", "markQ"):
            special = int(op == "markQ")
    width.append(w)
    tag.append(special)
    pure.append(parity)
    uses.append(located)


@cache
def gap(a, b):
    if a == b or width[a] != width[b]:
        return False
    x, *p = grammar[a]
    y, *q = grammar[b]
    if {pure[a], pure[b]} == {0, 1}:
        return True
    if (x in ("Q", "markQ") and pure[b] == 0) or (y in ("Q", "markQ") and pure[a] == 0):
        return True
    if x == "+":
        return all(gap(z, b) for z in p)
    if y == "+":
        return all(gap(a, z) for z in q)
    if x == y == "seed":
        return apart[p[0]][q[0]]
    if x == y == "x" and width[p[0]] == width[q[0]]:
        return any(gap(i, j) for i, j in zip(p, q))
    return {x, y} == {"P", "Q"}


def order_check():
    group = [0] * 5
    columns = [defaultdict(int) for _ in range(3)]
    for i, (b, row) in enumerate(rows):
        group[b] |= 1 << i
        for s, x in enumerate(row):
            columns[s][x] |= 1 << i
    required = [group[b] | group[l] | group[r] for b, (l, r) in
                enumerate([(1, 3), (0, 4), (3, 4), (0, 2), (1, 2)])]
    covers = [{x: sum(m for y, m in col.items() if gap(x, y)) for x in col} for col in columns]

    def label(i, plan, sort):
        offer = plan["order"][i]
        row = rows[i][1]
        marks = [s for s, x in enumerate(row) if tag[x] is not None]
        chosen = dict(zip(marks, plan["left"][i], strict=True))
        supply = [(s, chosen[s], tag[row[s]]) for s in (sorted(offer) if sort else offer)]
        request = {s: (chosen[s], tag[row[s]]) for s in marks if s not in offer}
        return supply, request

    def witness(a, b):
        left, d = a
        right, e = b
        if any(e.get(s) == (k, 1-r) for s, (k, r) in d.items()):
            return True
        for x, y in zip(left, right):
            if x != y:
                return x[:2] == y[:2]
        return False

    pairs = []
    for i, (b, row) in enumerate(rows):
        pending = ((1 << i)-1) & required[b]
        for s, x in enumerate(row):
            pending &= ~covers[s][x]
        while pending:
            bit = pending & -pending
            pairs.append((i, bit.bit_length()-1))
            pending ^= bit
    assert len(pairs) == 11766
    for plan, lost in ((select, 69), (inner, 63)):
        original = [label(i, plan, False) for i in range(len(rows))]
        altered = [label(i, plan, True) for i in range(len(rows))]
        assert all(witness(original[i], original[j]) for i, j in pairs)
        failures = {(i, j) for i, j in pairs if not witness(altered[i], altered[j])}
        assert len(failures) == lost
        if plan is inner:
            assert (366, 365) in failures
            assert original[365][0] == [(2, 15, 0)]
            assert original[366][0] == [(2, 15, 1), (1, 15, 0)]
        print("Lost after sorting", lost)


def projection():
    hist = Counter(tuple(sorted((s, p, k) for s, x in enumerate(row) for p, k in uses[x]))
                   for _, row in rows)
    assert hist == {(): 274, ((1, 9, 3),): 345, ((1, 9, 2), (1, 9, 3)): 5710}
    assert rows[0] == (0, [927, 445, 1103]) and rows[678] == (0, [238, 442, 691])
    for path in ((445, 443, 413, 412, 409, 176, 174), (442, 438, 415, 414, 410, 181, 178)):
        pos = 7
        for i, j in zip(path, path[1:]):
            op, *args = grammar[i]
            assert j in args
            if op == "x" and j == args[1]:
                pos += width[args[0]]
        assert pos == 16
    assert grammar[174] == ["Q", 2] and grammar[178] == ["P", 2]
    assert inner["closed"][0] == [2, 26, 38, 2, 39]
    for a in ("AHBB", "HAAV"):
        assert a in aux["rowsets"]["4"]
    assert "BB" in aux["binary"]["B"] and "AF" in aux["binary"]["A"]
    assert [aux["flip"][k] for k in "BF"] == ["B", "F"]
    assert [aux["atoms"][k] for k in "BAF"] == [[0], [2], [7]]
    x, y = (8556, 11632), (6450, 9525)
    for a, b, c, d in zip(x, y, (0, 0), (2, 7)):
        assert a in map(image, factors[c]) and b in map(image, factors[d]) and near(a, b)

    def contacts(pair):
        def masks(a):
            return {u for u, j in [(0, 1), (1, 2), (1, 3)] if a in around[j]}
        return {a ^ b for a in masks(pair[0]) for b in masks(pair[1])}

    assert contacts(x) == {1} and contacts(y) == {0, 1}
    print("Opposite roles with confusable projections", x, y)


if __name__ == "__main__":
    relation()
    order_check()
    projection()
