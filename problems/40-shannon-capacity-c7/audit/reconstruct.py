"""Independent reconstruction of Theorem 8.1, with failure controls.

Adapted from the separate Codex review. Assumes separation of the original
side books. See the other checkers for their exhaustive geometric tests.
"""

from collections import defaultdict, Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product, chain
from hashlib import sha256
from math import prod
from pathlib import Path
import gzip, json

if not __debug__:
    raise RuntimeError("assertions required")
root = Path(__file__).resolve().parents[1]


def read(name):
    return json.loads((root / name).read_bytes())


where = root / "marks" / "ingredients.json"
I = (
    read("marks/ingredients.json")
    if where.exists()
    else json.loads(gzip.decompress(where.with_suffix(".json.gz").read_bytes()))
)
edits = read("matching/slots.json")
factors = I["factors"]
AUX = I["auxiliary"]
gram = I["grammar"]
blocks = I["blocks"]
outer = [tuple(x) for x in I["scheme"]["rows"]]
edge = {tuple(map(int, s)) for s in "01 03 14 23 24".split()}
assert outer == [(0, 0), (1, 2), (2, 3), (3, 4), (4, 1)]
for (i, j), (k, l) in combinations(outer, 2):
    assert (i, k) in edge or tuple(sorted((j, l))) in edge
labels = "ABDFHNVWXYZ"
mtab = "AD AF AH AN AW AX AZ BH BV DF DN DV DW DY DZ HN HY HZ NV VW VX".split()
state = {0: set(mtab), 1: set(mtab + ["FH", "HW"]), -1: set(mtab + ["FV", "VZ"])}


def pair(a, b):
    return a + b if a <= b else b + a


def digits(w):
    assert 0 <= w < 7**5
    return tuple(w // (7**i) % 7 for i in range(5))


def encode(ds):
    return sum(d % 7 * 7**i for i, d in enumerate(ds))


def perm5(w):
    a, b, c, d, e = digits(w)
    return encode((a, 2 - c, e, b, 2 - d))


def perm2(w):
    a, b, c, d, e = digits(w)
    return encode((2 - b, d, a, 2 - c, e))


# Each digit constraint corresponds to an independent big-int mask on all input points.
points = 7**5


def bitset(words):
    ans = 0
    for w in words:
        ans |= 1 << w
    return ans


cols = [[0] * 7 for _ in range(5)]
for w in range(points):
    for j, val in enumerate(digits(w)):
        cols[j][val] |= 1 << w
adj = [[col[v - 1] | col[v] | col[(v + 1) % 7] for v in range(7)] for col in cols]


@cache
def hood(w):
    a, b, c, d, e = digits(w)
    return adj[0][a] & adj[1][b] & adj[2][c] & adj[3][d] & adj[4][e]


even = bitset(factors[1])
odd = bitset(factors[2] + factors[3])


@cache
def contacts(w):
    n = hood(w)
    return int(bool(n & even)) + 2 * int(bool(n & odd))


def certify_sets(sets):
    # No self duplicates and only the trivial contact inside each factor.
    masks = {k: bitset(v) for k, v in sets.items()}
    for k, v in sets.items():
        assert masks[k].bit_count() == len(v)
        for w in v:
            assert hood(w) & masks[k] == 1 << w, (k, w)
    return {
        pair(a, b)
        for a, b in combinations(sets, 2)
        if all(not (hood(w) & masks[b]) for w in sets[a])
    }


# A contact-count object has indexed entries by contact mask and polynomial degree.
# Use all four contact masks, including zero (no contacts).
mask_add = {
    (a, b): sum(
        1 << p
        for p in {i ^ j for i in range(2) if a >> i & 1 for j in range(2) if b >> j & 1}
    )
    for a, b in product(range(4), repeat=2)
}


def cprod(p, q):
    out = Counter()
    for (x, i), v in p.items():
        for (y, j), w in q.items():
            out[mask_add[x, y], i + j] += v * w
    return out


def classify(m):
    out = {"P": Counter(), "Q": Counter()}
    for (x, i), v in m.items():
        out["P" if x & 1 else "Q"][i] += v
    return out


def aggregate(m):
    out = Counter()
    for (x, i), v in m.items():
        out[i] += v
    return out


def cmul(*args):
    c = Counter({(1, 0): 1})
    for v in args:
        c = cprod(c, v)
    return c


free = Counter({(3, 0): 1})


def pmul(*args):
    out = Counter({0: 1})
    for p in args:
        a = Counter()
        for k, t in out.items():
            for j, v in p.items():
                a[k + j] += v * t
        out = a
    return out


def side_polys():
    # Input seed and side code treated as in the brief, with counts rederived from words.
    side = {
        1: classify(Counter((contacts(w), 1) for k in [1, 2, 3] for w in factors[k]))
    }
    entries = {k: [perm2(w) for w in v] for k, v in zip("BNADOHV", factors)}
    pairset = set(
        chain.from_iterable(
            product(entries[x], entries[y])
            for x, y in ["BB", "HD", "VA", "DV", "AH", "ON", "NO"]
        )
    )
    changes = Counter()
    for line in (root / "data" / "exchanges.txt").read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        s, a, b = line.split()
        z = int(a), int(b)
        if s == "-":
            pairset.remove(z)
        else:
            assert s == "+" and z not in pairset
            pairset.add(z)
        changes[s] += 1
    assert changes == {"+": 272, "-": 272}
    assert len(pairset) == 134753
    side[2] = classify(
        Counter((mask_add[contacts(w), contacts(v)], 2) for w, v in pairset)
    )
    assert side[2]["Q"] == {2: 27512}
    factor_counts = [Counter((contacts(perm5(w)), 1) for w in v) for v in factors] + [
        free
    ]
    for k, rows in I["side"].items():
        cnt = Counter()
        for row in rows:
            assert len(row) == int(k)
            cnt.update(cmul(*(factor_counts[j] for j in row)))
        side[int(k)] = classify(cnt)
    print(
        "side counts reused geometry, recalculated weights",
        [(k, *[sum(c.values()) for c in side[k].values()]) for k in sorted(side)],
    )
    return side


def comparable_products(r, s, left, right):
    return pair(r[0], s[0]) in left or pair(r[1], s[1]) in right


def comparisons(left, right):
    rules = AUX["binary"]
    for terms in rules.values():
        for r, s in combinations(terms, 2):
            assert comparable_products(r, s, left, right)
    return {
        a + b
        for a, b in combinations(labels, 2)
        if all(
            comparable_products(r, s, left, right) for r in rules[a] for s in rules[b]
        )
    }


def verify_states():
    for l, r in product(state, repeat=2):
        assert comparisons(state[l], state[r]) == state[l if r == -l else 0]
    print("All nine binary separation transitions and internal products pass")


def patterns(n, changed, private):
    pat = list(AUX["rowsets"][str(n)])

    def replace(rem, add):
        for w in rem:
            pat.remove(w)
        for w in add:
            assert w not in pat
            pat.append(w)

    if n == 4:
        replace(["NVAB"], ["ZVAB"])
        if changed:
            replace(["VVNV"], ["HVFV"])
            if private:
                replace(["HADH", "VADB"], ["VAD*"])
            else:
                replace(["NVNA", "ZVVV"], ["NVFA", "NVHV"])
    return list(sorted(pat))


def failpairs(pat, sep):
    return {
        (r, s)
        for r, s in combinations(pat, 2)
        if all(pair(a, b) not in t for a, b, t in zip(r, s, sep, strict=True))
    }


def verify_patterns():
    for n in (2, 3, 4):
        assert not failpairs(patterns(n, False, False), [state[0]] * n)
    for private in [True, False]:
        pat = patterns(4, True, private)
        assert len(pat) == 28 + (not private)
        bad = failpairs(pat, [state[0]] * 4)
        assert bad == (
            {("DVHA", "HVFV")} if private else {("DVHA", "HVFV"), ("NVFA", "NVHV")}
        )
        assert not failpairs(pat, [state[0], state[0], state[1], state[0]])
        print(
            "fourth private?",
            private,
            "products",
            len(pat),
            "missed by base",
            sorted(bad),
            "missed by full 0,0,+1,0 none",
        )


old = {
    k: list(chain.from_iterable(factors[j] for j in js))
    for k, js in AUX["atoms"].items()
}


def make_tables(atoms, private):
    first = {k: [perm5(w) for w in atoms[k]] for k in labels}
    second = {k: first[j] for k, j in AUX["flip"].items()}
    assert "".join(AUX["flip"][k] for k in labels) == "DBAFVNHZYXW"
    assert certify_sets(first) == state[1] and certify_sets(second) == state[-1]

    def leaf(tab):
        return {k: Counter((contacts(w), 1) for w in v) for k, v in tab.items()}

    def merge(x, y):
        ans = {}
        for k, terms in AUX["binary"].items():
            z = Counter()
            for a, b in terms:
                z.update(cprod(free if a == "*" else x[a], y[b]))
            ans[k] = z
        return ans

    aa = leaf(first)
    bb = leaf(second)
    rows = [[aa[k][v, 1] for k in labels] for v in [1, 2, 3]]
    assert all(not aa[k][0, 1] for k in labels)
    assert [sum(aa[k].values()) for k in labels] == [
        19,
        359,
        26,
        322,
        8,
        322,
        8,
        322,
        348,
        341,
        322,
    ]
    print("leaf contacts", rows, "DH odd-only", cmul(aa["D"], aa["H"])[2, 2])

    @cache
    def tree(s):
        if s == "a":
            return aa, state[1], 1
        if s == "b":
            return bb, state[-1], 1
        assert s[0] == "(" and s[-1] == ")"
        depth = 0
        for cut in range(1, len(s) - 1):
            depth += (s[cut] == "(") - (s[cut] == ")")
            if depth == 0:
                break
        l, ls, nl = tree(s[1 : cut + 1])
        r, rs, nr = tree(s[cut + 1 : -1])
        assert nl + nr <= 15
        return merge(l, r), comparisons(ls, rs), nl + nr

    s = ["", "a"]
    for k in range(2, 8):
        s.append("(" + s[-1] + "b)")
    s.extend(["(" + s[6] + "(ba))", "(" + s[6] + "((ba)a))"])
    for k in range(1, 10):
        assert tree(s[k])[1:] == (state[1], k)
    entries = {k: s[(k - 1) % 9 + 1] for k in range(1, 19)}
    entries.update({k: t for k, t in enumerate(private, 19)})
    for k, t in entries.items():
        tree(t)
    return entries, tree, rows, first


# Geometry is computed solely from the grammar, slot edits, and assigned policies.
def geometry():
    seed_cert = certify_sets({str(k): factors[k] for k in range(7)})
    w = []
    marks = []
    parity = []
    loc = []
    nuse = []
    for state_no, (op, *args) in enumerate(gram):
        x = args[0]
        if op in ["x", "+"]:
            assert all(0 <= j < state_no for j in args)
        if op == "x":
            l, r = args
            w.append(w[l] + w[r])
            marks.append(marks[l] + [(z + w[l], k, v) for z, k, v in marks[r]])
            parity.append(
                None if None in (parity[l], parity[r]) else parity[l] ^ parity[r]
            )
            loc.append(loc[l] | {(z + w[l], k) for z, k in loc[r]})
            nuse.append(nuse[l] + nuse[r])
        elif op == "+":
            assert all(w[j] == w[x] and not marks[j] for j in args)
            w.append(w[x])
            marks.append([])
            parity.append(
                parity[x] if all(parity[j] == parity[x] for j in args) else None
            )
            loc.append(set.union(*(loc[j] for j in args)))
            nuse.append(max(nuse[j] for j in args))
        else:
            assert op in ["P", "Q", "seed", "*", "markQ", "markP"]
            w.append(1 if op == "seed" else x)
            marks.append([(0, x, op[-1])] if op.startswith("mark") else [])
            parity.append(({1: 0, 2: 1, 3: 1}.get(x)) if op == "seed" else None)
            closed = op in ["P", "Q"] and x in (2, 3)
            loc.append({(0, x)} if closed else set())
            nuse.append(int(closed))

    @cache
    def fixed(a, b):
        assert w[a] == w[b]
        x, *sa = gram[a]
        y, *sb = gram[b]
        if a == b:
            return False
        if x == y == "seed" and pair(str(sa[0]), str(sb[0])) in seed_cert:
            return True
        if {parity[a], parity[b]} == {0, 1}:
            return True
        if {x, y} == {"P", "Q"}:
            return True
        if (x in ["Q", "markQ"] and parity[b] == 0) or (
            y in ["Q", "markQ"] and parity[a] == 0
        ):
            return True
        if x == "+" and all(fixed(z, b) for z in sa):
            return True
        if y == "+" and all(fixed(a, z) for z in sb):
            return True
        if x == y == "x" and w[sa[0]] == w[sb[0]]:
            return any(fixed(a1, b1) for a1, b1 in zip(sa, sb))
        return False

    unions = 0
    for op, *args in gram:
        if op == "+":
            for a, b in combinations(args, 2):
                assert fixed(a, b), (a, b)
                unions += 1
    assert unions == 695
    repl = {(s, i): j for s, i, j in edits}
    assert len(repl) == len(edits) == 46
    rows = []
    changes = 0
    uses = Counter()
    for idx, block in enumerate(blocks):
        for _, slots, _ in block:
            row = tuple(repl.get((s, v), v) for s, v in enumerate(slots))
            changes += sum(a != b for a, b in zip(row, slots))
            assert [w[q] for q in row] == [7, 13, 10]
            assert (
                not loc[row[0]] and not loc[row[2]] and loc[row[1]] <= {(9, 2), (9, 3)}
            )
            assert sum(nuse[q] for q in row) <= 1
            uses[bool(loc[row[1]])] += 1
            tagged = {}
            for s, q in enumerate(row):
                if marks[q]:
                    ((z, k, v),) = marks[q]
                    assert z == 0 and k <= 9
                    tagged[s] = (k, v)
            assert len(tagged) <= 2
            rows.append((idx, row, tagged))
    assert len(rows) == 6329 and changes == 3498 and uses == {True: 6055, False: 274}
    # Check the required row pairs. Compute the set with no fixed witness by
    # intersecting complementary slot relations. Python integers encode row ID sets.
    buckets = [defaultdict(int) for s in range(3)]
    byblock = defaultdict(int)
    for i, (idx, row, _) in enumerate(rows):
        byblock[idx] |= 1 << i
        for s, q in enumerate(row):
            buckets[s][q] |= 1 << i
    rem = [
        {a: sum(bits for b, bits in groups.items() if not fixed(a, b)) for a in groups}
        for groups in buckets
    ]
    residual = []
    checked = 0
    for i, (idx, row, _) in enumerate(rows):
        candidates = byblock[idx] | sum(byblock[b] for a, b in edge if a == idx)
        candidates &= ~((1 << (i + 1)) - 1)
        checked += candidates.bit_count()
        for s, q in enumerate(row):
            candidates &= rem[s][q]
        while candidates:
            least = candidates & -candidates
            residual.append((i, least.bit_length() - 1))
            candidates -= least
    assert checked == 12875466 and checked - len(residual) == 12863700
    print(
        "row geometry",
        len(rows),
        "changed",
        changes,
        "unions",
        unions,
        "ordinary terminal location use",
        uses,
        "fixed",
        checked - len(residual),
        "remaining",
        len(residual),
    )
    return rows, residual


def policy_width(plan):
    assert len(plan["policies"]) <= 192
    info = {}
    lens = Counter()
    for i, policy in enumerate(plan["policies"]):
        assert len(policy) > 0 and sum(nn for nn, *_ in policy) == 10**42
        variants = set()
        for n, j, *ls in policy:
            assert n > 0 and 1 <= len(ls) <= 4 and (j, *ls) not in variants
            variants.add((j, *ls))
            if j == -1:
                (k,) = ls
                assert 1 <= k <= 18
                rec = ("supply", 1 + (k - 1) % 9)
                lens[0] += 1
            else:
                assert 0 <= j < len(ls)
                if len(ls) == 1:
                    (k,) = ls
                    assert -9 <= k <= -1 or 1 <= k <= 9 or 11 <= k <= 18
                    rec = ("request", abs(k) if k <= 9 else k - 9)
                else:
                    assert 1 <= ls[j] <= 9 and all(
                        1 <= k <= 18 + len(plan["private"]) for k in ls
                    )
                    rec = ("request", ls[j])
                lens[len(ls)] += 1
            assert info.setdefault(i, rec) == rec
    assert Counter(k for k, w in info.values()) == {"supply": 19, "request": 55}
    print("policy instruction counts incl supply=0", sorted(lens.items()))
    return info


def row_policies(plan, g, checkbad=False):
    rows, residual = g
    info = policy_width(plan)
    result = []
    for side, assignments in enumerate([plan["left"], plan["tags"]]):
        tags = []
        groups = []
        assert len(assignments) == len(plan["order"]) == len(rows)
        for i, ((idx, row, marked), assign) in enumerate(zip(rows, assignments)):
            order = [] if side else plan["order"][i]
            assert len(set(order)) == len(order) and set(order) <= set(marked)
            mapping = {}
            for slot, p in zip(sorted(marked), assign, strict=True):
                k, v = marked[slot]
                assert info[p] == ("supply" if slot in order else "request", k)
                mapping[slot] = (slot, p, v)
            supply = tuple(mapping[s] for s in order)
            req = tuple(mapping[s] for s in sorted(marked) if s not in order)
            tags.append((supply, req))
            groups.append((tuple(t[1:] for t in supply), tuple(t[1:] for t in req)))

        def witness(i, j, force_order):
            l, lr = tags[i]
            r, rr = tags[j]
            for x in lr:
                for y in rr:
                    if x[:2] == y[:2] and x[2] != y[2]:
                        return x[0]
            if force_order:
                l, r = sorted(l), sorted(r)
            for pos, (x, y) in enumerate(zip(l, r)):
                if x == y:
                    continue
                return 3 + pos if x[:2] == y[:2] else None
            return None

        found = Counter(witness(i, j, False) for i, j in residual)
        assert (
            found
            == ([{1: 352, 2: 3304, 3: 6210, 4: 1900}, {0: 5490, 1: 919, 2: 5357}][side])
        ), found
        print("witnesses", "right" if side else "left", [found[k] for k in range(5)])
        if checkbad and not side:
            failures = [(i, j) for i, j in residual if witness(i, j, True) is None]
            assert (365, 366) in failures and len(failures) == 63
            print(
                "negative control sorting",
                len(failures),
                "lost, incl",
                tags[365],
                tags[366],
            )
        result.append(groups)
    return result


D = 10**30
G = 10**45
P = 10**42


def kind(k, v):
    assert 1 <= k <= 18 and v in ("P", "Q")
    return 2 * (k - 1) + (v == "Q")


def symbol(s):
    return (1 + s // 2, "PQ"[s % 2])


def rounding(a):
    h = [10**350]
    for _ in range(70):
        h.append(h[-1] * D**5 // a**5)

    def scale(poly):
        assert max(poly, default=0) <= 70 and all(
            0 <= c < 2**1024 for c in poly.values()
        )
        return sum(h[k] * c for k, c in poly.items()) // 10**305

    return scale


def joint(plan, side, tables):
    entries, tree, rows, first = tables
    checked = set()
    updated = plan.get("quartets") == 2

    @cache
    def parts(ls):
        if len(ls) == 1:
            (k,) = ls
            if k < 0:
                return {("P",): Counter({0: 1})}
            if k <= 9:
                return {(a,): poly for a, poly in side[k].items()}
            v = k - 9
            return {
                (a,): Counter({v: (367**v + (-1) ** s * 277**v) // 2})
                for s, a in enumerate("PQ")
            }
        tabs = [tree(entries[k]) for k in ls]
        pats = patterns(len(ls), updated, ls[-1] >= 19)
        if len(ls) == 4:
            assert tabs[2][1] == state[1]
            checked.add(tuple(k if k >= 19 else (k - 1) % 9 + 1 for k in ls))
        assert not failpairs(pats, [t[1] for t in tabs]), ls
        out = defaultdict(Counter)
        for pat in pats:
            entries_here = []
            for letter, k, (tab, relation, width) in zip(pat, ls, tabs, strict=True):
                if letter == "*":
                    assert k >= 19
                    entries_here.append({"*": Counter({0: 1})})
                elif k >= 19:
                    entries_here.append({"*": aggregate(tab[letter])})
                else:
                    entries_here.append(classify(tab[letter]))
            for gamma in product(*(x.items() for x in entries_here)):
                roles, polys = zip(*gamma)
                weight = pmul(*polys)
                if weight:
                    out[roles].update(weight)
        return out

    terminals = {}
    assert plan["closed"] == [[2, 26, 38, 2, 39], [2, 37, 34, 3, 40]]
    for j, *ls in plan["closed"]:
        assert (
            j == 2
            and [tree(entries[k])[2] for k in (ls[0], ls[1], ls[3])]
            == {2: [8, 10, 13], 3: [8, 9, 12]}[ls[j]]
        )
        assert all(k >= 19 or v == j for v, k in enumerate(ls))
        d = parts(tuple(ls))
        assert len(d) == 2
        for vec, poly in d.items():
            assert poly
            terminals[vec[j], ls[j]] = poly
    # Resolve every instruction including unused policies and repeats.
    for policy in plan["policies"]:
        for n, j, *ls in policy:
            if j >= 0:
                val = parts(tuple(ls))
                assert val
    print(
        "four-slot calls reduced",
        len(checked),
        "fourth-private",
        sum(t[-1] > 18 for t in checked),
        "third private",
        sorted(t for t in checked if t[2] > 18),
        "all third states +1, all pair tests pass",
    )
    return parts, terminals


def grouped(plan, g, info, side, terminals, scale):
    polys = []
    for op, *args in gram:
        k = args[0]
        if op == "x":
            t = pmul(*(polys[z] for z in args))
        elif op == "+":
            t = Counter()
            for z in args:
                t.update(polys[z])
        elif op == "seed":
            t = Counter({1: len(factors[k])})
        elif op in ["P", "Q"]:
            t = terminals[op, k] if k in (2, 3) else side[k][op]
        else:
            assert op in ("*", "markP", "markQ")
            t = Counter({0: 1})
        polys.append(t)
    prepared = [(b, pmul(*[polys[z] for z in row])) for b, row, _ in g[0]]
    print("actual residual row max degree", max(max(poly) for b, poly in prepared))
    weights = []
    for tags in info:
        out = [defaultdict(Counter) for _ in range(5)]
        for i, (b, p) in enumerate(prepared):
            out[b][tags[i]].update(p)
        print("table lengths", [len(d) for d in out])
        weights.append([{tag: scale(poly) for tag, poly in d.items()} for d in out])
    return weights


def policy_factors(plan, parts, scale):
    # Keep every positive option, including equal type vectors arising in distinct instructions.
    supply = defaultdict(list)
    req = defaultdict(list)
    for g, policy in enumerate(plan["policies"]):
        for n, j, *ls in policy:
            if j == -1:
                (k,) = ls
                for a in "PQ":
                    supply[g, a].append((kind(k, a), G * n // P))
            else:
                for vec, poly in parts(tuple(ls)).items():
                    mult = tuple(
                        kind(k, a)
                        for t, (k, a) in enumerate(zip(ls, vec))
                        if t != j and k <= 18
                    )
                    d = (
                        n
                        * scale(poly)
                        * prod(plan["x"][s] for s in mult)
                        // (P * D ** len(mult))
                    )
                    if d > 0:
                        req[g, vec[j]].append((mult, d))
    return supply, req


def sums(tables, pol):
    # Expand each block independently, retaining type multiplicities in ordered tuples.
    # Pad to degree two in G for each block. This handles zero marks and repeated factors.
    supply, request = pol
    pre = post = 0
    V = Counter()
    R = defaultdict(Counter)
    for a, b in outer:
        nr = sum(
            1
            for (s, t), ll in tables[1][b].items()
            if ll > 0 and all(request[k] for k in t)
        )
        sides = []
        for d in [tables[0][a], tables[1][b]]:
            weights = defaultdict(Counter)
            for (S, T), L in d.items():
                assert len(S) + len(T) <= 2
                if L == 0:
                    continue
                for chosen_supply in product(*(supply[k] for k in S)):
                    sig = tuple(x for x, y in chosen_supply)
                    common = (
                        L
                        * G ** (2 - len(S) - len(T))
                        * prod(y for x, y in chosen_supply)
                    )
                    if not all(request[k] for k in T):
                        continue
                    if d is tables[0][a]:
                        pre += nr
                    for chosen_request in product(*(request[k] for k in T)):
                        use = tuple(chain.from_iterable(x for x, y in chosen_request))
                        weights[sig][use] += common * prod(y for x, y in chosen_request)
            sides.append(weights)
        left, right = sides
        assert set(right) == {()}
        r = right[()]
        total_r = sum(r.values())
        demand_r = Counter()
        for use, w in r.items():
            for t in use:
                demand_r[t] += w
        for sig, l in left.items():
            total_l = sum(l.values())
            V[sig] += total_l * total_r
            for use, w in l.items():
                for t in use:
                    R[sig][t] += w * total_r
            for t, w in demand_r.items():
                R[sig][t] += w * total_l
        counts = []
        for d in [tables[0][a], tables[1][b]]:
            counts.append(
                sum(
                    prod(len(supply[k]) for k in S) * prod(len(request[k]) for k in T)
                    for (S, T), L in d.items()
                    if L > 0
                )
            )
        post += prod(counts)
    print("positive alternatives", pre, post)
    return V, R


def result(plan, claim, V, R, mode="normal"):
    u = plan["u"]
    x = plan["x"]
    assert len(x) == len(u) == 36 and all(k > 0 for k in u + x)
    f0, *f = (int(z, 16) for z in claim["basis"])
    assert len(f) == 36
    C = {
        sig: (f0 + sum(f[s] for s in sig))
        * D ** (2 - len(sig))
        * prod(u[s] for s in sig)
        for sig in V
    }
    assert all(V[z] > 0 and C[z] > 0 for z in V)
    Z = sum(C[z] * V[z] for z in V)
    B = Counter()
    E = Counter()
    for z in V:
        for s in z:
            B[s] += C[z] * V[z]
        for s, val in R[z].items():
            E[s] += C[z] * val
    assert all(B[s] > 0 for s in range(36))
    bad = sum(B[s] != E[s] for s in range(36))
    gains = {}
    for z in V:
        numer = Z * prod(B[s] * D for s in z)
        denom = (G**6) * C[z] * prod((B[s] + B[s ^ 1]) * x[s] for s in z)
        gains[z] = (10**35 * (numer - denom)) // denom
    low = min(gains.values())
    ties = [tuple(map(symbol, z)) for z in V if gains[z] == low]
    digest = sha256(hex(Z).encode()).hexdigest()
    print(
        mode,
        "signatures",
        len(V),
        "bits",
        Z.bit_length(),
        "Z sha256",
        digest,
        "failed balances",
        bad,
        "minimum",
        low,
        "at",
        ties,
    )
    if mode == "normal":
        assert len(V) == 297 and low > 10**23 and bad == 0
        assert Z == int(claim["total"], 16)
        assert [B[s] for s in range(36)] == [int(z, 16) for z in claim["demand"]]
        assert sorted(gains.values()) == sorted(claim["gains"])
        assert [gains[z] for z in sorted(gains)] == claim["gains"]
        assert plan["numerator"] == claim["threshold"]
    else:
        assert bad == 36 and low < 0
    return Z, B, low


def check(name, plan, claim, g, side, mode="normal"):
    print("==", name, mode)
    info = row_policies(plan, g, name == "quartets")
    tables = make_tables(plan.get("atoms", old), plan["private"])
    parts, terminals = joint(plan, side, tables)
    scale = rounding(plan["numerator"])
    G1 = grouped(plan, g, info, side, terminals, scale)
    pol = policy_factors(plan, parts, scale)
    V, R = sums(G1, pol)
    return result(plan, claim, V, R, mode)


def finite():
    L = R = 10**40
    h = 10**24
    E = 2100
    T = Fraction
    # e^3 > 19 and e^(7/5) > 4 by Taylor lower bounds.
    from math import factorial

    def exlb(y):
        return sum(T(y) ** k / factorial(k) for k in range(12))

    assert exlb(3) > 19 and exlb(T(7, 5)) > 4 and exlb(3) > 10
    assert 1 + 2 * R < 10**41
    cost = (
        T(3, L) + E * (T(2, L) + T(147456, R)) * T(7, 5) + T(147456, R) * (1 + 41 * 3)
    )
    assert cost < T(1, 10**31)
    assert T(1, 10**12 + 1) > T(1, 10**13)
    assert 5 * 6329**2 * (512 * 16) ** 4 + 334 < 10**30
    assert 2100 * (3 + 2 * h) < 10**28
    assert 10**40 * 10**10 > 10**28 * T(7, 5)
    gap = (h - 1) * (T(1, 10**13) - cost) - (333 + 4 * 2100 * T(7, 5)) - 1
    assert gap > 10**10
    assert 6 * 192 * 3 < 4096
    assert 6329 * 7**350 < 2**1024
    print("D upper bound", float(cost), "log W / S strict lower exceeds", int(gap))
    prev = None
    base = None
    oldatoms = None
    for name, v in zip(
        ["inner", "quartets", "ports", "prices"],
        ["3.258851873685", "3.258851888019", "3.258851982145", "3.258852000221"],
    ):
        p = read(f"matching/{name}-plan.json")
        c = read(f"matching/{name}-totals.json")
        if name == "inner":
            base = p
        for k in ("order", "closed", "private"):
            assert p[k] == base[k]
        if name in ["quartets", "ports"]:
            for k in ["left", "tags", "policies"]:
                assert p[k] == base[k]
        if name != "inner":
            assert p["quartets"] == 2
        if name == "ports":
            oldatoms = p["atoms"]
        if name == "prices":
            assert p["atoms"] == oldatoms
        t = T(p["numerator"], D)
        assert t == T(v) and 3 < t < 4
        if prev is not None:
            assert 100 * 3**99 * (t - prev) > 1
            print(
                name,
                "delta",
                t - prev,
                "finite difference bound exceeds",
                int(100 * 3**99 * (t - prev)),
            )
        prev = t
        N = 10**500 * int(c["total"], 16)
        # ln(S+1) <= 2 ln N + h ln(10^80) <= 2*bits(N)+200h
        assert exlb(T(5, 2)) > 10
        assert 2 * 10**30 * L * (2 * N.bit_length() + 200 * h) < N


def controls(g, side):
    p = read("matching/ports-plan.json")
    c = read("matching/ports-totals.json")
    check(
        "ports", {k: v for k, v in p.items() if k != "atoms"}, c, g, side, "old-table"
    )
    p = read("matching/prices-plan.json")
    c = read("matching/prices-totals.json")
    check(
        "prices",
        dict(p, numerator=p["numerator"] + 10**19),
        c,
        g,
        side,
        "threshold+1e-11",
    )


def contact_control():
    p = read("matching/prices-plan.json")
    entries, tree, rows, first = make_tables(p["atoms"], p["private"])
    second = {k: first[j] for k, j in AUX["flip"].items()}

    @cache
    def witness(expr, x, y):
        # If two table entries are not separated, produce an actual confusable pair.
        if "*" not in (x, y) and pair(x, y) in tree(expr)[1]:
            return None
        if expr in ("a", "b"):
            leaf = first if expr == "a" else second
            for p in leaf.get(x, [None]):
                for q in leaf.get(y, [None]):
                    if p is None or q is None or (hood(p) >> q) & 1:
                        return (p,), (q,)
            return None
        stack = 0
        for j, c in enumerate(expr[1:-1], 1):
            stack += int(c == "(") - int(c == ")")
            if not stack:
                break
        left = expr[1 : j + 1]
        right = expr[j + 1 : -1]
        for a, b in AUX["binary"].get(x, ["**"]):
            for c, d in AUX["binary"].get(y, ["**"]):
                l = witness(left, a, c)
                if not l:
                    continue
                r = witness(right, b, d)
                if r:
                    return l[0] + r[0], l[1] + r[1]
        return None

    ls = (25, 34, 41, 8)
    assert any((j, tuple(k)) == (3, ls) for _, j, *k in p["policies"][50])
    es = [entries[k] for k in ls]
    assert tree(es[2])[1] == state[1]
    t = es[2]
    es[2] = t.replace("a", "b", 1)
    assert tree(es[2])[1] == state[0] and tree(es[2])[2] == tree(t)[2]
    bad = failpairs(patterns(4, True, False), [tree(s)[1] for s in es])
    assert set(bad) == {("DVHA", "HVFV"), ("NVFA", "NVHV")}
    print("negative control policy 50, 41 changed", t, "->", es[2], "failed pairs", bad)
    for r, s in sorted(bad):
        left = []
        right = []
        for expr, x, y in zip(es, r, s):
            l, b = witness(expr, x, y)
            left.extend(l)
            right.extend(b)
        assert left != right
        for x, y in zip(left, right, strict=True):
            if x is not None and y is not None:
                assert all(
                    (a - b) % 7 in (0, 1, 6) for a, b in zip(digits(x), digits(y))
                )
        print(r, left)
        print(s, right)
        print("confusable in all", 5 * len(left), "coordinates")


def small_models():
    # Scaled examples of the combinatorics, independent of the full-size estimates.
    from itertools import permutations
    from math import comb, factorial

    # W=4, signatures ((P,Q),(P,),(Q,P),()), one nonzero pool.
    # Groups 0, P, Q have 3,1,1 active places. First group requires 2P,1Q.
    # Last 2 places are spares. Each of all possible rank patterns with the same
    # role counts should admit the same number of place permutations.
    ideal = Fraction(1, comb(7, 2)) * comb(3, 1) / comb(5, 2)
    accepted = Counter()
    for pi in permutations(range(7)):
        # Rank order records physical place labels, represented by their IDs.
        unspent = tuple(i for i, v in enumerate(pi) if v >= 5)
        for q in [0, 1, 2]:
            qranks = tuple(i for i, v in enumerate(pi) if v in (q, 3))
            accepted[unspent, qranks] += 1
    assert len(accepted) == comb(7, 2) * comb(5, 2)
    assert all(Fraction(n, factorial(7)) == ideal for n in accepted.values())
    assert comb(4, 1) * comb(2, 1) * comb(3, 1) == factorial(4)
    print(
        "matching model",
        len(accepted),
        "distinct rank patterns, each",
        set(accepted.values()),
        "of",
        factorial(7),
        "probability",
        ideal,
        "multinomial collapse",
        factorial(4),
    )
    # Recursive continuation for an illustrative partial C7 code, t=2, n=2.
    words = [(0, None), (2, None), (4, 0), (4, 2)]
    completed = [[()], [(0,)]]
    H = [1, 1]
    for j in range(2, 8):
        result = []
        for p in words:
            a = sum(x is not None for x in p)
            for w in completed[j - a]:
                itr = iter(w)
                result.append(
                    tuple(next(itr) if x is None else x for x in p) + tuple(itr)
                )
        H.append(2 * H[j - 1] + 2 * H[j - 2])
        assert H[-1] == len(result) == len(set(result))
        assert H[-1] >= 2 ** (j - 2) * Fraction(3, 2) ** (j // 2)
        for a, b in combinations(result, 2):
            assert any((x - y) % 7 in (2, 3, 4, 5) for x, y in zip(a, b, strict=True))
        completed.append(result)
    print("continuation model all pairs passed through length 7", H)


def main():
    # Only the supplied integer basis is used to form the candidate multipliers.
    # Comparisons to the supplied total, gains and demand run after reconstruction.
    specs = [
        (
            "inner",
            27779,
            54276837551772101881519050,
            "8444534bc7c3a2b9824fce28109179fb591463c7b39b211786b77b07e9af09cc",
        ),
        (
            "quartets",
            27725,
            33341934148319063238898863,
            "2d4f8aee3425f023df4a2f6884f905b89f001c441fe80469af6e2f37c0e61f3e",
        ),
        (
            "ports",
            27763,
            32180764763535798625686004,
            "d34a3eac691fe37e34a9916622001021750f20078744d8e77099c09c84dc7790",
        ),
        (
            "prices",
            27724,
            32725231245803546795916874,
            "0edd2092676c4eb8dde5338042963991a6f14be35fe9a26ea42a6afc0969123c",
        ),
    ]
    verify_states()
    verify_patterns()
    finite()
    small_models()
    contact_control()
    g = geometry()
    side = side_polys()
    for name, bits, expected, hexhash in specs:
        p = read(f"matching/{name}-plan.json")
        c = read(f"matching/{name}-totals.json")
        z, B, low = check(name, p, c, g, side)
        assert (
            z.bit_length() == bits
            and low == expected
            and sha256(hex(z).encode()).hexdigest() == hexhash
        )
    controls(g, side)
    print("PASS all required certificate checks and negative controls")


if __name__ == "__main__":
    main()
