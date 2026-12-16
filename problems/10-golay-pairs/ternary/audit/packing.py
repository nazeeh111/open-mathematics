#!/usr/bin/env python3
"""Independent check of the weight-17 packing certificates and sharpness.

The map varies between trials. Each test packing uses a *single* fixed
shape and additive map as specified by the packing theorem.
"""
from collections import Counter
import csv
import ast
import io
import itertools
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
ROOT = Path(__file__).resolve().parents[1]


def material():
    raw = (ROOT / "pairs.tsv").read_text()
    src = (ROOT / "ternary.tex").read_text()
    src = src.split("Entry&Test sites for $F$&Test sites for $R$")[1].split("\\end{tabular}")[0]
    words = {i: (record["row1"], record["row2"])
             for i, record in enumerate(csv.DictReader(io.StringIO(raw), delimiter="\t"), 1)
             if int(record["weight"]) == 17}
    table = {}
    for line in src.splitlines():
        if not re.match(r"^\d+&", line):
            continue
        number, forward, reverse = line.removesuffix(r"\\").split("&")
        for mode, data in (("F", forward), ("R", reverse)):
            hs = [tuple(map(int, pair)) for pair in re.findall(r"\((\d+),([01])\)", data)]
            assert data == "$" + ",".join(f"({a},{b})" for a, b in hs) + "$"
            assert (int(number), mode) not in table
            table[int(number), mode] = hs
    assert set(words) == set(range(33,45))
    assert set(table) == set(itertools.product(words, ("F", "R")))
    return words, table


def grid(f, g):
    return {(i, j) for j, word in enumerate((f, g)) for i, c in enumerate(word) if c != "0"}


def plus(a, b, sign=1):
    return (a[0]+sign*b[0], a[1]+sign*b[1])


def check(S, H):
    assert len(S) == 17 and len(H) in (1, 2)
    certs = []
    for u, v, sign in itertools.product(H, H, (1, -1)):
        target = plus(u, v, sign)
        pair = next((p, q) for p, q in itertools.product(sorted(S), repeat=2)
                    if plus(p, q, sign) == target)
        certs.append((u, sign, v, pair))
    D = S.copy()
    forced = []
    for j, h in enumerate(H):
        assert h not in D
        ends = [i for i, row in S if row == h[1]]
        assert min(ends) < h[0] < max(ends)
        passes = []
        for a, sign in itertools.product(sorted(S), (1, -1)):
            shift = plus(h, a, -sign)
            tile = {plus(shift, p, sign) for p in S}
            assert h in tile and len(tile) == 17
            if D.isdisjoint(tile):
                passes.append((a, sign, shift, tile))
        assert len(passes) == len(H)-1-j, (h, passes)
        if passes:
            a, sign, shift, tile = passes[0]
            D.update(tile)
            forced.append((a, sign, shift))
    return certs, forced


def grid_checks():
    words, table = material()
    out, shapes = [], []
    code = (ROOT / "WeightSeventeen.lean").read_text()
    assert code.count("def row") == 24
    for i, (a, b) in words.items():
        L = len(a)-1
        assert len(b) == L+1 and "0" not in (a[0], a[-1], b[0], b[-1])
        for mode in ("F", "R"):
            S = grid(a, b if mode == "F" else b[::-1])
            H = table[i, mode]
            fragment = code.split(f"def row{i}{mode} : List P × List P :=")[1].split("lemma")[0]
            template, holes = ast.literal_eval(fragment.strip())
            assert len(template) == 17 and set(template) == S and holes == H
            assert f"row{i}{mode}" in code.split("def templates")[1].split("lemma tested")[0]
            certs, forced = check(S, H)
            shapes.append((i, mode, S, H))
            out.append(dict(entry=i, mode=mode, tests=H, witnesses=certs, forced=forced))
        # All swaps and independent reversals of the two input rows.
        for sw, r1, r2 in itertools.product((0, 1), repeat=3):
            first, second = (b, a) if sw else (a, b)
            target = grid(first[::-1] if r1 else first, second[::-1] if r2 else second)
            mode = "R" if r1 != r2 else "F"
            S = grid(a, b[::-1] if mode == "R" else b)
            def transform(p):
                x, y = p
                return (L-x if (r2 if sw else r1) else x, 1-y if sw else y)
            assert target == {transform(p) for p in S}
            check(target, [transform(p) for p in table[i, mode]])
    print("Printed shapes", len(out), "with forced second copy", sum(bool(x["forced"]) for x in out),
          "ordered signed identities", sum(len(x["witnesses"]) for x in out), flush=True)
    print("All 96 formal orientations verified.")
    for row in out:
        if row["forced"]:
            print(row["entry"], row["mode"], "index, sign, shift", row["forced"][0])
    return shapes


def sharpness(shapes):
    S, = [S for i, mode, S, H in shapes if i == 35 and mode == "F"]
    raw = {i+11*j for i, j in S}
    opposite = {7-x for x in raw}
    A = {i%36 for i in raw}
    B = {i%36 for i in opposite}
    assert len(A) == len(B) == 17 and not A & B
    assert set(range(36)) - A - B == {9, 34}
    assert min(raw) == 0 and max(raw) == 24
    assert min(opposite) == -17 and max(opposite) == 7
    # Two whole lifted copies per period, with fixed endpoint overhead.
    for k in (1, 2, 10, 100):
        points = [x+36*j for q in (raw, opposite) for x in q for j in range(k)]
        assert len(points) == len(set(points)) == 34*k
        assert max(points)-min(points)+1 == 36*k+6
    print("Sharpness, 34k distinct occupied positions in 36k+6 consecutive integers.", flush=True)


def finite(a, b, shapes):
    # All homomorphisms into Z/a x Z/b. Treat points as integer indices.
    # At orders up to 53 only one or two additional copies need be tried
    # after anchoring the first at the unshifted positive shape.
    n = a*b
    K = range(n)
    add = [[((x//b+y//b) % a)*b + (x+y)%b for y in K] for x in K]
    neg = [((-x//b if x%b == 0 else -(x//b)) % a)*b + (-x)%b for x in K]
    assert all(add[x][neg[x]] == 0 for x in K)
    mul = []
    for x in K:
        row = [0]
        for _ in range(32):
            row.append(add[row[-1]][x])
        mul.append(row)
    stats = Counter()
    for _, _, S, H in shapes:
        sa = sorted(i for i, j in S if not j)
        sb = sorted(i for i, j in S if j)
        for alpha in K:
            M = mul[alpha]
            A = {M[i] for i in sa}
            B = {M[i] for i in sb}
            if len(A)+len(B) != 17:
                continue
            for beta in K:
                cur = A | {add[beta][j] for j in B}
                if len(cur) != 17:
                    continue
                stats["injective"] += 1
                assert n >= 18
                h = {add[M[i]][beta if j else 0] for i, j in H}
                assert h-cur
                if h & cur:
                    stats["test_alias"] += 1
                # Possible shifts for each sign are the complement of
                # the corresponding difference or sum sets.
                others = []
                for sign in (1, -1):
                    X = cur if sign > 0 else {neg[i] for i in cur}
                    for c in K:
                        trans = add[c]
                        if any(trans[x] in cur for x in X):
                            continue
                        Z = {trans[x] for x in X}
                        hs = {trans[x if sign > 0 else neg[x]] for x in h}
                        assert n >= 36 and not (hs & h)
                        assert h-cur-Z and hs-cur-Z
                        assert all(Z & prev for prev in others)
                        others.append(Z)
                        stats["disjoint_seconds"] += 1
    print("Group", (a, b), dict(stats), flush=True)
    return stats


if __name__ == "__main__":
    shapes = grid_checks()
    sharpness(shapes)
    groups = [(1,n) for n in (17, 34, 35, 36, 51, 52, 53)]
    groups.extend([(2, 16), (4, 8), (2, 18), (3, 12), (6, 6), (2, 26)])
    totals = Counter()
    for a, b in groups:
        totals.update(finite(a, b, shapes))
    print("Totals", dict(totals))
