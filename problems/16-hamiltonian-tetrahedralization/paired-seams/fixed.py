"""Check the fixed-boundary criterion and a necessity example.

Use Python 3.10+ with assertions enabled. Sparse determinant terms are
represented by sorted strings in i,j,t. The empty string represents 1.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from check import Configuration, MARKS, STAR, UNIT, cells, passage
from independent import Hull, affine, cells as triangles, marks, path, unit, vec
from independent import X, R, flip0, passage as path_pair
from positive import change, flips
assert __debug__


def determinant(rows):
    if not rows:
        return Counter({"": 1})
    answer = Counter()
    for k, entry in enumerate(rows[0]):
        if entry == "0":
            continue
        minor = determinant([r[:k]+r[k+1:] for r in rows[1:]])
        for term in entry.split("|"):
            for word, count in minor.items():
                key = "".join(sorted(word+term.lstrip("-1")))
                answer[key] += (-1)**(k+int(term.startswith("-"))) * count
    return {k: v for k, v in answer.items() if v}


def patterns():
    vectors = dict(p="1 0 0 0", a="0 1 0 0", x="0 0 1 0", r="0 0 0 1",
                   b="0 -1|-i|-j 1 1", c="1 -i 1 0", q="t -j 0 1",
                   d="1|i ij 1|i|it -i", s="tt|ttj tij -tj t|tj|j")
    kinds = Counter()
    mixed = {}
    for z in combinations(vectors, 4):
        coeff = determinant([vectors[k].split() for k in z])
        kind = "fixed"
        if not coeff:
            kind = "zero"
        elif min(coeff.values()) < 0 < max(coeff.values()):
            mixed["".join(z)] = coeff
            kind = "both"
        kinds[kind] += 1
    assert kinds == {"zero": 12, "fixed": 112, "both": 2}
    assert mixed == {"xrcq": {"j": -1, "it": 1},
                     "xrds": {"ijt": 1, "iijt": 1, "ijtt": -1, "ijjtt": -1}}
    print("Determinant expansions", dict(kinds))


def cases(i, j, t):
    p, a, x, r = UNIT
    m = i + j + 1
    b = (0, -m, 1, 1)
    c = (1, -i, 1, 0)
    q = (t, -j, 0, 1)
    d = (1+i, i*j, 1+i+t*i, -i)
    s = (t*t*(1+j), t*i*j, -t*j, t*(1+j)+j)
    P = dict(p=p, a=a, x=x, r=r, b=b, c=c, q=q, d=d, s=s)
    cfg = Configuration(P, (1, F(1, m), 1, 1))

    def evaluate(start, ends):
        labels = set("".join(start))
        lists = cfg.fillings(labels, cfg.shell(start))
        assert len(lists) == len({frozenset(w) for w in lists})
        assert not any(passage(w, ends) for w in lists)
        return len(lists)

    two = evaluate(STAR, MARKS)
    first = evaluate(cells("pxab pxbc pxcd pxda prab prbq"), ("pbc", "pda", "pbq", "pqr"))
    second = evaluate(cells("pxab pxbc pxcd pxda pabq abqr"), ("pbc", "pda", "pbq", "aqr"))
    return two, first, second


def residuals():
    signs = set()
    for i, j, t in ((1, 1, 1), (1, 1, 2), (1, 1, F(1, 2)),
                    (2, 1, F(1, 2)), (2, 1, 1), (2, 1, F(3, 2)),
                    (1, 2, 2), (1, 2, 1), (1, 2, F(2, 3))):
        key = tuple(int(k > 0)-int(k < 0) for k in (i*t-j, i+1-t*(j+1)))
        signs.add(key)
        result = cases(i, j, t)
        assert result == (13, 4, 8)
        print(key, result, "no joins")
    assert signs == set(product((-1, 0, 1), repeat=2))


def necessity():
    p, a, c, b = unit
    P = dict(p=p, a=a, b=b, c=c, x=(-1, 1, 1, 0), q=(2, 3, -1, 4),
             r=(1, 4, -1, 4), s=(6, 2, -1, 3), d=(-2, 2, 6, -4), e=(80, -4, 3, -4))
    P["f"] = vec((20, p), (20, P["s"]), (-1, a), (-1, b))
    chart = (1, 2, 6, 2)
    H = Hull(affine(P, chart))
    assert {f for f in H.facets if len(f) > 3} == set(triangles("abxr bcdx"))
    assert all(not {"p", v} <= f for f in H.facets for v in "xcqr")
    left = triangles("pbce pcde pade")
    right = triangles("pbqs pbsf pasf")
    outer = left + right
    B = triangles("pxbd pbcd")
    cfg = Configuration(P, chart)
    choices = [X+R, flip0, X[:1]+B+X[3:]+R, flip0[:2]+B+flip0[4:]]
    results = []
    for start in choices:
        words = tuple("".join(sorted(z)) for z in start)
        lists = cfg.fillings(set("".join(words)), cfg.shell(words))
        fillings = list(H.fill(start, outer))
        assert {frozenset(M) for M in fillings} == {
            frozenset(frozenset(z) for z in M) for M in lists}
        results.append((len(fillings), sum(path_pair(m, marks) for m in fillings)))
    assert results == [(12, 0), (26, 7), (27, 3), (23, 9)]
    print("Two quadrilaterals, fillings and joins", results)
    ops = [("pxab pxbc pxcd pxda", "pabc pacd abcx acdx"),
           ("prab prbq prqs prsa", "pabq abqr paqs aqrs"),
           ("pabc pabq", "pbcq pacq abcq"),
           ("abcq abqr", "abcr acqr bcqr"),
           ("pacq acqr paqs aqrs", "parc prqc prqs prsa"),
           ("xabc rabc", "xarc xbrc"),
           ("xarc xacd", "rdac rdcx rdax")]
    M = X + R
    for src, dst in ops:
        N = change(H, M, outer, src, dst)
        if len(triangles(dst)) == 3:
            assert frozenset(N) in flips(H, M)
        M = N
    W = left + triangles("pacd parc rdac rdax rdcx xbrc bcqr prqc prqs prsa")
    W += right[::-1] + triangles("pbcq")
    assert set(M+outer) == set(W)
    path(W, True)
    print(len(W), "cells in the cycle")


if __name__ == "__main__":
    patterns()
    residuals()
    necessity()
