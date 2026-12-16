"""Replay the finite claims from the submitted text and Lean data, with integers only."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def table(seq):
    n = len(seq)
    assert sorted(seq) == list(range(n))
    inverse = [seq.index(c) for c in range(n)]
    square = [[(inverse[c] - r) % n for c in range(n)] for r in range(n)]
    want = set(range(n))
    for line in square + list(zip(*square)):
        assert len(line) == n and set(line) == want
    # Recover each symbol's column from the actual square.
    p = [[0] * n for _ in range(n)]
    for r, row in enumerate(square):
        for c, symbol in enumerate(row):
            p[r][symbol] = c
    return p


def audit(seq, optimal=True):
    n = len(seq)
    p = table(seq)
    a = (n * (n + 1) - 2) // 3
    counts = Counter()
    for i, row in enumerate(p):
        ds = [sum(abs(x-y) for x, y in zip(row, other)) for other in p]
        assert 3 * sum(ds) == n**3 - n
        assert ds[i] == 0 and all(d % 2 == 0 for d in ds)
        if optimal:
            assert ds.count(a + 2) == (n-1) // 3
        counts.update(ds[i+1:])
    assert sum(counts.values()) == n*(n-1)//2
    imbalance = sum(f * abs(Fraction(d) - Fraction(n*(n+1), 3)) for d, f in counts.items())
    assert set(counts) <= {a, a+2} if optimal else not set(counts) <= {a, a+2}
    if optimal:
        assert imbalance == Fraction(4*n*(n-1), 9)
    return counts, imbalance


def lean_inputs():
    src = (ROOT / "lean" / "Witnesses.lean").read_text()
    data = re.findall(r"theorem order(\d+) : Attains \d+ := by\s+"
                      r"apply Cyclic.sound \(by decide\) \(unpack (0x[\da-f]+)\)", src)
    return {int(n): list(int(hexval, 16).to_bytes(int(n), "little")) for n, hexval in data}


def before_after():
    paper = ROOT / "paper" if (ROOT / "paper").is_dir() else ROOT.parent
    src = (paper / "parts" / "certificates.tex").read_text()
    nums = src.split(r"\begin{array}{rrrrrrrrrrrrrr}", 1)[1].split(r"\end{array}", 1)[0]
    u = list(map(int, re.findall(r"\d+", nums)))
    assert len(u) == 41 and u[:3] == [4,45,37]
    seq = [None]*82
    for i, x in enumerate(u):
        seq[x] = i
        seq[(9*x+41) % 82] = 81-i
    before = audit(seq, False)
    assert before == (Counter({2266:41, 2270:1148, 2268:2132}), Fraction(9184,3))
    def shifts(s):
        return [sum(abs(x-y) for x, y in zip(s, s[t:]+s[:t])) for t in range(82)]
    x = shifts(seq)
    assert [j for j in range(1,42) if x[j]==2270] == [1,2,7,8,9,10,18,19,21,23,24,25,30,39]
    assert x[41] == 2266
    seq[45], seq[37], seq[4] = 0, 1, 2
    y = shifts(seq)
    assert {i:b-a for i,(a,b) in enumerate(zip(x,y)) if a!=b} == {8:-2,74:-2,41:4}
    assert audit(seq) == (Counter({2268:2214, 2270:1107}), 2952)
    return seq


def quarter_turn_97():
    paper = ROOT / "paper" if (ROOT / "paper").is_dir() else ROOT.parent
    src = (paper / "parts" / "certificates.tex").read_text()
    nums = src.split(r"\begin{array}{rrrrrrrrrrrr}", 1)[1].split(r"\end{array}", 1)[0]
    u = list(map(int, re.findall(r"\d+", nums)))
    assert len(u) == 48 and sorted(u + [22*x % 97 for x in u]) == list(range(1,97))
    seq = [48]*97
    for i,x in enumerate(u):
        seq[x], seq[22*x % 97] = i, 96-i
    assert audit(seq) == (Counter({3168:3104,3170:1552}), Fraction(12416,3))
    # A second computation uses only the sets of successive prefix arguments.
    prefix = [set(sorted(range(97), key=seq.__getitem__)[:j]) for j in range(1,97)]
    high = []
    for t in range(1,49):
        d = 2*sum(len(A - {(z+t)%97 for z in A}) for A in prefix)
        assert d in (3168,3170)
        if d == 3170:
            high.append(t)
    assert high == [4,8,9,15,16,18,19,21,23,25,30,32,36,39,42,46]
    return seq


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    witnesses = lean_inputs()
    assert set(range(1,86,3)) <= witnesses.keys()
    assert before_after() == witnesses[82]
    assert quarter_turn_97() == witnesses[97]
    for n, seq in sorted(witnesses.items()):
        assert n == len(seq) and n % 3 == 1
        counts, result = audit(seq)
        print(f"n={n:3}   I={result}   unordered counts {dict(sorted(counts.items()))}")
    print("Verified", len(witnesses), "squares and the change of three ranks at order 82.")
