"""A second check of the two-disk bound via all binary colorings.

The face lists are shared with ports.py. No matching, crossing or route
generation routines from that file are used to derive the independent counts.
"""

import re
from collections import Counter
from itertools import combinations
from pathlib import Path

from check import WORDS
from ports import CHANGED, SINGLES, TWO, profiles, template


def connected(cut, rings, active):
    """Suppress the forced pairs, keeping arbitrary turns at two disks."""
    parts = []

    def merge(component):
        separate = []
        for piece in parts:
            if piece & component:
                component |= piece
            else:
                separate.append(piece)
        parts[:] = [*separate, component]

    for i, row in enumerate(rings):
        take = sum(row) & cut
        if 2 <= i <= 11 and i not in active:
            assert take.bit_count() == 4
            for j in (1, 4):
                pair = row[j - 1] | row[j]
                if (pair & take) == pair:
                    merge(pair)
                    take ^= pair
        if take:
            merge(take)
    return len(parts) == 1


def compare(d):
    f = template(d)
    nums = {}
    incident = [0] * 20
    rings = []
    for v in f:
        ring = []
        for i, a in enumerate(v):
            b = v[(i + 1) % len(v)]
            side = tuple(sorted((a, b)))
            bit = 1 << nums.setdefault(side, len(nums))
            ring.append(bit)
            incident[a] |= bit
            incident[b] |= bit
        rings.append(ring)
    masks = [sum(q) for q in rings]
    assert len(nums) == 32
    result = {a: set() for a in combinations(range(2, 12), 2)}
    cut = 0
    tested = 0
    # In reflected Gray order, the low bit of i gives the changing site.
    # Fix site 19 to zero by complementation.
    for i in range(1, 1 << 19):
        cut ^= incident[(i & -i).bit_length() - 1]
        if (cut & masks[0]).bit_count() != 2:
            continue
        tested += 1
        if not all(cut & masks[j] for j in (1, 12, 13)):
            continue
        forced = set()
        for j in range(2, 12):
            size = (cut & masks[j]).bit_count()
            if not size:
                break
            if size == 2:
                forced.add(j)
                if len(forced) > 2:
                    break
        else:
            turn = "".join(str(x) for x, b in enumerate(rings[0]) if b & cut)
            for a, yes in result.items():
                if (
                    turn not in yes
                    and all(v in a for v in forced)
                    and connected(cut, rings, a)
                ):
                    yes.add(turn)
    assert tested == 327680
    hist = Counter(map(len, result.values()))
    for a, yes in result.items():
        assert yes == set(profiles(d, a))
    assert max(hist) < 10
    print("Gray-code check", d, tested, sorted(hist.items()))


def manuscript():
    here = Path(__file__).resolve().parent
    body = (here.parent / "contracted-stars.tex").read_text()
    table = body.split(r"\label{routes}")[1].split(r"\bottomrule")[0]
    printed = [
        tuple(re.findall(r"\$([0-4]{2,4})\$", line))
        for line in table.splitlines()
        if line.startswith("$") and line[3] == "$"
    ]
    generated = profiles(1, CHANGED, SINGLES + TWO)
    assert printed == [generated[k] for k in sorted(generated)]
    traces = body.split(r"\label{words}")[1].split(r"\bottomrule")[0]
    actual = re.findall(r"\\texttt\{([01]+)\}", traces)
    assert "".join(actual) == "".join(WORDS)
    lean = (here / "ContractedStars.lean").read_text()
    witness = lean.split("def exampleMarks")[1].split("theorem exampleCloses")[0]
    values = [str(int(w == "true")) for w in re.findall("true|false", witness)]
    assert len(values) == 96
    rules = [(1, 2), (2, 1), (2, 2), (1, 2), (2, 2), (2, 1), (1, 2), (2, 2)]
    word = rules + [(b, a) for a, b in rules]
    for j in (0, 1):
        digits = ""
        for i, pair in enumerate(word):
            start = 6 * i + 3 * j
            digits += "".join(values[start : start + 2 * pair[j] - 1])
        assert digits in body
    print("Ten route rows, six binary traces and both selection words match.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled.")
    manuscript()
    compare(0)
    compare(1)
