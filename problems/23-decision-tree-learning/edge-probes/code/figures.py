"""Check numerical examples in both articles against the TeX drawing data.

Uses only the standard library. Run with python3 -BO figures.py.
This is a check of the specified examples, not of asymptotic claims.
"""
from collections import Counter
import itertools as it
from math import comb
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def check(test, reason):
    if not test:
        raise ValueError(reason)


def figures(name, keys):
    text = (ROOT / (name + ".tex")).read_text(encoding="utf-8")
    found = {}
    for pic in re.findall(r"\\begin\{figure\}.*?\\end\{figure\}", text, re.S):
        key, = re.findall(r"\\label\{fig:(\w+)\}", pic)
        check(key not in found, key)
        found[key] = pic
    check(set(found) == set(keys), name)
    return found, text


def rows(pic, pattern):
    data, = re.findall(pattern, pic, re.S)
    return [s.strip().split("/") for s in data.split(",")]


def main_examples(pictures):
    leaves, errors = set(), 0
    for x in it.product([0, 1], repeat=8):
        length = next((j+1 for j in range(3, 6) if x[j]), 6)
        leaves.add(x[:length])
        target = sum(x[:3]) % 2
        prediction = target ^ int(not any(x[3:6]))
        errors += target != prediction
    check((len(leaves), errors) == (32, 32), "8-bit tree")

    # Each drawing starts with the same empty graph. Distinguish the
    # column number from the row coordinates of a probe.
    panels = rows(pictures["three"], r"\\j/\\lab/\\raw in \{([^{}]+)\}")
    test = {((1, 1), (2, 1)), ((2, 2), (3, 2))}
    check(len(panels) == 4, "repair count")
    for i, (col, name, reply) in enumerate(panels):
        check(int(col) == i, "order of cliques")
        clique = set(it.combinations([(row, i) for row in (1, 2, 3)], 2)) if i else set()
        check(int(reply) == int(test.isdisjoint(clique)), name)
    check(max(int(p[2]) for p in panels[1:]) == int(panels[0][2]), "OR of repairs")

    cells = rows(pictures["edit"], r"\\j/\\pinned/\\before/\\after in\s*\{([^{}]+)\}")
    check([int(x[0]) for x in cells] == list(range(1, 7)), "column order")
    mask, before, after = ("".join(x[i] for x in cells) for i in (1, 2, 3))
    check(mask == "1*0**1", "pinned columns")
    def inside(word):
        return all(p in ("*", b) for p, b in zip(mask, word))
    def edit(word):
        return word[0] + "1" + word[2:4] + "1" + word[5]
    check(inside(before) and inside(after) and edit(before) == after, "leaf edit")
    originals = ["".join(s) for s in it.product("01", repeat=6)]
    check(sum(inside(x) and edit(x) == after for x in originals) == 4, "four preimages")

    cells = rows(pictures["pivot"], r"\\j/\\kind/\\role/\\pval/\\fval in\s*\{([^{}]+)\}")
    check([int(x[0]) for x in cells if x[2] == "pivot"] == [1, 3], "ordered pivots")
    solutions = [x for x in it.product([0, 1], repeat=4) if x[0] ^ x[1] == x[2] == x[3]]
    for setting in (0, 1):
        word = tuple(int(x[3 + setting]) for x in cells)
        check([x for x in solutions if x[1] == setting and x[3] == 1] == [word], "pivot edit")
    check([(x[2], x[3]) for x in solutions if x[0] == 0] == [(0, 0), (1, 1)],
          "reversed priority")
    pairs = rows(pictures["mult"], r"\\y/\\a/\\b in \{([^{}]+)\}")
    check([p[1:] for p in pairs] == [["1", "3"], ["2", "4"]], "disjoint pairs")
    # Each left endpoint carries u and each right endpoint carries v.
    # Both blocks give the same letter in the illustrated column.
    records = {int(pair[j]): block for pair in pairs
               for j, block in ((1, "u"), (2, "v"))}
    multiplicities = Counter(records.values())
    letters = {"u": 0, "v": 0}
    layers = rows(pictures["mult"], r"\\y/\\t in \{([^{}]+)\}")
    check([int(t) for _, t in layers] == list(range(1, max(multiplicities.values()) + 1)),
          "all layers shown")
    loss = 0
    for _, t in layers:
        active = {block for block, count in multiplicities.items() if count >= int(t)}
        loss += len(active) - len({letters[block] for block in active})
    check(loss == len(records) - max(multiplicities.values()) == len(pairs) == 2,
          "discarded weight")
    print("Verified the 8-bit tree, three repairs, four preimages, pivots and pair weights.")


def companion(pictures, text):
    # The diagram fixes the three singleton answers. Enumerate every
    # completion with at least one irrelevant bit, using written bit order.
    histories = set()
    for table in it.product([0, 1], repeat=8):
        if [table[4], table[2], table[1]] != [1, 0, 1]:
            continue
        if not any(all(table[y] == table[y ^ i] for y in range(8)) for i in (1, 2, 4)):
            continue
        path = (table[6], table[3]) if table[6] else (0,)
        histories.add((path, table[0]))
    check(histories == {((0,), 1), ((1, 0), 1), ((1, 1), 0)}, "comparison branches")

    queries = rows(pictures["marks"], r"\\y/\\str/\\value in \{([^{}]+)\}")
    check(len(queries) == 4, "four queries")
    for _, bits, label in queries:
        a, b, c = map(int, bits)
        check(int(label) == int(not a and not b) == int(c and not a), "two completions")

    def cell(y):
        return (y >> 2, y & 3)

    def prefix(y):
        return sum(not (y >> (4 - k)) for k in (1, 2, 3)) % 2

    circles = rows(pictures["seven"], r"\\row/\\col in \{([^{}]+)\}")
    values = rows(pictures["seven"], r"\\x/\\y/\\val in \{([^{}]+)\}")
    actual = {(int(y), int(x)): int(v) for x, y, v in values}
    check(len(values) == 15 and actual == {cell(y): prefix(y) for y in range(1, 16)},
          "visible entries")
    check(prefix(0) == 1 and prefix(9) == 0, "selected pair of flips")
    valid = set()
    for y in range(1, 16):
        loc = [i for i, b in enumerate(format(y, "04b")) if b == "1"]
        if (3 - loc[-1]) % 2 == 0 and all((b-a) % 2 for a, b in zip(loc, loc[1:])):
            valid.add(cell(y))
    check(len(circles) == 7 and valid == {tuple(map(int, r)) for r in circles}, "circles")

    a, b = 0, 1
    for n in range(1, 17):
        a, b = b, a + b
        if n in (4, 6, 10, 16):
            line = rf"${n}$ & ${2*n-1}$ & ${n+comb(n,2)}$ & $\ge {a+b-1}$"
            check(" ".join(line.split()) in " ".join(text.split()), line)
    print("Verified all three endings, the four replies, P4, seven flips and four cost rows.")


if __name__ == "__main__":
    primary, _ = figures("probes", ["three", "directions", "joint", "edit", "pivot", "mult"])
    extra, article = figures("erasure", ["pair", "marks", "seven"])
    main_examples(primary)
    companion(extra, article)
