"""Test the placement of the two local entries and both partners in group 43.

This example comes from the independent review of Theorems 11.4 and
11.5. It checks local membership, charges, supply signatures, absence
of a cut on this class and the effect of forgetting one location.
"""

import gzip
import json
from functools import cache
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
here = Path(__file__).resolve().parents[1]
source = json.loads(gzip.decompress((here / "marks/ingredients.json.gz").read_bytes()))


def read(name):
    return json.loads((here / "matching" / (name + ".json")).read_bytes())


edits = {(j, a): b for j, a, b in read("slots")}
rows = [
    (block, [edits.get((j, a), a) for j, a in enumerate(row)])
    for block, ls in enumerate(source["blocks"])
    for _, row, _ in ls
]


def prefix(row, slot):
    _, words = rows[row]
    i = words[slot]
    while True:
        op, *args = source["grammar"][i]
        if op != "x":
            return op, *args
        assert args[0] < i
        i = args[0]


assert rows[19][0] == rows[523][0] == 0
assert prefix(19, 0) == ("markQ", 1) and prefix(19, 2) == ("markP", 1)
assert prefix(19, 1)[0] == "+"
for row, (first, second) in zip(
    (522, 523, 1682, 4290),
    [("markQ", "markP"), ("markP", "*"), ("markQ", "markQ"), ("markQ", "markQ")],
    strict=True,
):
    assert prefix(row, 1) == (first, 9)
    assert prefix(row, 2) == (second, 7)
    assert prefix(row, 0)[0] == "+"


def digits(n):
    return [n // 7**i % 7 for i in range(5)]


def transform(n):
    a, b, c, d, e = digits(n)
    return sum(x % 7 * 7**i for i, x in enumerate([a, 2 - c, e, b, 2 - d]))


def conflict(x, y):
    return all(
        (u - v) % 7 in (0, 1, 6) for u, v in zip(digits(x), digits(y), strict=True)
    )


def contact(x):
    return tuple(
        any(conflict(x, y) for y in xs)
        for xs in (source["factors"][1], source["factors"][2] + source["factors"][3])
    )


oldletters = [45, 56, 983]
e, f, o = letters = list(map(transform, oldletters))
assert [contact(x) for x in letters] == [(True, False), (True, False), (False, True)]
assert all(not conflict(x, y) for x, y in combinations(letters, 2))
print(
    "original", oldletters, "mapped", letters, "contacts", list(map(contact, letters))
)


def example(name):
    p = read(name + "-plan")
    assert p["order"][19] == [0, 2]
    supply = []
    for i, role in zip(p["left"][19], (1, 0), strict=True):
        ((mass, j, k),) = p["policies"][i]
        # Policy masses have denominator 10^42. The scaled weight grid is 10^45.
        assert mass == 10**42 and j == -1
        if k < 0:
            assert p["split"][-k - 19] in (1, 10)
        else:
            assert k in (1, 10)
        supply.append(2 * (abs(k) - 1) + role)
    assert supply == ([19, 0] if name == "reroute" else [83, 0])
    assert all(
        sig != supply or demands not in ([0], [1])
        for sig, demands, _ in read(name + "-cuts")
    )
    print(name, "supply", supply, "no cuts on either singleton demand")
    c = p["couplings"][43]
    assert c == {
        "query": [1, 0, 7, 9, 1, 39],
        "slots": [1, 2],
        "rows": [522, 523, 1682, 4290],
    }
    assert set(oldletters) <= set(p["atoms"]["B"])
    assert "BBBB" in source["auxiliary"]["rowsets"]["4"]
    assert (
        "BB" in source["auxiliary"]["binary"]["B"]
        and source["auxiliary"]["flip"]["B"] == "B"
    )
    private = p["private"][39 - 19]
    assert private.count("a") + private.count("b") == 13
    nodes = p["refinement"]["nodes"]

    @cache
    def pure_B(index):
        if index < 0:
            return set()
        x = nodes[index]
        if isinstance(x, str):
            return {1} if x == "B" else set()
        return {u + v for a, b in x for u in pure_B(a) for v in pure_B(b)}

    for k in [1, 7, 9]:
        assert pure_B(p["refinement"]["roots"][k - 1]["B"]) == {k}
    baseline = ((e,) * 7, (e,) * 9, (e,), (e,) * 13)
    print(name, "group 43", "baseline all", e)
    for i, x in [(0, o), (2, f), (2, o), (3, f)]:
        trial = list(baseline)
        trial[i] = (*trial[i][:-1], x)
        # Every occurrence belongs to an all-B product, with the same
        # private entry. For i==3 the private entry is the one varied.
        visible = [
            j
            for j, (s, t) in enumerate(zip(baseline, trial, strict=True))
            if any(not conflict(a, b) for a, b in zip(s, t, strict=True))
        ]
        assert visible == [i]
        assert all(
            t == s
            for j, (s, t) in enumerate(zip(baseline, trial, strict=True))
            if j != i
        )
        roles = "".join("PQ"[v.count(o) % 2] for v in trial[:3])
        assert roles[1] == "P"  # kind zero in slot order, row 523
        print(
            "  replace last unit of entry",
            i,
            "by",
            x,
            "list-order roles",
            roles,
            "only separating entry",
            visible[0],
        )


if __name__ == "__main__":
    for version in ("reroute", "refined"):
        example(version)
    print("PASS group 43 local placements")
