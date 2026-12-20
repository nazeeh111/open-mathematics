"""The published 73-comparison sorter and its four-layer projections."""
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path

from check import read_network
from cores import classify, projections
from listed import pin_words
from pinlast import restrict
from projections import drop, dual, first_hit, insert, mark, options, require, sorts
from retiming import search
from skeleton import Inclusion
from subdiagrams import common, minimum
from suffix import instance as formula, outputs, relabel

ROOT = Path(__file__).resolve().parent
CASES = {
    "EldBoth": ("011", False),
    "EldFirst": ("010", True),
    "EldDual": ("101", True),
    "EldSplit": ("111", False),
    "EldLast": ("100", False),
    "EldRetain": (None, 0),
}


def source():
    f = ROOT/"networks/eldenk17.txt"
    net = tuple(map(tuple, read_network(f, 17, 10)))
    require(sum(map(len, net)) == 73 and sorts(17, net), "bad source network")
    return net


def original(e):
    require([len(outputs(17, e[:k])) for k in (3, 4)] == [880, 435], "opening sizes")
    for q, nodes, cost in ((e, 24, 4356), (dual(e, 17), 23, 2304)):
        require(prod(map(len, options(q, 17))) == 73728, "timed count")
        require(not list(first_hit(q, 17)), "successful extension")
        require(search(17, q, 10) == (False, 20, nodes), "retiming search")
        require(minimum(17, q, 10, 0, 1 << 17) == cost, "retimed error minimum")
    require(common(e) == (1, 4268, 658), "common failure counts")
    old, _ = projections()
    reduced = {restrict(17, e, i, bit) for i in range(17) for bit in (0, 1)}
    require(len(reduced) == 18 and not reduced.intersection(old), "restriction list")
    profile = Counter(classify(q) for q in reduced)
    require(profile == {(1, 0): 12, (2, 0): 4, (11, 0): 1, (17, 3): 1},
            "interior choices")
    print("73 gates, 18 restricted schedules and 51 interior choices checked", flush=True)


def prefix(key):
    base = source()[:4]
    if key[0] == "1":
        base = dual(base, 17)
    ports = options(base, 17)
    require(len(key) == 3 and all(c in "01" for c in key), "opening label")
    require(all(len(x) == 2 for x in ports) and ports[0] == ports[1], "idle ports")
    return insert(base, 17, tuple(row[int(flag)] for row, flag in zip(ports, "10"+key[1:])))


def projected(key):
    return restrict(18, prefix(key), (0, 16)[int(key[0])], 0)


def instance(name):
    key, pin = CASES[name]
    if key is None:
        tests = (ROOT/f"proofs/{name}.txt").read_text().splitlines()
        f = Inclusion(18, 10, 17, source(), pin)
        require(len(set(tests)) == len(tests), "duplicate embedding tests")
        for x in map(int, tests):
            require(0 <= x < 1 << 18, "bad embedding test")
            f.add_word(x)
        return f, tuple(range(18)), len(tests)
    return formula(17, projected(key), 10) if pin else formula(18, prefix(key), 10)


def placement_tests():
    domains = {}
    for digit, old in enumerate((source()[:4], dual(source()[:4], 17))):
        for bits in product("01", repeat=4):
            opts = tuple(s[int(c)] for s, c in zip(options(old, 17), bits))
            opened = insert(old, 17, opts)
            require(restrict(18, opened, 17, 1) == old, "wrong top deletion")
            key = str(digit)+"".join(bits[2:])
            if key not in domains:
                domains[key] = outputs(18, prefix(key))
            require(domains[key] <= outputs(18, opened), "first contact reduction")
    expected = dict(zip(("000", "001", "010", "011", "100", "101", "110", "111"),
                        (731, 639, 647, 574, 672, 603, 652, 597)))
    require({k: len(y) for k, y in domains.items()} == expected, "wrong volumes")
    require(domains["010"] < domains["000"] and domains["011"] < domains["001"],
            "high insertions not covered")
    order = (0, 1, 2, 11, 4, 5, 6, 7, 8, 9, 10, 3, 12, 13, 14, 16, 15, 17)
    require(relabel(domains["101"], order) < domains["110"], "reflected inclusion")
    for key in ("010", "100", "101", "111"):
        pin_words(18, prefix(key), int(key[0])*16, 0)
    require(len(outputs(17, projected("010"))) == 508, "opposite projection")
    require(len(outputs(17, projected("101"))) == 405, "reflected projection")
    require(len(outputs(17, projected("111"))) == 399, "second opposite projection")
    for key in expected:
        dest = ROOT/f"networks/eld{key}.txt"
        net = tuple(map(tuple, read_network(dest, 18, 11)))
        require(net[:4] == prefix(key) and sorts(18, net), "bad opening witness")
    # Pad the reflected 17-sorter so mark uses the same initial cyclic shift.
    # Its only gate on wire 18 is (17,18) in the first layer.
    old = dual(source(), 17)
    twin = (old[0]+((16, 17),),) + old[1:]
    other = drop(mark(twin, 18, (16, 17)), 17)
    require(sorts(17, other) and len(outputs(17, other[:4])) == 435, "bad high witness")
    for key, count in (("111", 399), ("100", 474)):
        path = ROOT/f"networks/eld{count}.txt"
        net = tuple(map(tuple, read_network(path, 17, 10)))
        require(net[:4] == projected(key) and sorts(17, net), "unrealized opposite side")
        path = ROOT/f"networks/eld{key}.txt"
        joint = tuple(map(tuple, read_network(path, 18, 11)))
        marked = mark(joint, 18, (16, 17))
        require(sorts(18, marked), "marked upper witness")
        require(drop(marked, 0)[:4] == net[:4], "minimum pin has wrong labels")
        require(drop(marked, 17)[:4] == other[:4], "maximum pin has wrong labels")
        require(len(outputs(17, net[:4])) == count, "size of minimum projection")
        require(len(outputs(18, marked[:4])) == expected[key], "marked joint domain")
        print("Separate depth-ten witnesses for", key, count, 435, flush=True)
    print("Checked two sets of 16 timed placements and eight normalized witnesses.",
          flush=True)


def audit():
    placement_tests()
    original(source())


if __name__ == "__main__":
    audit()
