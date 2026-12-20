"""Combining the other eight-wire images with exceptional right factors."""
from pathlib import Path

from balanced import EIGHT, combine, controls, fits, reverse
from componentcuts import rebuild
from components import shape
from halves import REST
from minfour import build_at
from projections import require
from spancuts import catalogue
from slices import connected
import splitchoices

ROOT = Path(__file__).resolve().parent
CASES = ("OtherEight", "Split544")


def factors(name):
    require(name in CASES, "unknown factors")
    d = ROOT / "proofs"
    lists = [list(map(int, row.split()))
             for row in (d/(name+".txt")).read_text().splitlines()]
    if name == "OtherEight":
        require(len(lists) == 32, "left factor count")
        right = list(REST.values())
        n = 17
    else:
        require(len(lists) == 7 and len(lists[0]) == 32, "544-word list")
        right = [set(lists.pop(0))]
        require(len(right[0]) == 32 and shape(10, "") <= right[0]
                and max(right[0]) < 1024 and min(right[0]) == 0, "ten-wire test")
        n = 18
    for X in lists:
        require(X == sorted(set(X)) and shape(8, "") <= set(X)
                and min(X) == 0 and max(X) == 255, "eight-wire test")
        if n == 18:
            require(len(X) == 17, "wrong eight-wire size")
    return n, [set(X) for X in lists], right


def domains(name):
    n, left, right = factors(name)
    tests = [combine(8, X, Y) for X in left for Y in right]
    require(all(connected(T, n) and shape(n, "") <= T for T in tests),
            "domain hypotheses")
    return n, tests


def instance(name):
    n, tests = domains(name)
    return splitchoices.instance(n, tests)


def signed_cover(tests, targets):
    for X in targets:
        for Z in (X, reverse(8, X)):
            require(any(len(T) == len(Z) and fits(8, T, Z, reflect=False)
                        for T in tests), "missing eight-wire orientation")


def audit():
    splitchoices.controls()
    controls()
    binary = build_at(ROOT, "shortprefix")
    try:
        groups = rebuild(binary, 8, 4)
    finally:
        binary.unlink(missing_ok=True)
    require(len(groups) == 17 and groups[0] == EIGHT, "eight-wire cover")
    others = groups[1:]
    small = [X for X in others if len(X) == 17]
    require(len(small) == 3 and sum(len(X) <= 18 for X in others) == 3,
            "the only factors through 18 words besides A must have size 17")
    signed_cover(factors("OtherEight")[1], others)
    _, left, right = factors("Split544")
    signed_cover(left, small)
    ten = catalogue(32)
    require(len(ten) == 2 and all(len(X) == 32 and fits(10, right[0], set(X))
                                  for X in ten), "minimum on ten wires")
    for name, count, size in (("OtherEight", 64, 1677), ("Split544", 6, 768)):
        _, tests = domains(name)
        require(len(tests) == count and len(set.union(*tests)) == size, "product counts")
        print(name, count, "products,", size, "different words", flush=True)


if __name__ == "__main__":
    audit()
