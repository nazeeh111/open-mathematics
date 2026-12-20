"""All 11-wire four-layer minima and the six-wire slices of seven-wire factors."""
from pathlib import Path
from collections import Counter

from balanced import fits, reverse
from check import read_network
from componentcuts import rebuild
from minfour import build_at, census, controls
from projections import require
from suffix import outputs

ROOT = Path(__file__).resolve().parent
SIX = {0, 32, 48, 52, 56, 60, 62, 63}


def examples():
    result = []
    for tag in ("A", "B"):
        net = read_network(ROOT/"networks"/("Factor11" + tag + ".txt"), 11, 4)
        Y = outputs(11, net)
        require(len(Y) == 50, "wrong minimum witness")
        result.append(Y)
    require(not fits(11, result[0], result[1]), "minimum witnesses equivalent")
    return result


def slices():
    require(reverse(6, SIX) == SIX, "six-wire test not self-dual")
    binary = build_at(ROOT, "shortprefix")
    try:
        small = rebuild(binary, 6, 4)
        require(len(small) == 2 and sorted(map(len, small)) == [8, 9], "six-wire sizes")
        require(any(fits(6, SIX, Y) for Y in small if len(Y) == 8), "six-wire minimum")
        groups = rebuild(binary, 7, 4)
        require(len(groups) == 15 and min(map(len, groups)) == 13, "seven-wire sizes")
        for Y in groups:
            require(fits(7, {2*x for x in SIX} | {127}, Y), "missing six-wire slice")
        print("All 15 seven-wire images contain the required slice.", flush=True)
    finally:
        binary.unlink(missing_ok=True)


def classify(data):
    total, full, sizes, images = data
    require(total == 776717 and full == sizes == {50: 44}, "full four-layer count")
    require(len(images) == 20, "wrong number of labeled minima")
    choices = examples()
    found = Counter()
    for Y in images:
        labels = [i for i, X in enumerate(choices) if fits(11, X, Y)]
        require(len(labels) == 1, "minimum class")
        found[labels[0]] += 1
    require(found == {0: 10, 1: 10}, "minimum multiplicities")
    print("Two classes of 11-wire minima, 10 labeled images each.", flush=True)


def audit(progress=None):
    slices()
    binary = build_at(ROOT, "minfour")
    try:
        controls(binary)
        classify(census(binary, 11, 50, progress))
    finally:
        binary.unlink(missing_ok=True)


if __name__ == "__main__":
    audit()
