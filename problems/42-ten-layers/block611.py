"""Products of a six-wire minimum and the two eleven-wire minima."""
from pathlib import Path

from balanced import combine, fits
from check import read_network
from covers import instance as word_instance, words
from fourminimum import SIX, examples
from projections import require, sorts
from suffix import outputs

ROOT = Path(__file__).resolve().parent
CASES = ("Block611A", "Block611B")


def instance(name):
    require(name in CASES, "unknown 400-word case")
    return word_instance(name, 17)


def audit():
    for name, factor in zip(CASES, examples()):
        Z = words(name, 17)
        require(len(Z) == 400 and {x & 63 for x in Z} == SIX, "wrong product")
        Y = {x >> 6 for x in Z}
        require(len(Y) == 50 and Z == combine(6, SIX, Y), "missing product word")
        require(fits(11, factor, Y), "wrong 11-wire class")
        net = read_network(ROOT/"networks"/(name+".txt"), 17, 11)
        require(all(not (i < 6 <= j) for row in net[:4] for i, j in row), "crossing")
        full = outputs(17, net[:4])
        require(len(full) == 400 and fits(11, factor, {x >> 6 for x in full}) and
                fits(6, SIX, {x & 63 for x in full}), "wrong opening")
        require(sorts(17, net), "unsorted input")
        print(name, "all 131072 inputs sorted in eleven layers.", flush=True)


if __name__ == "__main__":
    audit()
