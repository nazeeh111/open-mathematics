"""An additional 8+9 product, including a ten-layer obstruction for 9+9."""
from pathlib import Path

from balanced import EIGHT, NINE, audit_cover, combine, fits, reverse
from check import read_network
from covers import instance as word_instance, words
from projections import require, sorts
from slices import connected
from suffix import outputs

ROOT = Path(__file__).resolve().parent
CASES = ("Open364",)
SECOND = {0, 128, 192, 200, 204, 256, 384, 400, 416, 448, 456, 460, 464,
          472, 476, 478, 480, 488, 492, 496, 504, 505, 508, 509, 510, 511}


def instance(name):
    require(name in CASES, "unknown 8+9 test")
    return word_instance(name, 17)


def reduction(groups):
    require(reverse(8, EIGHT) == EIGHT, "lack of polarity on eight")
    left = [x for x in groups[8] if len(x) < 17]
    right = sorted((x for x in groups[9] if len(x) < 27), key=len)
    require(left == [EIGHT] and right == [NINE, SECOND], "unexpected small images")
    require(len(SECOND) == 26 and not fits(9, NINE, SECOND), "second class")
    Z = combine(8, EIGHT, SECOND)
    require(len(Z) == 364 and words("Open364") == Z and connected(Z, 17),
            "wrong cut or disconnected levels")
    print("Every reduced nine-wire set through 26 words is covered.", flush=True)


def witness():
    net = read_network(ROOT/"networks/Open364.txt", 17, 11)
    require(all(not (i < 8 <= j) for row in net[:4] for i, j in row), "crossing")
    F = outputs(17, net[:4])
    require(len(F) == 364 and fits(8, EIGHT, {x & 255 for x in F})
            and fits(9, SECOND, {x >> 8 for x in F}), "opening mismatch")
    require(sorts(17, net), "failed binary test")
    print("Open364 sorts all 131072 inputs in eleven layers.", flush=True)


def audit():
    reduction(audit_cover())
    witness()


if __name__ == "__main__":
    audit()
