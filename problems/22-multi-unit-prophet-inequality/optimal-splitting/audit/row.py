"""Check the substitution of both recorded cost bounds in Section 7.1.

This reads the output rows. To recompute the bounds, run the full replay
in uniform-lower-bound as described there.
"""
from fractions import Fraction as Q
from pathlib import Path

BASE = Path(__file__).resolve().parents[2] / "uniform-lower-bound"


def require(test, reason):
    if not test:
        raise ValueError(reason)


def line(name):
    with (BASE / name).open(encoding="utf-8") as f:
        for i, text in enumerate(f, 1):
            if i == 3078:
                return list(map(int, text.split()))
    raise ValueError("missing row")


def main():
    require(line("anc/rectangles.txt")[:4] == [5, 5, 17, 17], "wrong rectangle")
    lo, hi = Q("1.9656"), Q("1.9657")
    require(lo**2 < Q(85, 22) < hi**2, "radical")
    d, e = hi/17, hi/5
    c = (Q("0.15265") + Q("0.1175")*lo/5 - Q("0.015")*e**2
         - Q("0.10")*d*e - Q("0.103")*d**2)
    require(lo*c > Q("0.374"), "deficit")
    for name, cost, charge in (("rows", 24343997317120, 512540071777),
                               ("second-rows", 24343986438144, 512540071772)):
        row, _, first, second = line("verified/" + name + ".txt")
        require((row, first, second) == (3078, cost, charge), "wrong cost")
        require((first+second) * 1000 < 354 * 2**46, "upper bound")
        print(name, "gives Z < 0.354")
    require(Q("0.374")-Q("0.354") == Q("0.020") > hi/400, "gap")
    print("At five slots and 21 versus 22 offers, both rows give C - Z > D/400.")


if __name__ == "__main__":
    main()
